import Hegel.Testing
import Lean.Elab.SyntheticMVars

/-!
# Spec checking

`spec_check% thm` turns the *statement* of a theorem or axiom into a property, ignoring its proof.
This is for specifications written before their proofs (`theorem foo : ... := by sorry`) and for
axioms: a false statement can be refuted with a shrunk counterexample before anyone tries to
prove it.

The statement is read as a telescope:
* a data binder `(x : α)` is generated with `Arbitrary α` and recorded like `property%` arguments;
* an instance binder `[inst : C]` is synthesized, not generated;
* a hypothesis `(h : P)` with `Decidable P` is a precondition: examples where it is false are
  discarded rather than counted as passes. If later binders or the conclusion depend on `h`,
  a dependent `dite` supplies the runtime proof term `h : P` on the accepted branch;
* `let` bindings in the statement are preserved;
* the conclusion must be `Decidable`.

Passing a campaign does not prove the statement. Failing one produces a shrunk counterexample.
-/

namespace Hegel.SpecCheck
open Lean Meta Elab Term

private def propertyUnit : Expr := mkApp (mkConst ``Hegel.Property) (mkConst ``Unit)

private def synthDecidableOrThrow (p : Expr) (role : String) : MetaM Expr := do
  try synthInstance (mkApp (mkConst ``Decidable) p)
  catch _ => throwError "spec_check%: the {role}{indentExpr p}\nis not Decidable"

private def decideOrThrow (p : Expr) (role : String) : MetaM Expr := do
  let dec ← synthDecidableOrThrow p role
  mkAppOptM ``decide #[some p, some dec]

private def whnfRNoZeta (e : Expr) : MetaM Expr :=
  withConfig (fun cfg => { cfg with zeta := false, zetaDelta := false }) (whnfR e)

private partial def stripParamAnnotations (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isOptParam || e.isAutoParam then
    stripParamAnnotations e.appFn!.appArg!
  else
    e

/-- Build a `Property Unit` checking the proposition `type`. -/
partial def build (type : Expr) (source size : Expr) : MetaM Expr := do
  let type ← whnfRNoZeta type
  match type with
  | .letE name ty val body _ =>
    withLetDecl name ty val fun x => do
      let rest ← build (body.instantiate1 x) source size
      mkLetFVars #[x] rest
  | .forallE name dom body info =>
    let dom := stripParamAnnotations dom
    if info.isInstImplicit then
      let inst ← try synthInstance dom
        catch _ => throwError "spec_check%: cannot synthesize instance binder{indentExpr dom}"
      return ← build (body.instantiate1 inst) source size
    if ← isProp dom then
      let dec ← synthDecidableOrThrow dom "hypothesis"
      if body.hasLooseBVars then
        let thenLam ← withLocalDecl name .default dom fun hVar => do
          let rest ← build (body.instantiate1 hVar) source size
          mkLambdaFVars #[hVar] rest
        let elseLam ← withLocalDecl (name.appendAfter "_neg") .default (mkApp (mkConst ``Not) dom) fun nhVar => do
          let disc ← mkAppOptM ``Hegel.Property.discard #[some (mkConst ``Unit)]
          mkLambdaFVars #[nhVar] disc
        return ← mkAppOptM ``dite #[some propertyUnit, some dom, some dec, some thenLam, some elseLam]
      else
        let cond ← mkAppOptM ``decide #[some dom, some dec]
        let guard ← mkAppM ``Hegel.Property.assume #[cond]
        let rest ← build body source size
        return ← mkAppM ``SeqRight.seqRight #[guard, ← mkFunUnit rest]
    if (← whnfR dom).isSort then
      throwError "spec_check%: type parameter `{name}` cannot be generated; instantiate it, \
        e.g. `spec_check% (thm ({name} := Nat))`"
    let gen ← try mkAppOptM ``Hegel.arbitrary #[some dom, none, some size]
      catch _ => throwError "spec_check%: no Arbitrary instance for binder `{name}`{indentExpr dom}"
    let draw ← try mkAppM ``Hegel.Assertion.forAllAt #[gen, source]
      catch _ => throwError "spec_check%: no Repr instance for binder `{name}`{indentExpr dom}"
    withLocalDecl name .default dom fun x => do
      let rest ← build (body.instantiate1 x) source size
      mkAppM ``Bind.bind #[draw, ← mkLambdaFVars #[x] rest]
  | _ =>
    unless ← isProp type do
      throwError "spec_check%: expected a proposition, got{indentExpr type}"
    mkAppOptM ``Hegel.Assertion.assertAt
      #[some (mkConst ``Hegel.Property), none, none,
        some (← decideOrThrow type "conclusion"), some (mkStrLit "Specification is false"),
        some source]

private def lamPrefixToForall : Nat → Expr → Expr
  | n + 1, .lam name dom body info => .forallE name dom (lamPrefixToForall n body) info
  | _, e => e

private partial def stripAllParamAnnotationsM (e : Expr) : MetaM Expr := do
  let e ← whnfRNoZeta e
  match e with
  | .forallE name dom body info =>
    let dom' := stripParamAnnotations dom
    withLocalDecl name info dom' fun x => do
      let body' ← stripAllParamAnnotationsM (body.instantiate1 x)
      return .forallE name dom' (body'.abstract #[x]) info
  | .letE name ty val body nondep =>
    withLetDecl name ty val fun x => do
      let body' ← stripAllParamAnnotationsM (body.instantiate1 x)
      return .letE name ty val (body'.abstract #[x]) nondep
  | _ => return e

private partial def hasParamAnnotationM (e : Expr) : MetaM Bool := do
  let e ← whnfRNoZeta e
  match e with
  | .forallE name dom body info =>
    let d := dom.consumeMData
    if d.isOptParam || d.isAutoParam then return true
    withLocalDecl name info dom fun x =>
      hasParamAnnotationM (body.instantiate1 x)
  | .letE name ty val body _ =>
    withLetDecl name ty val fun x =>
      hasParamAnnotationM (body.instantiate1 x)
  | _ => return false

private partial def unwrapParens (stx : Syntax) : Syntax :=
  match stx with
  | `(($inner)) => unwrapParens inner
  | `(($inner : _)) => unwrapParens inner
  | _ => stx

private def findLocalDecl? (stx : Syntax) : TermElabM (Option LocalDecl) := do
  unless stx.isIdent do return none
  return (← getLCtx).findFromUserName? stx.getId

private def elabAppWithStrippedType (stx fnStx : Syntax) (args? : Option (Array Syntax))
    (rawType : Expr) : TermElabM (Option Expr) := do
  unless ← hasParamAnnotationM rawType do return none
  let ty ← stripAllParamAnnotationsM rawType
  let freshName ← mkFreshUserName `_specCheckFn
  withLocalDeclD freshName ty fun fvar => do
    let fnId := mkIdentFrom fnStx freshName
    let termStx : Term ← match args? with
      | none => pure fnId
      | some args =>
        let appArgs : Array Term := args.map (⟨·⟩)
        `($fnId $appArgs*)
    let e ← elabTerm termStx none
    synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars (← inferType e)
    if type.containsFVar fvar.fvarId! then return none
    if type.hasMVar then
      let abstracted ← abstractMVars type
      unless abstracted.paramNames.isEmpty do
        throwError "spec_check%: `{stx}` has unresolved universe parameters; instantiate its type arguments"
      return some (lamPrefixToForall abstracted.mvars.size abstracted.expr)
    return some type

private def elabWithStrippedParamAnnotations? (stx : Syntax) : TermElabM (Option Expr) := do
  let inner := unwrapParens stx
  let (fnStx, args?) : Syntax × Option (Array Syntax) :=
    if inner.isIdent then (inner, none)
    else match inner with
      | `($fn:ident $args*) => (fn, some args)
      | _ => (inner, none)
  unless fnStx.isIdent do return none
  if let some decl ← findLocalDecl? fnStx then
    synthesizeSyntheticMVarsNoPostponing
    let declType ← instantiateMVars decl.type
    if ← hasParamAnnotationM declType then
      addTermInfo' fnStx decl.toExpr
      return ← elabAppWithStrippedType stx fnStx args? declType
    return none
  let some name ← (try some <$> realizeGlobalConstNoOverloadWithInfo fnStx catch _ => pure none)
    | return none
  let info ← getConstInfo name
  let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let rawType := info.type.instantiateLevelParams info.levelParams us
  elabAppWithStrippedType stx fnStx args? rawType

/-- The statement to check: a local hypothesis or constant's declared type (preserving local
shadowing and implicit binders), or the type of an arbitrary term (abstracting implicit argument
metavariables into binders and stripping `optParam`/`autoParam` annotations through type aliases). -/
def statement (stx : Syntax) : TermElabM Expr := do
  if stx.isIdent then
    if let some decl ← findLocalDecl? stx then
      addTermInfo' stx decl.toExpr
      synthesizeSyntheticMVarsNoPostponing
      return ← instantiateMVars decl.type
    if let some name ← (try some <$> realizeGlobalConstNoOverloadWithInfo stx catch _ => pure none) then
      let info ← getConstInfo name
      unless info.levelParams.isEmpty do
        throwError "spec_check%: `{name}` is universe polymorphic; instantiate it, \
          e.g. `spec_check% ({name} (α := Nat))`"
      return info.type
  if let some stripped ← elabWithStrippedParamAnnotations? stx then
    return stripped
  let e ← elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars (← inferType e)
  if type.hasMVar then
    let abstracted ← abstractMVars type
    unless abstracted.paramNames.isEmpty do
      throwError "spec_check%: `{stx}` has unresolved universe parameters; instantiate its type arguments"
    return lamPrefixToForall abstracted.mvars.size abstracted.expr
  return type

def elabSpecCheck (stx size : Syntax) : TermElabM Expr := do
  let type ← statement stx
  if type.hasMVar then
    throwError "spec_check%: statement has unresolved metavariables{indentExpr type}"
  unless ← isProp type do
    throwError "spec_check%: `{stx}` is not a proof of a proposition; its type is{indentExpr type}"
  let source ← elabTerm (← `(hegelSource%)) (some (mkConst ``Hegel.SourceLocation))
  let size ← elabTerm size (some (mkConst ``Nat))
  build type source size

end Hegel.SpecCheck

/-- Turn a theorem or axiom statement into a `Property Unit`, ignoring its proof. -/
elab "spec_check% " t:term : term =>
  Hegel.SpecCheck.elabSpecCheck t (Lean.Syntax.mkNumLit "30")

/-- Turn a theorem or axiom statement into a `Property Unit` with an explicit size budget. -/
elab "spec_check% " "(" &"size" " := " size:term ")" t:term : term =>
  Hegel.SpecCheck.elabSpecCheck t size
