import Hegel

namespace Tests.SpecCheck
open Hegel

/-! Statements checked by `spec_check%`. Only their types matter; several are deliberately
false and are never proved. -/

theorem reverseTwice (xs : List Nat) : xs.reverse.reverse = xs := by simp

/-- False when `b = a + 1`: truncated subtraction loses the `1`. -/
axiom subAddSpec (a b : Nat) (h : b ≤ a + 1) : a - b + b = a

/-- True, but only under its hypothesis; a checker that ignored `h` would report `a = b`. -/
theorem ltOfLt (a b : Nat) (h : a < b) : a ≠ b := Nat.ne_of_lt h

/-- False for lists with a repeated element; the shrunk counterexample is `[0, 0]`. -/
theorem eraseDupsLength (xs : List Nat) : xs.eraseDups.length = xs.length := by
  sorry

/-- Instance binders are synthesized rather than generated. -/
axiom instanceSpec : ∀ [Inhabited Nat] (n : Nat), n + default = n + 0

theorem beqSelf {α : Type} [BEq α] [LawfulBEq α] (x : α) : (x == x) = true := by simp

/-- Dependent hypothesis used to build a `Fin n` in the conclusion. -/
theorem dependentSpec (n : Nat) (h : 0 < n) : (⟨0, h⟩ : Fin n).val = 0 := rfl

/-- Dependent hypothesis on a list `head` proof: true for all nonempty lists. -/
theorem dependentHeadSpec (xs : List Nat) (h : xs ≠ []) : xs.head h = xs.headD 0 := by
  cases xs with
  | nil => contradiction
  | cons a _ => rfl

/-- False theorem with a dependent hypothesis: `n = 0` is discarded, so counterexample shrinks to `1`. -/
axiom falseDependentSpec (n : Nat) (h : 0 < n) : (⟨0, h⟩ : Fin n).val = 1

/-- False theorem with a dependent list hypothesis: `[]` is discarded, shrinks to `[0]`. -/
axiom falseDependentHeadSpec (xs : List Nat) (h : xs ≠ []) : xs.head h > 0

/-- Statement with a `let` binding in its telescope. -/
theorem letBindingSpec (n : Nat) : let m := n + 1; m > n := Nat.lt_succ_self n

/-- False statement with a `let` binding: shrinks to `0`. -/
axiom falseLetBindingSpec (n : Nat) : let m := n + 2; m = n + 1

/-- Vacuous hypothesis: every generated input is discarded, so the campaign must NOT pass. -/
axiom vacuousSpec (n : Nat) (h : n < 0) : n = 999

/-- Chained dependent hypotheses: `n = 0` and `n = 1` are discarded, so false conclusion shrinks to `2`. -/
axiom falseChainedDepSpec (n : Nat) (h1 : 0 < n) (h2 : 1 < n) : (⟨1, h2⟩ : Fin n).val = 0

/-- Polymorphic theorem with implicit value binders `{xs ys : List α}` after `{α : Type}`. -/
theorem implicitAppendLen {α : Type} {xs ys : List α} :
    (xs ++ ys).length = xs.length + ys.length := List.length_append

/-- False universe-polymorphic theorem with implicit data binders `{as bs : List α}`. -/
axiom falseRevAppend {α : Type u} {as bs : List α} :
    (as ++ bs).reverse = as.reverse ++ bs.reverse

/-- Implicit dependent `Prop` hypothesis. -/
theorem implicitDepHyp {n : Nat} {h : 0 < n} : (⟨0, h⟩ : Fin n).val = 0 := rfl

/-- Dependent data binder (`Subtype`) whose predicate references an earlier `Prop` hypothesis `h`. -/
axiom depDataAfterProp (n : Nat) (h : 0 < n) (k : {x : Nat // x ≤ (⟨0, h⟩ : Fin n).val}) : k.val = 0

/-- Dependent `let` binding whose local name appears in a dependent `Fin` type. -/
theorem depLetSpec (n : Nat) : let m := n + 1; (⟨n, Nat.lt_succ_self n⟩ : Fin m).val = n := rfl

/-- `optParam` data binder: still generated across `Nat`, not fixed to the default `0`. -/
axiom optTrueSpec (n : Nat := 0) : n + 0 = n
axiom optFalseSpec (n : Nat := 0) : n < 3

/-- Dependent `autoParam` hypothesis: treated as a dependent precondition via `dite`. -/
theorem autoDepHypSpec (n : Nat) (h : 0 < n := by omega) : (⟨0, h⟩ : Fin n).val = 0 := rfl
axiom falseAutoDepHypSpec (n : Nat) (h : 0 < n := by omega) : (⟨0, h⟩ : Fin n).val = 1

/-- Combined `optParam` data binder and `autoParam` precondition. -/
axiom optAndAutoSpec (n : Nat := 1) (h : 0 < n := by omega) : n ≥ 1

/-- Polymorphic statements with `optParam` and `autoParam` after `{α : Type}`. -/
axiom optPolySpec {α : Type u} (n : Nat := 0) : n < 3
axiom autoPolySpec {α : Type} (n : Nat) (h : 0 < n := by omega) : (⟨0, h⟩ : Fin n).val = 1

/-- `abbrev`-aliased `optParam`, multi-`optParam`, `autoParam` referencing an earlier `optParam`,
and a global theorem used to verify local-variable shadowing precedence. -/
abbrev OptAliasSpec := (n : Nat := 0) → n < 3
axiom aliasedOptSpec : OptAliasSpec
axiom twoOptSpec (a : Nat := 0) (b : Nat := 0) : a + b = b
axiom autoRefEarlierOpt (n : Nat := 0) (h : n < 10 := by omega) : n < 5
theorem shadowedGlobalSpec : True := trivial

/-- Verify `spec_check%` genuinely preserves `.letE` bindings rather than zeta-duplicating them. -/
axiom letPreservedSpec (n : Nat) : let m := n * n + 1; m + m = 2 * m

private def letPreservedProp : Property Unit := spec_check% letPreservedSpec

open Lean Meta in
#eval show MetaM Unit from do
  let info ← getConstInfo ``letPreservedProp
  let some val := info.value? | throwError "missing definition value"
  let hasLet := Option.isSome <| val.find? fun e => match e with | .letE .. => true | _ => false
  unless hasLet do
    throwError "spec_check% zeta-reduced `.letE` instead of preserving the `let` binding"

/-- Undecidable hypothesis is rejected at elaboration time. -/
axiom undecidableHyp (n : Nat) (h : ∃ k : Nat, k * k = n) : n ≥ 0

/--
error: spec_check%: the hypothesis
  ∃ k, k * k = n
is not Decidable
-/
#guard_msgs in
example : Property Unit := spec_check% undecidableHyp

/--
error: spec_check%: type parameter `α` cannot be generated; instantiate it, e.g. `spec_check% (thm (α := Nat))`
-/
#guard_msgs in
example : Property Unit := spec_check% beqSelf

/--
error: spec_check%: `List.reverse_reverse` is universe polymorphic; instantiate it, e.g. `spec_check% (List.reverse_reverse (α := Nat))`
-/
#guard_msgs in
example : Property Unit := spec_check% List.reverse_reverse

/--
error: spec_check%: `(List.reverse_reverse)` has unresolved universe parameters; instantiate its type arguments
-/
#guard_msgs in
example : Property Unit := spec_check% (List.reverse_reverse)

/--
error: spec_check%: `(fun n : Nat => n)` is not a proof of a proposition; its type is
  Nat → Nat
-/
#guard_msgs in
example : Property Unit := spec_check% (fun n : Nat => n)

private def require (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def settings : Settings :=
  { seed := some 42, maxExamples := 200, database := none }

private def passes (name : String) (p : Property Unit) : IO Report := do
  let r ← check name p settings
  require r.isSuccess r.render
  IO.println s!"ok: spec_check% {name}"
  return r

private def refutes (name : String) (p : Property Unit) (expected : Array String) : IO Unit := do
  let r ← check name p settings
  require (r.outcome == .failed && !r.failures.isEmpty) r.render
  let f := r.failures[0]!
  require (f.annotations == expected) s!"Expected counterexample {expected}, got {r.render}"
  let again ← replay f.blob p settings
  require (again.status == .failed && again.annotations == f.annotations)
    s!"Replay changed the counterexample: {reprStr again}"
  IO.println s!"ok: spec_check% {name} refuted with {expected}"

def run : IO Unit := do
  let _ ← passes "proved theorem" (spec_check% reverseTwice)
  refutes "false axiom under hypothesis" (spec_check% subAddSpec) #["0", "1"]
  let guarded ← passes "hypothesis is a precondition" (spec_check% ltOfLt)
  require (guarded.evaluations > 0 && guarded.stats.invalid > 0)
    s!"Expected some discards and valid runs: {reprStr guarded.stats}"
  refutes "sorry'd theorem" (spec_check% (size := 10) eraseDupsLength) #["[0, 0]"]
  let _ ← passes "instance binder" (spec_check% instanceSpec)
  let _ ← passes "instantiated polymorphic statement" (spec_check% (beqSelf (α := Nat)))
  let _ ← passes "library theorem via term" (spec_check% (@List.reverse_reverse Nat))
  let dep ← passes "dependent Fin hypothesis" (spec_check% dependentSpec)
  require (dep.stats.valid > 0) "Dependent Fin hypothesis produced no valid examples"
  let depHead ← passes "dependent List.head hypothesis" (spec_check% (size := 10) dependentHeadSpec)
  require (depHead.stats.valid > 0) "Dependent List.head hypothesis produced no valid examples"
  refutes "false dependent Fin spec" (spec_check% falseDependentSpec) #["1"]
  refutes "false dependent List.head spec" (spec_check% (size := 10) falseDependentHeadSpec) #["[0]"]
  let _ ← passes "let binding in statement" (spec_check% letBindingSpec)
  let _ ← passes "dependent let binding" (spec_check% depLetSpec)
  let _ ← passes "preserved let binding" letPreservedProp
  refutes "false let binding spec" (spec_check% falseLetBindingSpec) #["0"]
  refutes "partially applied axiom" (spec_check% (subAddSpec 5)) #["6"]
  refutes "chained dependent hypotheses" (spec_check% falseChainedDepSpec) #["2"]
  let _ ← passes "implicit binders after (α := Nat)" (spec_check% (size := 8) (implicitAppendLen (α := Nat)))
  let _ ← passes "List.reverse_append (α := Nat)" (spec_check% (size := 8) (List.reverse_append (α := Nat)))
  let _ ← passes "parenthesized Nat.le_trans" (spec_check% (size := 3) (Nat.le_trans))
  let _ ← passes "implicit dependent Prop hypothesis" (spec_check% (implicitDepHyp))
  let _ ← passes "dependent data binder after Prop hypothesis" (spec_check% (size := 8) depDataAfterProp)
  refutes "false universe-poly implicit binders" (spec_check% (size := 8) (falseRevAppend (α := Nat))) #["[0]", "[1]"]
  let _ ← passes "optParam true binder" (spec_check% optTrueSpec)
  refutes "optParam false binder generates beyond default" (spec_check% optFalseSpec) #["3"]
  refutes "parenthesized optParam false binder" (spec_check% (optFalseSpec)) #["3"]
  let _ ← passes "explicitly supplied optParam argument" (spec_check% (optFalseSpec 2))
  refutes "polymorphic optParam after (α := Nat)" (spec_check% (optPolySpec (α := Nat))) #["3"]
  let autoPass ← passes "autoParam dependent hypothesis" (spec_check% autoDepHypSpec)
  require (autoPass.stats.valid > 0) "autoParam dependent hypothesis produced no valid examples"
  let _ ← passes "parenthesized autoParam dependent hypothesis" (spec_check% (autoDepHypSpec))
  refutes "false autoParam dependent hypothesis" (spec_check% falseAutoDepHypSpec) #["1"]
  refutes "polymorphic autoParam after (α := Nat)" (spec_check% (autoPolySpec (α := Nat))) #["1"]
  let _ ← passes "combined optParam and autoParam" (spec_check% optAndAutoSpec)
  refutes "explicit @optPolySpec Nat" (spec_check% (@optPolySpec Nat)) #["3"]
  refutes "abbrev-aliased optParam (bare)" (spec_check% aliasedOptSpec) #["3"]
  refutes "abbrev-aliased optParam (parenthesized)" (spec_check% (aliasedOptSpec)) #["3"]
  refutes "wildcard type ascription on optParam" (spec_check% (optFalseSpec : _)) #["3"]
  refutes "named second optParam still generates first" (spec_check% (twoOptSpec (b := 3))) #["1"]
  refutes "autoParam referencing earlier optParam" (spec_check% (autoRefEarlierOpt)) #["5"]
  let localOptProp (h : (n : Nat := 0) → n < 3) : Property Unit := spec_check% h
  let localOptParenProp (h : (n : Nat := 0) → n < 3) : Property Unit := spec_check% (h)
  let localLetOptProp : Property Unit :=
    let h : (n : Nat := 0) → n < 3 := @optFalseSpec
    spec_check% h
  let shadowProp (shadowedGlobalSpec : ∀ n : Nat, n < 3) : Property Unit :=
    spec_check% shadowedGlobalSpec
  refutes "local optParam hypothesis" (localOptProp @optFalseSpec) #["3"]
  refutes "parenthesized local optParam hypothesis" (localOptParenProp @optFalseSpec) #["3"]
  refutes "local let-bound optParam alias" localLetOptProp #["3"]
  refutes "local variable shadows global theorem" (shadowProp fun n => optFalseSpec n) #["3"]
  let vacuous ← check "vacuous hypothesis" (spec_check% vacuousSpec) settings
  require (vacuous.outcome == .error) s!"Vacuous hypothesis must not pass: {vacuous.render}"
  IO.println "ok: spec_check% vacuous hypothesis rejected (never passes)"

end Tests.SpecCheck
