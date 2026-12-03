import Hegel.Gen.Standard
import Lean.Data.Json
import Lean.Elab.Command

/-!
# Runtime-Addressable Generator Weight Schedules (`Tuning`)

Inspired by Basalt's `Basalt.Tuning`: a generator's branch weights live in an ordinary runtime
value `Tuning` rather than hardcoded constants, so an interactive user or agentic optimization loop
can adjust generator distributions without recompiling Lean.

Each entry `(base, slope)` gives an affine weight in recursion depth `d`:
`max base 1 + d * slope`. Because every weight is provably `≥ 1` (`Tuning.weight_pos`), changing
`Tuning` can bias sampling toward deeper or shallower branches without ever zeroing out a branch or
invalidating generator soundness/completeness proofs.
-/

namespace Hegel

/-- Runtime weight schedule for generator branch sites. Entry `(a, b)` yields weight
`max a 1 + d * b` at recursion depth `d`. A constant weight is `(a, 0)`. -/
structure Tuning where
  schedules : Array (Nat × Nat) := #[]
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Metadata describing one tunable branch site in a generator. -/
structure Tuning.Site where
  name : Lean.Name
  offset : Nat
  arity : Nat
  holes : Array Nat := #[]
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Named collection of tunable branch sites for multi-site generators. -/
structure Tuning.Schema where
  sites : Array Tuning.Site := #[]
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Tuning

/-- Total number of flat schedule entries addressed by `schema`. -/
def Schema.totalEntries (schema : Schema) : Nat :=
  schema.sites.foldl (fun acc site => max acc (site.offset + site.arity)) 0

/-- Build a contiguous `Schema` and matching initial `Tuning` from named per-site `(base, slope)`
schedule arrays, eliminating manual offset arithmetic for multi-site generators. -/
def Schema.ofSites (specs : Array (Lean.Name × Array (Nat × Nat))) : Schema × Tuning := Id.run do
  let mut sites : Array Site := #[]
  let mut schedules : Array (Nat × Nat) := #[]
  for (name, entries) in specs do
    let offset := schedules.size
    let arity := entries.size
    let holes := (Array.range arity).map (offset + ·)
    sites := sites.push { name, offset, arity, holes }
    schedules := schedules ++ entries
  return ({ sites }, { schedules })

/-- Look up a site by name. -/
def Schema.site? (schema : Schema) (name : Lean.Name) : Option Site :=
  schema.sites.find? (·.name == name)

/-- Render a human-readable summary of a `Tuning` schedule against its named `Schema`. -/
def Schema.render (schema : Schema) (θ : Tuning) : String := Id.run do
  let mut lines : Array String := #[]
  for site in schema.sites do
    let mut parts : Array String := #[]
    for i in [:site.arity] do
      let (a, b) := θ.schedules.getD (site.offset + i) (1, 0)
      parts := parts.push s!"({a}, {b})"
    lines := lines.push s!"{site.name} [offset={site.offset}]: [{String.intercalate ", " parts.toList}]"
  return String.intercalate "\n" lines.toList

/-- Encode a `Tuning` schedule grouped by its named `Schema` sites for agentic tooling. -/
def Schema.toJson (schema : Schema) (θ : Tuning) : Lean.Json :=
  Lean.Json.mkObj [
    ("sites", Lean.Json.arr (schema.sites.map fun site =>
      let entries := (Array.range site.arity).map fun i =>
        let (a, b) := θ.schedules.getD (site.offset + i) (1, 0)
        Lean.Json.arr #[Lean.Json.num a, Lean.Json.num b]
      Lean.Json.mkObj [
        ("name", Lean.Json.str site.name.toString),
        ("offset", Lean.Json.num site.offset),
        ("arity", Lean.Json.num site.arity),
        ("schedules", Lean.Json.arr entries)
      ]))
  ]

/-- Weight of flat schedule index `index` at recursion depth `depth`. Always at least 1. -/
def weight (θ : Tuning) (index depth : Nat) : Nat :=
  let p := θ.schedules.getD index (1, 0)
  max p.1 1 + depth * p.2

/-- Every tuned weight is strictly positive for all schedules, indices, and depths. -/
theorem weight_pos (θ : Tuning) (index depth : Nat) : 0 < θ.weight index depth := by
  simp only [weight]
  omega

/-- Every tuned weight is at least 1. -/
theorem weight_ge_one (θ : Tuning) (index depth : Nat) : 1 ≤ θ.weight index depth :=
  weight_pos θ index depth

/-- Weights are monotonically non-decreasing in recursion depth. -/
theorem weight_mono_depth (θ : Tuning) (index : Nat) {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    θ.weight index d₁ ≤ θ.weight index d₂ := by
  simp only [weight]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- Build a constant (depth-independent) weight schedule from positive weights. -/
def ofWeights (weights : Array Nat) : Tuning :=
  { schedules := weights.map fun w => (w, 0) }

/-- Serialize a `Tuning` schedule to JSON for external search or agentic tuning loops. -/
def toJson (θ : Tuning) : Lean.Json :=
  Lean.Json.mkObj [
    ("schedules", Lean.Json.arr (θ.schedules.map fun (a, b) =>
      Lean.Json.arr #[Lean.Json.num a, Lean.Json.num b]))
  ]

/-- Parse a `Tuning` schedule from JSON (`{"schedules": [[a, b], ...]}`). -/
def fromJson? (json : Lean.Json) : Except String Tuning := do
  let arr ← json.getObjValAs? (Array Lean.Json) "schedules"
  let mut schedules : Array (Nat × Nat) := #[]
  for entry in arr do
    let pair ← entry.getArr?
    if pair.size != 2 then
      throw s!"Tuning.fromJson?: expected 2-element [base, slope] pair, got {entry.compress}"
    let a ← pair[0]!.getNat?
    let b ← pair[1]!.getNat?
    schedules := schedules.push (a, b)
  return { schedules }

end Tuning

namespace Gen

/-- Choose among `choices` using runtime affine weights from `θ` starting at `offset` and
recursion depth `depth`. Every weight is provably positive via `Tuning.weight_pos`. -/
def frequencyTuned (θ : Tuning) (offset depth : Nat) (choices : Array (Gen α)) : Gen α :=
  if choices.isEmpty then
    validation "frequencyTuned" "Gen.frequencyTuned: choices must be nonempty"
  else
    let weighted := choices.mapIdx fun i gen => (θ.weight (offset + i) depth, gen)
    frequency weighted

end Gen

namespace Tuning.Syntax
open Lean Elab Command

syntax tuningSiteDecl := "| " ident " => " term,+

/-- Declaratively define a multi-site `Tuning.Schema`, its initial `Tuning` schedule, and one
typed `Tuning.Site` constant per branch site with automatically computed contiguous offsets.

```lean
tuning_schema ArithTuning where
  | kind => (10, 0), (1, 0), (1, 0)
  | binop => (10, 0), (1, 0)
```

Generates `ArithTuning.schema : Hegel.Tuning.Schema`, `ArithTuning.initial : Hegel.Tuning`,
`ArithTuning.kind : Hegel.Tuning.Site`, and `ArithTuning.binop : Hegel.Tuning.Site`.
-/
syntax (name := tuningSchemaCmd) "tuning_schema " ident " where " tuningSiteDecl+ : command

elab_rules : command
  | `(tuning_schema $schemaId:ident where $decls:tuningSiteDecl*) => do
    let schemaName := schemaId.getId
    let mut seen : Array Name := #[]
    let mut offset : Nat := 0
    let mut parsedSites : Array (Ident × Name × Nat × Nat × Array Term) := #[]
    let mut allSchedules : Array Term := #[]
    -- Validate all site declarations before emitting any definitions into the environment.
    for decl in decls do
      match decl with
      | `(tuningSiteDecl| | $siteId:ident => $entries:term,*) =>
        let siteName := siteId.getId.eraseMacroScopes
        if siteName == `schema || siteName == `initial then
          throwErrorAt siteId "tuning_schema: site name '{siteName}' is reserved"
        if seen.contains siteName then
          throwErrorAt siteId "tuning_schema: duplicate site '{siteName}'"
        seen := seen.push siteName
        let entryTerms : Array Term := entries.getElems
        let arity := entryTerms.size
        let holeLits : Array Term := (Array.range arity).map fun i => quote (offset + i)
        parsedSites := parsedSites.push (siteId, siteName, offset, arity, holeLits)
        allSchedules := allSchedules ++ entryTerms
        offset := offset + arity
      | _ => throwUnsupportedSyntax
    let mut siteRefs : Array Term := #[]
    for (siteId, siteName, siteOffset, arity, holeLits) in parsedSites do
      let fullSiteId := mkIdentFrom siteId (schemaName ++ siteName)
      elabCommand (← `(def $fullSiteId:ident : _root_.Hegel.Tuning.Site :=
        { name := $(quote siteName)
          offset := $(quote siteOffset)
          arity := $(quote arity)
          holes := #[$holeLits,*] }))
      siteRefs := siteRefs.push fullSiteId
    let schemaDefId := mkIdentFrom schemaId (schemaName ++ `schema)
    let initDefId := mkIdentFrom schemaId (schemaName ++ `initial)
    elabCommand (← `(def $schemaDefId:ident : _root_.Hegel.Tuning.Schema := { sites := #[$siteRefs,*] }))
    elabCommand (← `(def $initDefId:ident : _root_.Hegel.Tuning := { schedules := #[$allSchedules,*] }))

end Tuning.Syntax
end Hegel
