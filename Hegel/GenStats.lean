import Hegel.Model
import Hegel.Runner
import Lean.Elab.Command
import Lean.Elab.SyntheticMVars
import Lean.Data.Json

/-!
# Generator Statistics (`#genstats` and `Hegel.genStats`)

Inspired by Basalt's `Basalt.GenStats`: inspect generator distributions quantitatively before
trusting them to find bugs.

* `#genstats g` runs a polymorphic `[MonadChoice m]` (or `Model.StatGen`) generator purely inside
  Lean's editor (`#eval`) with no native C dependency, automatically deriving structural size and
  head-constructor summaries for plain inductive types.
* `Hegel.genStats gen` measures any native `Hegel.Gen` generator using `Hegel.samples` against
  `libhegel`.

All report formatting uses `Nat`-only arithmetic so summaries are bit-for-bit reproducible across
architectures and testable with `#guard_msgs`.
-/

namespace Hegel.GenStats

/-- Configuration for a pure `#genstats` run over `Model.StatGen`. -/
structure Config where
  draws : Nat := 500
  fuel : Nat := 10000
  seed : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Deterministic summary of integer measurements (`Nat`-only arithmetic). -/
structure NatSummary where
  count : Nat
  min : Nat
  p25 : Nat
  p50 : Nat
  p75 : Nat
  p90 : Nat
  max : Nat
  sum : Nat
  deriving Repr, BEq, Inhabited

/-- Structured generator distribution report, renderable as deterministic text or JSON. -/
structure Report where
  label : String
  draws : Nat
  succeeded : Nat
  discarded : Nat := 0
  outOfFuel : Nat := 0
  uniqueCount : Option Nat := none
  choices : Option NatSummary := none
  sizes : Option NatSummary := none
  categories : Array (String × Nat) := #[]
  mostCommon : Array (String × Nat) := #[]
  samples : Array String := #[]
  deriving Repr, BEq, Inhabited

/-- Render a value onto one line via `Repr`. -/
def reprLine [Repr α] (a : α) : String :=
  ((repr a).pretty 100000).replace "\n" " "

private def padR (s : String) (w : Nat) : String := s ++ "".pushn ' ' (w - s.length)
private def padL (s : String) (w : Nat) : String := "".pushn ' ' (w - s.length) ++ s

private def pctStr (k n : Nat) : String :=
  if n == 0 then "-" else
    let m := (k * 1000 + n / 2) / n
    s!"{m / 10}.{m % 10}%"

private def meanStr (sum count : Nat) : String :=
  if count == 0 then "-" else
    let t := (sum * 10 + count / 2) / count
    s!"{t / 10}.{t % 10}"

private def percentile (sorted : Array Nat) (p : Nat) : Nat :=
  if sorted.isEmpty then 0 else
    let rank := (p * sorted.size + 99) / 100
    let idx := if rank == 0 then 0 else min (sorted.size - 1) (rank - 1)
    sorted[idx]!

private def summarizeNats (values : Array Nat) : Option NatSummary :=
  if values.isEmpty then none
  else
    let sorted := values.qsort (· < ·)
    let sum := sorted.foldl (· + ·) 0
    some {
      count := sorted.size
      min := sorted[0]!
      p25 := percentile sorted 25
      p50 := percentile sorted 50
      p75 := percentile sorted 75
      p90 := percentile sorted 90
      max := sorted[sorted.size - 1]!
      sum }

private def countFrequencies (items : Array String) : Array (String × Nat) := Id.run do
  let sorted := items.qsort (· < ·)
  let mut runs : Array (String × Nat) := #[]
  for item in sorted do
    if h : 0 < runs.size then
      let last := runs[runs.size - 1]
      if last.1 == item then
        runs := runs.set! (runs.size - 1) (last.1, last.2 + 1)
      else
        runs := runs.push (item, 1)
    else
      runs := runs.push (item, 1)
  return runs.qsort fun a b => if a.2 != b.2 then a.2 > b.2 else a.1 < b.1

private def truncateStr (s : String) (limit : Nat := 72) : String :=
  if s.length <= limit then s else String.ofList (s.toList.take (limit - 1)) ++ "…"

/-- Build a `GenStats.Report` from concrete values and optional per-draw choice counts. -/
def summarize (label : String) (draws : Nat) (values : Array α)
    (discarded : Nat := 0) (outOfFuel : Nat := 0)
    (choiceCounts? : Option (Array Nat) := none)
    (size? : Option (α → Nat) := none)
    (repr? : Option (α → String) := none)
    (ctor? : Option (α → String) := none) : Report := Id.run do
  let choices := choiceCounts?.bind summarizeNats
  let sizes := size?.bind fun f => summarizeNats (values.map f)
  let categories := match ctor? with
    | some f => countFrequencies (values.map f)
    | none => #[]
  let (uniqueCount, mostCommon, sampleStrs) := match repr? with
    | some f =>
      let rendered := values.map f
      let runs := countFrequencies rendered
      let repeated := (runs.take 5).filter (·.2 >= 2)
      let samples := (rendered.take 3).map truncateStr
      (some runs.size, repeated, samples)
    | none => (none, #[], #[])
  return {
    label, draws, succeeded := values.size, discarded, outOfFuel
    uniqueCount, choices, sizes, categories, mostCommon, samples := sampleStrs }

/-- Render a deterministic text summary (bit-for-bit stable across architectures). -/
def Report.render (r : Report) : String := Id.run do
  let mut lines : Array String := #[s!"#genstats {r.label} ({r.draws} draws)"]
  lines := lines.push s!"  outcomes: {r.succeeded} ok ({pctStr r.succeeded r.draws}), {r.discarded} discarded, {r.outOfFuel} out-of-fuel"
  if let some u := r.uniqueCount then
    lines := lines.push s!"  diversity: {u} unique ({pctStr u r.succeeded})"
  if let some c := r.choices then
    lines := lines.push s!"  choices:   min={c.min}  p25={c.p25}  p50={c.p50}  p75={c.p75}  p90={c.p90}  max={c.max}  mean={meanStr c.sum c.count}"
  if let some s := r.sizes then
    lines := lines.push s!"  size:      min={s.min}  p25={s.p25}  p50={s.p50}  p75={s.p75}  p90={s.p90}  max={s.max}  mean={meanStr s.sum s.count}"
  if !r.categories.isEmpty then
    let w := r.categories.foldl (fun acc p => max acc p.1.length) 0
    lines := lines.push "  head constructor:"
    for (name, k) in r.categories do
      lines := lines.push s!"    {padR name (w + 2)} {padL (pctStr k r.succeeded) 6} ({k})"
  if !r.mostCommon.isEmpty then
    lines := lines.push "  most common:"
    for (val, k) in r.mostCommon do
      lines := lines.push s!"    {padL (pctStr k r.succeeded) 6} ({k})  {truncateStr val}"
  if !r.samples.isEmpty then
    lines := lines.push "  samples:"
    for s in r.samples do
      lines := lines.push s!"    {s}"
  return String.intercalate "\n" lines.toList

private def natSummaryToJson (s : NatSummary) : Lean.Json :=
  Lean.Json.mkObj [
    ("count", Lean.Json.num s.count),
    ("min", Lean.Json.num s.min),
    ("p25", Lean.Json.num s.p25),
    ("p50", Lean.Json.num s.p50),
    ("p75", Lean.Json.num s.p75),
    ("p90", Lean.Json.num s.p90),
    ("max", Lean.Json.num s.max),
    ("mean", Lean.Json.str (meanStr s.sum s.count))
  ]

/-- Machine-readable JSON encoding of a generator statistics report. -/
def Report.toJson (r : Report) : Lean.Json :=
  Lean.Json.mkObj [
    ("label", Lean.Json.str r.label),
    ("draws", Lean.Json.num r.draws),
    ("succeeded", Lean.Json.num r.succeeded),
    ("discarded", Lean.Json.num r.discarded),
    ("out_of_fuel", Lean.Json.num r.outOfFuel),
    ("unique_count", match r.uniqueCount with | some u => Lean.Json.num u | none => Lean.Json.null),
    ("choices", match r.choices with | some c => natSummaryToJson c | none => Lean.Json.null),
    ("sizes", match r.sizes with | some s => natSummaryToJson s | none => Lean.Json.null),
    ("categories", Lean.Json.arr (r.categories.map fun (k, v) =>
      Lean.Json.mkObj [("name", Lean.Json.str k), ("count", Lean.Json.num v)])),
    ("most_common", Lean.Json.arr (r.mostCommon.map fun (k, v) =>
      Lean.Json.mkObj [("value", Lean.Json.str k), ("count", Lean.Json.num v)])),
    ("samples", Lean.Json.arr (r.samples.map Lean.Json.str))
  ]

/-- Per-category frequency comparison between a baseline and candidate `GenStats.Report`. -/
structure CategoryDelta where
  name : String
  baselineCount : Nat
  candidateCount : Nat
  baselinePctTenths : Nat
  candidatePctTenths : Nat
  deltaPctTenths : Int
  deriving Repr, BEq, Inhabited

/-- Structured comparison between two `GenStats.Report` runs (e.g., before and after tuning).
All percentages use deterministic tenths-of-a-percent (`Nat`/`Int`) arithmetic. -/
structure ReportDiff where
  baselineLabel : String
  candidateLabel : String
  drawsDelta : Int
  succeededDelta : Int
  discardedDelta : Int
  outOfFuelDelta : Int
  baselineDiscardPctTenths : Nat
  candidateDiscardPctTenths : Nat
  discardPctTenthsDelta : Int
  uniqueDelta : Option Int := none
  baselineUniquePctTenths : Option Nat := none
  candidateUniquePctTenths : Option Nat := none
  uniquePctTenthsDelta : Option Int := none
  choicesP50Delta : Option Int := none
  choicesP90Delta : Option Int := none
  choicesMaxDelta : Option Int := none
  sizesP50Delta : Option Int := none
  sizesP90Delta : Option Int := none
  sizesMaxDelta : Option Int := none
  categoryDeltas : Array CategoryDelta := #[]
  deriving Repr, BEq, Inhabited

private def pctTenths (k n : Nat) : Nat :=
  if n == 0 then 0 else (k * 1000 + n / 2) / n

private def formatTenths (t : Nat) : String :=
  s!"{t / 10}.{t % 10}%"

private def formatSignedTenths (d : Int) : String :=
  let sign := if d < 0 then "-" else "+"
  let a := d.natAbs
  s!"{sign}{a / 10}.{a % 10}%"

private def formatSignedInt (d : Int) : String :=
  if d < 0 then toString d else s!"+{d}"

private def optIntDelta (a b : Option Nat) : Option Int :=
  match a, b with
  | some x, some y => some ((y : Int) - (x : Int))
  | _, _ => none

/-- Compare a baseline `GenStats.Report` against a candidate (e.g., tuned or evolved) run. -/
def Report.diff (baseline candidate : Report) : ReportDiff := Id.run do
  let baseDiscPct := pctTenths baseline.discarded baseline.draws
  let candDiscPct := pctTenths candidate.discarded candidate.draws
  let baseUniqPct := baseline.uniqueCount.map (pctTenths · baseline.succeeded)
  let candUniqPct := candidate.uniqueCount.map (pctTenths · candidate.succeeded)
  let mut catNames : Array String := #[]
  for (k, _) in baseline.categories do
    if !catNames.contains k then catNames := catNames.push k
  for (k, _) in candidate.categories do
    if !catNames.contains k then catNames := catNames.push k
  let sortedCats := catNames.qsort (· < ·)
  let catDeltas := sortedCats.map fun name =>
    let bc := (baseline.categories.find? (·.1 == name)).map (·.2) |>.getD 0
    let cc := (candidate.categories.find? (·.1 == name)).map (·.2) |>.getD 0
    let bp := pctTenths bc baseline.succeeded
    let cp := pctTenths cc candidate.succeeded
    { name, baselineCount := bc, candidateCount := cc
      baselinePctTenths := bp, candidatePctTenths := cp
      deltaPctTenths := (cp : Int) - (bp : Int) : CategoryDelta }
  return {
    baselineLabel := baseline.label
    candidateLabel := candidate.label
    drawsDelta := (candidate.draws : Int) - (baseline.draws : Int)
    succeededDelta := (candidate.succeeded : Int) - (baseline.succeeded : Int)
    discardedDelta := (candidate.discarded : Int) - (baseline.discarded : Int)
    outOfFuelDelta := (candidate.outOfFuel : Int) - (baseline.outOfFuel : Int)
    baselineDiscardPctTenths := baseDiscPct
    candidateDiscardPctTenths := candDiscPct
    discardPctTenthsDelta := (candDiscPct : Int) - (baseDiscPct : Int)
    uniqueDelta := optIntDelta baseline.uniqueCount candidate.uniqueCount
    baselineUniquePctTenths := baseUniqPct
    candidateUniquePctTenths := candUniqPct
    uniquePctTenthsDelta := optIntDelta baseUniqPct candUniqPct
    choicesP50Delta := optIntDelta (baseline.choices.map (·.p50)) (candidate.choices.map (·.p50))
    choicesP90Delta := optIntDelta (baseline.choices.map (·.p90)) (candidate.choices.map (·.p90))
    choicesMaxDelta := optIntDelta (baseline.choices.map (·.max)) (candidate.choices.map (·.max))
    sizesP50Delta := optIntDelta (baseline.sizes.map (·.p50)) (candidate.sizes.map (·.p50))
    sizesP90Delta := optIntDelta (baseline.sizes.map (·.p90)) (candidate.sizes.map (·.p90))
    sizesMaxDelta := optIntDelta (baseline.sizes.map (·.max)) (candidate.sizes.map (·.max))
    categoryDeltas := catDeltas }

/-- Render a deterministic human- and agent-readable comparison summary. -/
def ReportDiff.render (d : ReportDiff) : String := Id.run do
  let mut lines : Array String := #[s!"#genstats diff: {d.baselineLabel} -> {d.candidateLabel}"]
  lines := lines.push s!"  outcomes:  ok {formatSignedInt d.succeededDelta}, discarded {formatSignedInt d.discardedDelta} ({formatTenths d.baselineDiscardPctTenths} -> {formatTenths d.candidateDiscardPctTenths}, {formatSignedTenths d.discardPctTenthsDelta}), out-of-fuel {formatSignedInt d.outOfFuelDelta}"
  if let some du := d.uniqueDelta then
    let pctPart := match d.baselineUniquePctTenths, d.candidateUniquePctTenths, d.uniquePctTenthsDelta with
      | some bp, some cp, some dp => s!" ({formatTenths bp} -> {formatTenths cp}, {formatSignedTenths dp})"
      | _, _, _ => ""
    lines := lines.push s!"  diversity: {formatSignedInt du} unique{pctPart}"
  if let (some d50, some d90, some dmax) := (d.choicesP50Delta, d.choicesP90Delta, d.choicesMaxDelta) then
    lines := lines.push s!"  choices:   p50 {formatSignedInt d50}, p90 {formatSignedInt d90}, max {formatSignedInt dmax}"
  if let (some d50, some d90, some dmax) := (d.sizesP50Delta, d.sizesP90Delta, d.sizesMaxDelta) then
    lines := lines.push s!"  size:      p50 {formatSignedInt d50}, p90 {formatSignedInt d90}, max {formatSignedInt dmax}"
  if !d.categoryDeltas.isEmpty then
    lines := lines.push "  categories:"
    for c in d.categoryDeltas do
      lines := lines.push s!"    {c.name}: {formatTenths c.baselinePctTenths} -> {formatTenths c.candidatePctTenths} ({formatSignedTenths c.deltaPctTenths}, {c.baselineCount} -> {c.candidateCount})"
  return String.intercalate "\n" lines.toList

private def optIntToJson : Option Int → Lean.Json
  | some n => Lean.Json.num n
  | none => Lean.Json.null

private def optTenthsToJson : Option Nat → Lean.Json
  | some t => Lean.Json.str (formatTenths t)
  | none => Lean.Json.null

private def optSignedTenthsToJson : Option Int → Lean.Json
  | some t => Lean.Json.str (formatSignedTenths t)
  | none => Lean.Json.null

/-- Machine-readable JSON encoding of a `GenStats.ReportDiff`. -/
def ReportDiff.toJson (d : ReportDiff) : Lean.Json :=
  Lean.Json.mkObj [
    ("baseline_label", Lean.Json.str d.baselineLabel),
    ("candidate_label", Lean.Json.str d.candidateLabel),
    ("draws_delta", Lean.Json.num d.drawsDelta),
    ("succeeded_delta", Lean.Json.num d.succeededDelta),
    ("discarded_delta", Lean.Json.num d.discardedDelta),
    ("out_of_fuel_delta", Lean.Json.num d.outOfFuelDelta),
    ("baseline_discard_percent", Lean.Json.str (formatTenths d.baselineDiscardPctTenths)),
    ("candidate_discard_percent", Lean.Json.str (formatTenths d.candidateDiscardPctTenths)),
    ("discard_percent_delta", Lean.Json.str (formatSignedTenths d.discardPctTenthsDelta)),
    ("unique_delta", optIntToJson d.uniqueDelta),
    ("baseline_unique_percent", optTenthsToJson d.baselineUniquePctTenths),
    ("candidate_unique_percent", optTenthsToJson d.candidateUniquePctTenths),
    ("unique_percent_delta", optSignedTenthsToJson d.uniquePctTenthsDelta),
    ("choices_delta", Lean.Json.mkObj [
      ("p50", optIntToJson d.choicesP50Delta),
      ("p90", optIntToJson d.choicesP90Delta),
      ("max", optIntToJson d.choicesMaxDelta)
    ]),
    ("sizes_delta", Lean.Json.mkObj [
      ("p50", optIntToJson d.sizesP50Delta),
      ("p90", optIntToJson d.sizesP90Delta),
      ("max", optIntToJson d.sizesMaxDelta)
    ]),
    ("categories", Lean.Json.arr (d.categoryDeltas.map fun c =>
      Lean.Json.mkObj [
        ("name", Lean.Json.str c.name),
        ("baseline_count", Lean.Json.num c.baselineCount),
        ("candidate_count", Lean.Json.num c.candidateCount),
        ("baseline_percent", Lean.Json.str (formatTenths c.baselinePctTenths)),
        ("candidate_percent", Lean.Json.str (formatTenths c.candidatePctTenths)),
        ("delta_percent", Lean.Json.str (formatSignedTenths c.deltaPctTenths))
      ]))
  ]

/-- Run `cfg.draws` independent seeded draws of a pure `Model.StatGen α`. -/
def runStatGen (g : Model.StatGen α) (label : String) (cfg : Config := {})
    (size? : Option (α → Nat) := none)
    (repr? : Option (α → String) := none)
    (ctor? : Option (α → String) := none) : Report := Id.run do
  let mut rng := mkStdGen cfg.seed
  let mut values : Array α := #[]
  let mut choiceCounts : Array Nat := #[]
  let mut discarded := 0
  let mut outOfFuel := 0
  for _ in [:cfg.draws] do
    let (rng₁, rng₂) := RandomGen.split rng
    rng := rng₂
    match g.run { rng := rng₁, fuel := cfg.fuel, choices := 0 } with
    | .ok (a, st) =>
      values := values.push a
      choiceCounts := choiceCounts.push st.choices
    | .error .discarded => discarded := discarded + 1
    | .error .outOfFuel => outOfFuel := outOfFuel + 1
  return summarize label cfg.draws values discarded outOfFuel (some choiceCounts) size? repr? ctor?

/-- Helper invoked by the `#genstats` command. -/
def printReport (g : Model.StatGen α) (label : String) (cfg : Config)
    (size? : Option (α → Nat) := none)
    (repr? : Option (α → String) := none)
    (ctor? : Option (α → String) := none) : IO Unit :=
  IO.println (runStatGen g label cfg size? repr? ctor?).render

end Hegel.GenStats

namespace Hegel

/-- Measure distribution statistics of any native `Hegel.Gen α` using `Hegel.samplesWithStats`,
reporting accurate discard and overrun counts alongside value summaries. -/
def genStats [Repr α] (label : String) (gen : Gen α) (draws : Nat := 200)
    (size? : Option (α → Nat) := none)
    (category? : Option (α → String) := none)
    (settings : Settings := {}) : IO GenStats.Report := do
  let res ← samplesWithStats draws gen settings
  let attempts := res.values.size + res.discarded + res.overruns
  return GenStats.summarize label attempts res.values res.discarded res.overruns none
    size? (some GenStats.reprLine) category?

end Hegel

/-! ## Editor-Time `#genstats` Command -/

namespace Hegel.GenStats.Command
open Lean Elab Command Meta

syntax genStatsArg := atomic("(" ident " := ") term ")"

/-- Draw from a pure `[MonadChoice m]` / `Model.StatGen` generator at elaboration time and print
distribution statistics (outcomes, diversity, choice counts, structural sizes, head constructors,
and samples).

```lean
#genstats myGen
#genstats (draws := 1000) (seed := 7) myGen
#genstats (size := fun x => x.length) myGen
```
-/
syntax (name := genStatsCmd) "#genstats " genStatsArg* term : command

private structure Opts extends GenStats.Config where
  size? : Option Term := none
  category? : Option Term := none

private def asNatLit (v : Term) : CommandElabM Nat :=
  match v.raw.isNatLit? with
  | some n => pure n
  | none => throwErrorAt v "expected a numeric literal"

private def parseOpts (args : Array (TSyntax ``genStatsArg)) : CommandElabM Opts := do
  let mut opts : Opts := {}
  for arg in args do
    match arg with
    | `(genStatsArg| ($k:ident := $v:term)) =>
      match k.getId.eraseMacroScopes with
      | `draws => opts := { opts with draws := ← asNatLit v }
      | `fuel => opts := { opts with fuel := ← asNatLit v }
      | `seed => opts := { opts with seed := ← asNatLit v }
      | `size => opts := { opts with size? := some v }
      | `category => opts := { opts with category? := some v }
      | k => throwErrorAt arg "unknown #genstats option '{k}' (expected draws, fuel, seed, size, or category)"
    | _ => throwUnsupportedSyntax
  return opts

private structure CtorShape where
  ctor : Name
  numParams : Nat
  recFields : Array Bool

private def getCtorShapes? (α : Expr) : MetaM (Option (Name × Array CtorShape)) := do
  let αW ← whnfD α
  let fn := αW.getAppFn
  let .const indName lvls := fn | return none
  let env ← getEnv
  let some (.inductInfo iv) := env.find? indName | return none
  if iv.numIndices != 0 then return none
  let params := αW.getAppArgs
  if params.size != iv.numParams then return none
  let mut shapes := #[]
  for c in iv.ctors do
    -- Skip types with private constructors that cannot be pattern-matched via `_root_` names.
    if isPrivateName c then
      return none
    let some (.ctorInfo ci) := env.find? c | return none
    let mut ty := ci.type.instantiateLevelParams ci.levelParams lvls
    for p in params do
      let .forallE _ _ body _ := ty | return none
      ty := body.instantiate1 p
    let recFields ← forallTelescope ty fun fields _ =>
      fields.mapM fun f => do isDefEq (← inferType f) αW
    shapes := shapes.push { ctor := c, numParams := iv.numParams, recFields }
  return some (indName, shapes)

private def builtinSizeTerm? (α : Expr) : MetaM (Option Term) := do
  let αW ← whnfD α
  let .const indName _ := αW.getAppFn | return none
  let args := αW.getAppArgs
  match indName with
  | ``Nat => return some (← `(fun (n : Nat) => n))
  | ``Int => return some (← `(fun (n : Int) => n.natAbs))
  | ``String => return some (← `(fun (s : String) => s.length))
  | ``ByteArray => return some (← `(fun (b : ByteArray) => b.size))
  | ``Array => return some (← `(fun a => a.size))
  | ``List => return some (← `(fun xs => xs.length))
  | ``Fin => return some (← `(fun i => i.val))
  | ``Vector => return some (← `(fun v => v.size))
  | ``Subtype =>
    if args.size >= 1 then
      let inner ← whnfD args[0]!
      if inner.isConstOf ``Nat then
        return some (← `(fun x => x.val))
      else if inner.isConstOf ``Int then
        return some (← `(fun x => x.val.natAbs))
    return none
  | _ => return none

private def rootIdent (n : Name) : Ident := mkIdent (`_root_ ++ n)

private def mkCtorPattern (shape : CtorShape) (fields : Array Term) : CommandElabM Term := do
  let head ← `(@$(rootIdent shape.ctor):ident)
  let mut args : Array Term := #[]
  for _ in [:shape.numParams] do
    args := args.push (← `(_))
  return ⟨Syntax.mkApp head (args ++ fields)⟩

private def mkSizeTerm (αStx : Term) (shapes : Array CtorShape) : CommandElabM Term := do
  let fnId := mkIdent `_genStatsSize
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for shape in shapes do
    let mut fields : Array Term := #[]
    let mut body : Term ← `((1 : Nat))
    for i in [:shape.recFields.size] do
      if shape.recFields[i]! then
        let f := mkIdent (Name.mkSimple s!"a{i}")
        fields := fields.push f
        body ← `($body + $fnId $f)
      else
        fields := fields.push (← `(_))
    let pat ← mkCtorPattern shape fields
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => $body))
  `(let rec $fnId:ident (x : $αStx) : Nat := (match x with $alts:matchAlt*); $fnId)

private def mkCtorTerm (αStx : Term) (shapes : Array CtorShape) : CommandElabM Term := do
  let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
  for shape in shapes do
    let pat ← mkCtorPattern shape (← shape.recFields.mapM fun _ => `(_))
    let shortName := Syntax.mkStrLit (shape.ctor.componentsRev.headD shape.ctor).toString
    alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => $shortName))
  `(fun (x : $αStx) => match x with $alts:matchAlt*)

private def mkOptArg : Option Term → CommandElabM Term
  | some f => `(some ($f))
  | none => `(none)

elab_rules : command
  | `(#genstats $args:genStatsArg* $g:term) => do
    let opts ← parseOpts args
    let (αStx, hasRepr, builtinSize?, shapes?) ← liftTermElabM do
      let α ← mkFreshExprMVar (some (mkSort Level.one))
      discard <| Term.elabTermEnsuringType g (mkApp (mkConst ``Hegel.Model.StatGen) α)
      Term.synthesizeSyntheticMVarsNoPostponing
      let α ← instantiateMVars α
      if α.hasExprMVar then
        throwErrorAt g "#genstats: could not infer the generator's output type"
      let αStx ← PrettyPrinter.delab α
      let hasRepr := (← synthInstance? (← mkAppM ``Repr #[α])).isSome
      let builtinSize? ← builtinSizeTerm? α
      let shapes? ← getCtorShapes? α
      pure (αStx, hasRepr, builtinSize?, shapes?)
    let mut sizeArg? : Option Term := opts.size?.orElse fun _ => builtinSize?
    let mut ctorArg? : Option Term := opts.category?
    if let some (indName, shapes) := shapes? then
      if sizeArg?.isNone && shapes.any (·.recFields.any id) then
        sizeArg? := some (← mkSizeTerm αStx shapes)
      if ctorArg?.isNone && shapes.size > 1 && indName != ``Nat then
        ctorArg? := some (← mkCtorTerm αStx shapes)
    let reprArg? : Option Term ← if hasRepr then pure (some (← `(Hegel.GenStats.reprLine))) else pure none
    let label :=
      let raw := match g.raw.getSubstring? (withLeading := false) (withTrailing := false) with
        | some ss => ss.toString
        | none => toString g.raw
      " ".intercalate ((raw.splitToList Char.isWhitespace).filter (· ≠ ""))
    let cfg ← `({ draws := $(quote opts.draws), fuel := $(quote opts.fuel),
                  seed := $(quote opts.seed) : Hegel.GenStats.Config })
    elabCommand (← `(#eval Hegel.GenStats.printReport (($g) : Hegel.Model.StatGen _)
      $(Syntax.mkStrLit label) $cfg (size? := $(← mkOptArg sizeArg?))
      (repr? := $(← mkOptArg reprArg?)) (ctor? := $(← mkOptArg ctorArg?))))

end Hegel.GenStats.Command
