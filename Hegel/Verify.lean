import Hegel.Observe
import Hegel.Runner
import Hegel.Tuning

/-!
# Generator Verification, Strategy Checking, and Runtime Weight Tuning

Inspired by Ephyra's `check_generator` / `check_strategy` and Basalt's runtime `Tuning`:
* `checkGenerator` / `checkGeneratorProp` empirically verifies that a generator stays within its
  support predicate, shrinking and replaying any soundness violation while summarizing user metrics;
* `checkStrategy` checks a generator against a property's `assume` preconditions, ensuring the
  generator achieves a healthy in-domain rate without failing on actual property bugs;
* `hillClimbTuning` optimizes runtime `Tuning` weights against an empirical objective (e.g.,
  diversity or size spread) while keeping support invariant by `Model.support_frequencyTuned_eq_oneOf`.
-/

namespace Hegel

/-- Verify that every value drawn from `gen` satisfies `support`, recording user-defined metrics
as `Report.features`. Any soundness violation shrinks and replays like an ordinary property. -/
def checkGenerator [Repr α] (name : String) (gen : Gen α) (support : α → Bool)
    (metrics : α → Array (String × Float) := fun _ => #[])
    (settings : Settings := {}) : IO Report :=
  check name (do
    let value ← Property.forAll gen "generated"
    for (metricName, metricVal) in metrics value do
      Property.feature metricName metricVal
    Property.assertThat (support value) "generator/support"
      s!"Generated value violated support predicate: {reprStr value}") settings

/-- Verify that every value drawn from `gen` satisfies decidable proposition `predicate`. -/
def checkGeneratorProp [Repr α] (name : String) (gen : Gen α) (predicate : α → Prop)
    [DecidablePred predicate]
    (metrics : α → Array (String × Float) := fun _ => #[])
    (settings : Settings := {}) : IO Report :=
  checkGenerator name gen (fun a => decide (predicate a)) metrics settings

/-- Check how well `gen` matches `property`'s precondition domain.
Inputs discarded by `property` count against `"in-domain"` coverage; inputs that pass OR trigger
a property failure both count as in-domain (a real bug in `property` is not a strategy defect).
The inner property runs in an isolated child context so its labels, features, signatures, and
finalizers never leak into the strategy report.
Fails with `Outcome.error` if the in-domain share falls below `minValidPercent`%. -/
def checkStrategy [Repr α] (name : String) (gen : Gen α) (property : α → Property Unit)
    (minValidPercent : Float := 50.0) (settings : Settings := {}) : IO Report :=
  check name (do
    let value ← Property.forAll gen "candidate"
    let outer ← Property.getContext
    let inner ← Property.Context.new outer.session outer.settings false false
    let res ← Property.runInContext inner (property value)
    let innerCleanups ← inner.cleanupDiagnostics.get
    unless innerCleanups.isEmpty do
      outer.cleanupDiagnostics.modify (· ++ innerCleanups)
    match res with
    | .ok () | .error (.failure _ _) =>
      Property.cover! true "in-domain" minValidPercent
    | .error .discard =>
      Property.cover! false "in-domain" minValidPercent
    | .error e => throw e) settings

/-- Result of a bounded coordinate hill-climb over a runtime `Tuning` schedule. -/
structure TuningResult where
  best : Tuning
  bestScore : Float
  initialScore : Float
  evaluations : Nat
  improvements : Nat
  deriving Repr, Inhabited

private def candidateNeighbors (θ : Tuning) : Array Tuning := Id.run do
  let mut out : Array Tuning := #[]
  for i in [:θ.schedules.size] do
    let (base, slope) := θ.schedules[i]!
    let mut seenBases : Array Nat := #[base]
    for b in #[max 1 (base / 2), base + 1, base * 2 + 1] do
      if !seenBases.contains b then
        seenBases := seenBases.push b
        out := out.push { schedules := θ.schedules.set! i (b, slope) }
    let mut seenSlopes : Array Nat := #[slope]
    let slopeSteps :=
      if slope > 1 then #[slope / 2, slope - 1, slope + 1]
      else if slope == 1 then #[0, 2]
      else #[1]
    for s in slopeSteps do
      if !seenSlopes.contains s then
        seenSlopes := seenSlopes.push s
        out := out.push { schedules := θ.schedules.set! i (base, s) }
  return out

/-- Optimize runtime `Tuning` weights for `gen` against a caller-supplied objective `score`
(for example, unique-value count or target feature coverage). Because `Tuning.weight` is always
strictly positive, every returned schedule preserves generator support when used with
`Choice.frequencyTuned`. -/
def hillClimbTuning (gen : Tuning → Gen α) (initial : Tuning) (score : Array α → Float)
    (rounds : Nat := 4) (drawsPerEval : Nat := 80)
    (settings : Settings := { seed := some 42, database := none }) : IO TuningResult := do
  IO.ofExcept (settings.validate.mapError toString)
  let evalScore (θ : Tuning) : IO Float := do
    let xs ← samples drawsPerEval (gen θ) settings
    let s := score xs
    return if s.isNaN || s.isInf then -1.0e300 else s
  let initialScore ← evalScore initial
  let mut best := initial
  let mut bestScore := initialScore
  let mut evaluations := 1
  let mut improvements := 0
  for _ in [:rounds] do
    let mut improved := false
    for cand in candidateNeighbors best do
      let s ← evalScore cand
      evaluations := evaluations + 1
      if s > bestScore then
        best := cand
        bestScore := s
        improvements := improvements + 1
        improved := true
    if !improved then break
  return { best, bestScore, initialScore, evaluations, improvements }

end Hegel
