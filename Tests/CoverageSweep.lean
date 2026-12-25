import Tests.CoverageProbes
import Lean.Data.Json

/-! Cases and time to a planted bug, by search method, over many seeds. A miss is a measurement,
not a test failure. Arguments: method, seeds as FIRST:COUNT, cases per seed, then
probe names (default all).

  `random`        the engine's own search, exactly as `check` runs it
  `target`        the same, with the number of branches a case reached as a `target` score
  `mutate`        guided search on branch counters alone
  `guided`        guided search on branch counters and comparison operands
  `distance`      `guided`, and a comparison that came nearer to equal than ever counts as new
  `blind`         the control for `guided`: the same mutants and operands, from a corpus that keeps
                  every 127th case instead of those that reached something new
-/

open Hegel Hegel.Property Lean

private def coverageScore (property : Property Unit) : Property Unit := fun context ↦ do
  let lift {α} (action : EIO Internal.EngineError α) : EIO Abort α :=
    action.adapt fun e ↦ .error (toString e)
  lift Internal.coverageReset
  property context
  let (hit, _) ← lift Internal.coverageCommit
  Property.target hit.toFloat "branches" context

private structure Search where
  found : Bool
  searched : Nat
  byMutation : Bool := false
  corpus : Nat := 0
  error : String := ""

private def runOnce (method : String) (probe : CoverageProbes.Probe) (seed cases : Nat) :
    IO Search := do
  let settings : Settings := {
    seed := some seed.toUInt64, maxExamples := cases.toUInt64, database := none
    phases := #[.generate, .target], reportMultipleFailures := false }
  let plain (property : Property Unit) : IO Search := do
    let report ← check probe.name property settings
    return { found := report.outcome == .failed
             searched := report.evaluations - report.stats.confirmations
             error := if report.outcome == .error then report.message else "" }
  let guided (options : GuidedOptions) : IO Search := do
    let result ← checkGuided probe.name probe.property settings options
    return { found := result.report.outcome == .failed, searched := result.searched
             byMutation := result.foundByMutation, corpus := result.corpus
             error := if result.report.isSuccess || result.report.outcome == .failed then ""
               else result.report.message }
  match method with
  | "random" => plain probe.property
  | "target" => plain (coverageScore probe.property)
  | "mutate" => guided { comparisons := false, distances := false }
  | "guided" => guided { distances := false }
  | "distance" => guided {}
  | "blind" => guided { novelty := false, distances := false }
  | other => throw (IO.userError s!"Unknown method {other}")

def main (args : List String) : IO UInt32 := do
  let method :: seeds :: cases :: names := args
    | throw (IO.userError "Usage: hegel_coverage_sweep METHOD SEEDS CASES [PROBE ...]")
  let some [first, count] := (seeds.splitOn ":").mapM (·.toNat?)
    | throw (IO.userError "Bad seeds: expected FIRST:COUNT")
  let some cases := cases.toNat? | throw (IO.userError "Bad case count")
  let mut errors := 0
  for probe in CoverageProbes.all do
    unless names.isEmpty || names.contains probe.name do continue
    let mut found := 0
    let mut total := 0.0
    for seed in [first:first + count] do
      let start ← IO.monoNanosNow
      let outcome ← runOnce method probe seed cases
      let millis := ((← IO.monoNanosNow) - start).toFloat / 1e6
      total := total + millis
      if outcome.found then found := found + 1
      if !outcome.error.isEmpty then errors := errors + 1
      IO.println (Json.mkObj [
        ("probe", toJson probe.name), ("method", toJson method), ("seed", toJson seed),
        ("found", toJson outcome.found), ("cases", toJson outcome.searched),
        ("ms", toJson millis), ("byMutation", toJson outcome.byMutation),
        ("corpus", toJson outcome.corpus), ("error", toJson outcome.error)]).compress
    IO.eprintln s!"{method} {probe.name}: found {found}/{count}, {total / 1000.0} s"
  return if errors == 0 then 0 else 1
