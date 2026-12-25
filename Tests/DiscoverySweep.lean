import Hegel
import Lean.Data.Json

/-! How often an engine finds bugs it is not told about, over many seeds. The MacIver suite runs
its two default-discovery probes at three seeds each, which is too few to compare engines: this
runs the same probes, and the adjacent-value one, at as many seeds as asked. A miss is a
measurement here, not a test failure; only an engine error makes the process fail. -/

open Hegel Hegel.Property Lean

private structure Probe where
  name : String
  property : Property Unit
  /-- The failure origin that counts as finding the bug. -/
  origin : String

private def seventy : Probe where
  name := "seventy-default-discovery"
  origin := "seventy"
  property := do
    let xs ← draw (Gen.list (Gen.nat 0 1000) 0 100)
    assertThat ((xs.filter (· ≥ 10)).length < 70) "seventy"

private def meanOutsideBounds : Probe where
  name := "multiple-bugs-default-discovery"
  origin := "mean/outside-bounds"
  property := do
    match ← draw (Gen.list Gen.float 0 12) with
    | [] => failure "mean/empty" "minimum of an empty list"
    | xs@(x :: rest) =>
      let low := rest.foldl (fun a b ↦ if b < a then b else a) x
      let high := rest.foldl (fun a b ↦ if b > a then b else a) x
      let mean := xs.foldl (· + ·) 0 / xs.length.toFloat
      assertThat (low ≤ mean && mean ≤ high) "mean/outside-bounds"

private def adjacent : Probe where
  name := "adjacent-uint64"
  origin := "adjacent"
  property := do
    let (m, n) ← draw (Gen.filter (fun (m, n) ↦ m != n)
      (Gen.pair (Gen.int 0 (2^64 - 1)) (Gen.int 0 (2^64 - 1))) 10)
    assertThat ((m - n).natAbs > 1) "adjacent"

/-- Runs every probe at seeds `0 .. count`, writing one JSON line per run and one per summary.
Arguments: seed count (default 200) and examples per seed (default 1000). -/
def main (args : List String) : IO UInt32 := do
  let number (i default : Nat) : IO Nat := match args[i]? with
    | none => pure default
    | some text => match text.toNat? with
      | some n => if 0 < n && n ≤ 100000 then pure n else throw (IO.userError "Count out of range")
      | none => throw (IO.userError s!"Not a count: {text}")
  let seeds ← number 0 200
  let examples ← number 1 1000
  let mut errors := 0
  for probe in #[seventy, meanOutsideBounds, adjacent] do
    let mut found := 0
    for seed in [:seeds] do
      let report ← check probe.name probe.property
        { seed := some seed.toUInt64, maxExamples := examples.toUInt64, database := none }
      let hit := report.failures.any (·.origin == probe.origin)
      let broken := report.outcome != .passed && report.outcome != .failed
      if hit then found := found + 1
      if broken then errors := errors + 1
      IO.println (Json.mkObj [
        ("probe", toJson probe.name), ("seed", toJson seed), ("found", toJson hit),
        ("outcome", toJson (reprStr report.outcome)), ("evaluations", toJson report.evaluations),
        ("message", toJson report.message)]).compress
    IO.println (Json.mkObj [
      ("engine", toJson (← engineVersion)), ("probe", toJson probe.name),
      ("seeds", toJson seeds), ("examples", toJson examples),
      ("found", toJson found), ("missed", toJson (seeds - found))]).compress
  return if errors == 0 then 0 else 1
