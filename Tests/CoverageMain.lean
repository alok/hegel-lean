import Tests.CoverageProbes

/-! Tests of guided search. They check that it is sound and repeatable, that it finds bugs the
branch counters lead to, and that the storage format it shares with the engine has not moved. How
much it helps is measured by `hegel_coverage_sweep`, not here. -/

open Hegel Hegel.Property

private def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def settings (seed : UInt64) (cases : UInt64 := 20000) : Settings :=
  { seed := some seed, maxExamples := cases, database := none }

/-- Every kind of choice the engine makes, at values that stress its encoding. -/
private def everyChoice : Gen (Int × Int × Bool × List Float × ByteArray × String × List Nat) := do
  return (← Gen.int (-(2 ^ 200)) (2 ^ 200), ← Gen.int (-300) 300, ← Gen.bool,
    -- The second range is mostly numbers whose decimal form starts as negative zero's does.
    [← Gen.float,
      ← Gen.float { min := -0.09, max := 0, allowNaN := false, allowInfinity := false }],
    ← Gen.bytes 0 20, ← Gen.text { maxSize := 8 }, ← Gen.list (Gen.nat 0 70000) 0 5)

private def sameValue (a b : Int × Int × Bool × List Float × ByteArray × String × List Nat) : Bool :=
  let (a₁, a₂, a₃, a₄, a₅, a₆, a₇) := a
  let (b₁, b₂, b₃, b₄, b₅, b₆, b₇) := b
  a₁ == b₁ && a₂ == b₂ && a₃ == b₃ && a₄.map (·.toBits) == b₄.map (·.toBits) && a₅.data == b₅.data && a₆ == b₆ &&
    a₇ == b₇

/-- Record a case, store its choices as guided search does, and let the engine replay them. -/
private def storageRoundTrip : IO Unit := do
  let engineIO {α} (action : EIO Internal.EngineError α) : IO α := Internal.engineIO action
  for seed in [:40] do
    let seen ← IO.mkRef #[]
    let property : Property Unit := do
      let value ← draw everyChoice
      seen.modify (·.push value)
    let directory ← IO.FS.createTempDir
    try
      let session ← Internal.newSession "storage" (keepRecords := true)
        { settings seed.toUInt64 20 with phases := #[.generate] }
      let mut entries := #[]
      try
        let mut more ← engineIO (Internal.next session)
        while more do
          let _ ← Internal.execute session property {}
          more ← engineIO (Internal.next session)
          entries := entries.push (← IO.ofExcept (Guided.readEntry (← engineIO (Internal.record session))))
      finally engineIO (Internal.close session)
      let original ← seen.get
      require (entries.size == original.size && original.size ≥ 10) "The engine did not record every case"
      for h : i in [:entries.size] do
        seen.set #[]
        Guided.store directory "storage" entries[i].choices
        let report ← check "storage" (do property; failure "stored" "stored")
          { settings 0 with database := some directory, phases := #[.reuse] }
        let replayed ← seen.get
        require (report.outcome == .failed) s!"The engine did not replay a stored case: {report.render}"
        require (!replayed.isEmpty && replayed.all (sameValue original[i]!))
          s!"Stored choices replayed as other values: {original[i]!} became {replayed}"
        IO.FS.removeDirAll (Guided.keyDirectory directory "storage")
    finally IO.FS.removeDirAll directory
  IO.println "ok: recorded choices replay to the same values"

private def finds (probe : CoverageProbes.Probe) (options : GuidedOptions := {})
    (cases : UInt64 := 20000) : IO GuidedReport := do
  let result ← checkGuided probe.name probe.property (settings 7 cases) options
  require (result.report.outcome == .failed) result.report.render
  let some found := result.report.failures[0]? | throw (IO.userError "No failure reported")
  let again ← replay found.blob probe.property
  require (again.status == .failed && again.origin == found.origin) "The blob does not replay"
  require (result.report.reproduction == .unstored) "A report without a database claims a stored case"
  require (result.report.evaluations > result.searched) "Shrinking was not counted"
  IO.println s!"ok: {probe.name} found in {result.searched} cases, {result.features} features"
  return result

def main : IO Unit := do
  storageRoundTrip

  let first ← finds CoverageProbes.guards
  require first.foundByMutation "Four random bytes matched four constants"
  let blobs (result : GuidedReport) := result.report.failures.map (·.blob)
  let second ← finds CoverageProbes.guards
  require (blobs first == blobs second && first.searched == second.searched &&
    first.corpus == second.corpus) "The same seed searched differently"
  IO.println "ok: a seed fixes the search"
  let _ ← finds CoverageProbes.magic
  let _ ← finds CoverageProbes.sorting

  -- A comparison with a constant leaves no trace in branch counters, so without the operands the
  -- search must miss it. This also shows that the find above came from them.
  let unaided ← checkGuided "magic" CoverageProbes.magic.property (settings 7 5000)
    { comparisons := false, distances := false }
  require (unaided.report.outcome == .passed && unaided.searched == 5000 &&
    unaided.report.evaluations == 5000 && unaided.mutated > 1000) unaided.report.render
  IO.println "ok: a search that finds nothing passes and spends its whole budget"

  let database ← IO.FS.createTempDir
  try
    let stored := { settings 7 with database := some database }
    let result ← checkGuided "stored" CoverageProbes.guards.property stored
    require (result.report.reproduction == .stored "stored") (reprStr result.report.reproduction)
    let again ← check "stored" CoverageProbes.guards.property { stored with maxExamples := 10 }
    require (again.outcome == .failed) "check did not find the stored failure"
    let again ← checkGuided "stored" CoverageProbes.guards.property { stored with maxExamples := 10 }
    require (again.report.outcome == .failed && again.searched ≤ 10) "Guided search did not either"
  finally IO.FS.removeDirAll database
  IO.println "ok: a failure is stored where check looks"

  -- The budget counts valid cases, as `check` does.
  let picky ← checkGuided "picky" (do if (← draw (Gen.nat 0 3)) != 0 then discard) (settings 7 200)
  require (picky.report.outcome == .passed && picky.report.stats.valid == 200 &&
    picky.searched > 400) picky.report.render
  let unused ← checkGuided "empty-alphabet" (do
    let _ ← draw (Gen.text { maxSize := 0, minCodepoint := 0xd800, maxCodepoint := 0xdfff })
    let _ ← draw (Gen.int 0 (2 ^ 300))) (settings 7 500)
  require (unused.report.outcome == .passed) unused.report.render

  -- Old mutants must not come back with later batches, and the ends that the engine draws for
  -- unfinished mutants must differ from batch to batch.
  let drawn ← IO.mkRef (#[] : Array Nat)
  let recorded : Property Unit := do
    let n ← draw (Gen.nat 0 (2 ^ 62))
    drawn.modify (·.push n)
    assertThat (CoverageTargets.distance n 0 == n) "distance"
  let spread ← checkGuided "spread" recorded (settings 7 6400)
  let mut distinct : Std.HashSet Nat := {}
  for n in ← drawn.get do distinct := distinct.insert n
  require (spread.mutated * 2 ≤ spread.searched && spread.mutated > 2000)
    s!"{spread.mutated} mutants of {spread.searched}"
  require (distinct.size > 4000) s!"Only {distinct.size} distinct cases of {spread.searched}"
  IO.println s!"ok: at most half the cases are mutants ({spread.mutated} of {spread.searched}, {distinct.size} distinct)"

  let noDraws ← checkGuided "no-draws" (pure ()) (settings 7 500)
  require (noDraws.report.outcome == .passed) noDraws.report.render
  let discards ← checkGuided "discards" (do let _ ← draw Gen.bool; discard) (settings 7 500)
  require (discards.report.outcome == .error) discards.report.render
  let broken ← checkGuided "error" (do let _ ← draw Gen.bool; throw (.error "broken")) (settings 7 500)
  require (broken.report.outcome == .error) broken.report.render
  let calls ← IO.mkRef 0
  let once : Property Unit := do
    let _ ← draw (Gen.nat 0 1000)
    if (← calls.modifyGet fun n => (n + 1, n + 1)) == 50 then failure "once" "once"
  let flaky ← checkGuided "flaky" once (settings 7 500)
  require (flaky.report.outcome == .nondeterministic) flaky.report.render
  let leaky : Property Unit := do
    let n ← draw (Gen.nat 0 1000)
    resource_ (pure ()) fun _ => if n > 500 then throw (IO.userError "stuck") else pure ()
    if n > 500 then discard
  let leaked ← checkGuided "cleanup" leaky (settings 7 200)
  require (leaked.report.outcome == .error) leaked.report.render
  let refused ← checkGuided "cover" (pure ()) { settings 7 with failOnUncovered := true }
  require (refused.report.outcome == .error && refused.searched == 0) refused.report.render
  IO.println "ok: empty, discarding, broken, flaky and leaking properties are not passes"
