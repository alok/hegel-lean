import Hegel
import Lean.Data.Json

namespace Tests.Observability
open Hegel Hegel.Property

private def require (b : Bool) (msg : String) : IO Unit :=
  unless b do throw (IO.userError msg)

private def settings : Settings :=
  { seed := some 42, maxExamples := 120, database := none }

def run : IO Unit := do
  -- 1. Labels, classify, and deduplication per passing case (discards excluded).
  let labelReport ← check "labels and classify" (do
    let n ← forAll! (Gen.nat 0 20)
    -- Duplicate labels in the same case must count at most once so share <= 100%.
    label "seen"
    label "seen"
    classify (n == 0) "zero"
    classify (n % 2 == 0) "even"
    assume (n < 15)
    featureText "bucket" (if n < 5 then "small" else "medium")
    featureNat "value" n
    -- Non-finite numeric features must be ignored without poisoning quantiles.
    feature "value" (0.0 / 0.0)
    feature "value" (1.0 / 0.0)
  ) settings
  require labelReport.isSuccess labelReport.render
  let some seenStat := labelReport.labels.find? (·.name == "seen")
    | throw (IO.userError "missing 'seen' label")
  require (seenStat.count == labelReport.stats.valid && seenStat.total == labelReport.stats.valid)
    s!"Per-case deduplication failed: {reprStr seenStat}"
  require (labelReport.labels.any (·.name == "bucket=small")) "missing categorical feature label"
  require (labelReport.labels.any (·.name == "bucket=medium")) "missing categorical feature label"
  let some valFeat := labelReport.features.find? (·.name == "value")
    | throw (IO.userError "missing 'value' feature summary")
  require (valFeat.count == labelReport.stats.valid) s!"Feature count mismatch: {reprStr valFeat}"
  require (valFeat.min >= 0.0 && valFeat.max <= 14.0 && valFeat.min <= valFeat.p50 &&
    valFeat.p50 <= valFeat.p90 && valFeat.p90 <= valFeat.max && !valFeat.mean.isNaN)
    s!"Invalid feature quantiles: {reprStr valFeat}"
  require (labelReport.render.contains "Labels:" && labelReport.render.contains "Features:")
    s!"Rendered report missing observability sections:\n{labelReport.render}"
  IO.println "ok: observability/labels classify and feature quantiles"

  -- 2. Soft `cover` emits health warning without failing; `cover!` and `failOnUncovered` reject.
  let softUncovered ← check "soft cover warning" (do
    let n ← forAll! (Gen.nat 0 10)
    cover (n > 100) "impossible" 5.0
    cover (n <= 10) "always" 50.0
  ) settings
  require softUncovered.isSuccess softUncovered.render
  require (softUncovered.healthWarnings.any (·.kind == .uncovered))
    s!"Expected uncovered warning: {reprStr softUncovered.healthWarnings}"
  let some impCov := softUncovered.covers.find? (·.name == "impossible")
    | throw (IO.userError "missing 'impossible' cover")
  require (!impCov.satisfied && impCov.hits == 0) s!"Impossible cover should fail check: {reprStr impCov}"
  let some alwaysCov := softUncovered.covers.find? (·.name == "always")
    | throw (IO.userError "missing 'always' cover")
  require (alwaysCov.satisfied && alwaysCov.hits == softUncovered.stats.valid)
    s!"Always cover should pass check: {reprStr alwaysCov}"

  let enforcedByFlag ← check "failOnUncovered setting" (do
    let n ← forAll! (Gen.nat 0 10)
    cover (n > 100) "impossible" 5.0
  ) { settings with failOnUncovered := true }
  require (enforcedByFlag.outcome == .error && enforcedByFlag.message.contains "Coverage requirement not met")
    s!"failOnUncovered did not reject: {enforcedByFlag.render}"

  let enforcedByBang ← check "required cover!" (do
    let n ← forAll! (Gen.nat 0 10)
    cover! (n > 100) "never-hit" 1.0
  ) settings
  require (enforcedByBang.outcome == .error && enforcedByBang.message.contains "never-hit")
    s!"cover! did not reject: {enforcedByBang.render}"

  let satisfiedBang ← check "satisfied cover!" (do
    let b ← forAll! Gen.bool
    cover! b "true-branch" 10.0
    cover! (!b) "false-branch" 10.0
  ) settings
  require satisfiedBang.isSuccess satisfiedBang.render
  IO.println "ok: observability/cover soft warnings and required enforcement"

  -- 3. Dynamic failure signatures separate multiple bug classes through a single assertion.
  let sigProperty : Property Unit := do
    let n ← forAll! (Gen.int (-50) 50)
    if n < 0 then
      withSignature "bug/negative" do assert! false because "negative value"
    else if n == 0 then
      signature "bug/zero\x00nul"
      assert! false because "zero value"
    else if n >= 10 then
      withSignature "bug/large" do assert! false because "too large"
    else
      -- After `withSignature` exits, default call-site origin must be restored.
      clearSignature
  let sigReport ← check "dynamic failure signatures" sigProperty { settings with reportMultipleFailures := true }
  require (sigReport.outcome == .failed && sigReport.failures.size == 3)
    s!"Expected 3 distinct failures by signature, got {sigReport.failures.size}:\n{sigReport.render}"
  let origins := sigReport.failures.map (·.origin)
  for expected in #["bug/negative", "bug/zero\x00nul", "bug/large"] do
    require (origins.contains expected) s!"Missing signature {expected.quote} in {reprStr origins}"
  for f in sigReport.failures do
    let again ← replay f.blob sigProperty settings
    require (again.status == .failed && again.origin == f.origin && again.annotations == f.annotations)
      s!"Replay failed for dynamic signature {f.origin.quote}: {reprStr again}"
  -- Verify `withSignature` restores previous signature even after catching an inner abort.
  let restoreReport ← check "withSignature restore" (do
    signature "outer-sig"
    try
      withSignature "inner-sig" do throw (.failure "inner-sig" "caught")
    catch _ => pure ()
    assert! false because "outer failure"
  ) settings
  require (restoreReport.outcome == .failed && restoreReport.failures[0]!.origin == "outer-sig")
    s!"withSignature did not restore outer signature: {restoreReport.render}"
  IO.println "ok: observability/dynamic failure signatures, NUL safety, and replay"

  -- 4. Lazy `observe` and `measure`: negative control proves closure is NOT evaluated without sink.
  -- Under Hegel's fatal-panic policy, evaluating `panic!` would immediately abort the process.
  let noSinkReport ← check "lazy observe off" (do
    let n ← forAll! (Gen.nat 0 10)
    observe "never-evaluated" (fun _ => panic! "observe closure was evaluated without a sink")
    let _ ← measure "noop" (pure ())
    assertProp! (n ≤ 10)
  ) { settings with maxExamples := 20 }
  require noSinkReport.isSuccess noSinkReport.render

  -- 4b. Environment override parsing (valid values and explicit rejection of malformed values).
  let envMap (pairs : List (String × String)) (k : String) : Option String :=
    (pairs.find? (·.1 == k)).map (·.2)
  let parsed ← IO.ofExcept <|
    (({} : Settings).applyEnvLookup (envMap [
      ("HEGEL_SEED", "99"), ("HEGEL_EXAMPLES", "250"), ("HEGEL_DATABASE", "none"),
      ("HEGEL_VERBOSITY", "verbose"), ("HEGEL_SHOW_STATISTICS", "true"),
      ("HEGEL_FAIL_ON_UNCOVERED", "1"), ("HEGEL_OBSERVATIONS", ".lake/obs"),
      ("HEGEL_REPORT_JSON", ".lake/rep.jsonl")]) |>.mapError IO.userError)
  require (parsed.seed == some 99 && parsed.maxExamples == 250 && parsed.database.isNone &&
    parsed.verbosity == .verbose && parsed.showStatistics && parsed.failOnUncovered &&
    parsed.observationsDir == some ".lake/obs" && parsed.reportJsonPath == some ".lake/rep.jsonl")
    s!"Unexpected parsed env settings: {reprStr parsed}"
  for (key, badVal) in #[("HEGEL_SEED", "not-a-num"), ("HEGEL_EXAMPLES", "-1"),
      ("HEGEL_VERBOSITY", "loud"), ("HEGEL_SHOW_STATISTICS", "maybe"),
      ("HEGEL_FAIL_ON_UNCOVERED", "2")] do
    match ({} : Settings).applyEnvLookup (envMap [(key, badVal)]) with
    | .ok _ => throw (IO.userError s!"Malformed {key}={badVal} was silently accepted")
    | .error _ => pure ()
  IO.println "ok: observability/lazy observe negative control and HEGEL_* env overrides"

  -- 5. OpenPBTStats JSONL export, Report.toJson, reportJsonPath, and in-process ObservationSink.
  let tmpDir : System.FilePath := ".lake/test-observability"
  if ← tmpDir.pathExists then IO.FS.removeDirAll tmpDir
  let obsDir := tmpDir / "obs"
  let reportJsonFile := tmpDir / "reports.jsonl"
  let sinkCases ← IO.mkRef (#[] : Array ObservationCase)
  let sinkFinished ← IO.mkRef false
  let sink : ObservationSink := {
    onCase := fun c => sinkCases.modify (·.push c)
    onFinish := fun _ => sinkFinished.set true }
  let traced ← checkWithSink "obs/test:case" (do
    let n ← forAll! (Gen.nat 0 10)
    classify (n == 0) "zero"
    cover (n >= 5) "high" 10.0
    featureNat "n" n
    observeNat "doubled" (fun _ => n * 2)
    let _ ← measure "work" (pure ())
    target n.toFloat
    assertProp! (n ≤ 10)
  ) (some sink) {
    settings with
    maxExamples := 25
    observationsDir := some obsDir
    reportJsonPath := some reportJsonFile }
  require traced.isSuccess traced.render
  require (← sinkFinished.get) "ObservationSink.onFinish was not called"
  let captured ← sinkCases.get
  require (captured.size == traced.evaluations && captured.size >= 25)
    s!"Sink case count mismatch: {captured.size} vs {traced.evaluations}"
  require (captured.all fun c =>
    c.observations.any (·.1 == "doubled") && c.observations.any (·.1 == "work (µs)"))
    "Expected lazy observations and measure duration in sink cases"
  -- Verify OpenPBTStats JSONL file parses cleanly with required Tyche schema keys.
  let obsPath := obsDir / Telemetry.safeFileName "obs/test:case"
  let obsText ← IO.FS.readFile obsPath
  let obsLines := (obsText.splitOn "\n").filter (!·.isEmpty)
  require (obsLines.length == traced.evaluations + 1)
    s!"Expected {traced.evaluations + 1} OpenPBTStats lines, got {obsLines.length}"
  let firstJson ← IO.ofExcept (Lean.Json.parse obsLines.head!)
  require ((firstJson.getObjValAs? String "type").toOption == some "test_case")
    s!"First OpenPBTStats record type mismatch: {firstJson.compress}"
  require ((firstJson.getObjValAs? String "property").toOption == some "obs/test:case")
    "OpenPBTStats property name mismatch"
  let some runStart := (firstJson.getObjValAs? Float "run_start").toOption
    | throw (IO.userError s!"Missing numeric run_start in {firstJson.compress}")
  require (runStart > 1700000000.0)
    s!"OpenPBTStats run_start must be Unix epoch seconds, got {runStart}"
  let some firstFeatures := (firstJson.getObjVal? "features").toOption
    | throw (IO.userError "Missing features object in OpenPBTStats test_case")
  require ((firstFeatures.getObjValAs? Bool "cover:high").toOption.isSome)
    s!"Expected boolean cover:high feature in OpenPBTStats, got {firstFeatures.compress}"
  let some firstArgs := (firstJson.getObjVal? "arguments").toOption
    | throw (IO.userError s!"Missing arguments object in OpenPBTStats test_case: {firstJson.compress}")
  require ((firstArgs.getObjValAs? String "arg1").toOption.isSome)
    s!"Expected arg1 in OpenPBTStats arguments, got {firstArgs.compress}"
  require ((firstJson.getObjVal? "coverage").toOption == some Lean.Json.null)
    s!"Expected coverage: null in OpenPBTStats test_case: {firstJson.compress}"
  let lastJson ← IO.ofExcept (Lean.Json.parse obsLines.getLast!)
  require ((lastJson.getObjValAs? String "type").toOption == some "info")
    "Trailing OpenPBTStats record must have type=info"
  -- Verify labeled draws, duplicate labels, and strings containing " = " in OpenPBTStats `arguments`.
  let argCases ← IO.mkRef (#[] : Array ObservationCase)
  let argRep ← checkWithSink "obs/arguments-detail" (do
    let _ ← forAll (pure (42 : Nat)) "x"
    let _ ← forAll (pure "a = b") "msg"
    let _ ← forAll (pure (1 : Nat)) "value"
    let _ ← forAll (pure (2 : Nat)) "value"
    let _ ← forAll! (pure "c = d")
    let _ ← forAll (pure (7 : Nat)) "a = b"
    let _ ← forAll (pure (9 : Nat)) ""
    let _ ← Property.Branch.concurrently (forAll (pure (11 : Nat)) "branchArg") (pure ())
    pure ()
  ) (some { onCase := fun c => argCases.modify (·.push c) }) { settings with maxExamples := 3 }
  require argRep.isSuccess argRep.render
  let acs ← argCases.get
  require (!acs.isEmpty) "Expected captured argument cases"
  let expectedArgs : Array (String × String) :=
    #[("x", "42"), ("msg", "\"a = b\""), ("value", "1"), ("value_2", "2"), ("arg5", "\"c = d\""),
      ("a = b", "7"), ("arg7", "9"), ("branchArg", "11")]
  require (acs[0]!.arguments == expectedArgs)
    s!"Unexpected extracted arguments: {reprStr acs[0]!.arguments} vs {reprStr expectedArgs}"
  let argJson := Telemetry.observationCaseToOpenPBTStatsJson 1700000001.0 acs[0]!
  let some parsedArgObj := (argJson.getObjVal? "arguments").toOption
    | throw (IO.userError "Missing arguments object in argJson")
  require ((parsedArgObj.getObjValAs? String "msg").toOption == some "\"a = b\"" &&
    (parsedArgObj.getObjValAs? String "value_2").toOption == some "2" &&
    (parsedArgObj.getObjValAs? String "arg5").toOption == some "\"c = d\"" &&
    (parsedArgObj.getObjValAs? String "a = b").toOption == some "7" &&
    (parsedArgObj.getObjValAs? String "arg7").toOption == some "9" &&
    (parsedArgObj.getObjValAs? String "branchArg").toOption == some "11")
    s!"Serialized arguments mismatch: {parsedArgObj.compress}"

  -- Verify collision-resistant, deterministic `Telemetry.safeFileName`.
  let longPrefix := String.ofList (List.replicate 130 'x')
  let distinctPropNames : Array String := #[
    "a/b", "a:b", "a_b", "a b",
    longPrefix ++ "1", longPrefix ++ "2",
    "α", "β",
    "", ".", "..", "property"
  ]
  let safeNames := distinctPropNames.map Telemetry.safeFileName
  require (safeNames.toList.eraseDups.length == distinctPropNames.size)
    s!"safeFileName collision detected: {reprStr (distinctPropNames.zip safeNames)}"
  for fn in safeNames do
    require (fn.endsWith ".jsonl" && !fn.contains '/' && !fn.contains '\x00' && fn.length <= 130)
      s!"Unsafe filename generated: {fn.quote}"
  require (Telemetry.safeFileName "obs/test:case" == Telemetry.safeFileName "obs/test:case")
    "safeFileName is not deterministic"
  -- Verify Report.toJson and reportJsonPath.
  let reportLines := ((← IO.FS.readFile reportJsonFile).splitOn "\n").filter (!·.isEmpty)
  require (reportLines.length == 1) s!"Expected 1 report JSON line, got {reportLines.length}"
  let parsedReport ← IO.ofExcept (Lean.Json.parse reportLines.head!)
  require ((parsedReport.getObjValAs? String "outcome").toOption == some "passed")
    "Report JSON outcome mismatch"
  require ((parsedReport.getObjValAs? String "name").toOption == some "obs/test:case")
    "Report JSON name mismatch"

  -- 6. Regression checks for how_generated, measure on abort, signature diff/source,
  -- early-exit sink flushing, sink errors, failing-campaign warnings, and native genStats discards.
  let noShrinkCases ← IO.mkRef (#[] : Array ObservationCase)
  let noShrinkRep ← checkWithSink "no-shrink-how-generated" (do
    let n ← forAll! (Gen.nat 0 100)
    assertProp! (n < 50)
  ) (some { onCase := fun c => noShrinkCases.modify (·.push c) })
    { settings with maxExamples := 50, phases := #[.generate], reportMultipleFailures := true }
  require (noShrinkRep.outcome == .failed) noShrinkRep.render
  -- Nothing is a shrink probe when shrinking is off. The only other executions are the engine's
  -- confirmations, each of which must re-run a failure that generation had already found.
  let nsCases ← noShrinkCases.get
  let (nsReplays, nsSearch) := nsCases.partition (·.howGenerated == "replay")
  require (nsSearch.all (·.howGenerated == "generate"))
    s!"Expected all search cases labeled 'generate' with shrinking disabled, got {reprStr (nsCases.map (·.howGenerated))}"
  require (nsReplays.size == noShrinkRep.stats.confirmations && nsReplays.all fun again =>
      nsSearch.any fun found => found.evaluationIndex < again.evaluationIndex &&
        found.status == "failed" && again.status == "failed" && found.arguments == again.arguments)
    s!"A confirmation did not repeat an earlier failure: {reprStr (nsCases.map fun c => (c.howGenerated, c.status, c.arguments))}"

  let singleFailCases ← IO.mkRef (#[] : Array ObservationCase)
  let singleFailRep ← checkWithSink "single-fail-shrink-transition" (do
    let n ← forAll! (Gen.nat 0 100)
    assertProp! (n < 50)
  ) (some { onCase := fun c => singleFailCases.modify (·.push c) })
    { settings with maxExamples := 50, reportMultipleFailures := false }
  require (singleFailRep.outcome == .failed) singleFailRep.render
  let sfCases ← singleFailCases.get
  let some firstFailIdx := sfCases.findIdx? (·.status == "failed")
    | throw (IO.userError "Missing failing case in single-fail trace")
  require (sfCases[firstFailIdx]!.howGenerated == "generate")
    s!"Discovering failure must be labeled 'generate', got {sfCases[firstFailIdx]!.howGenerated}"
  let sfLabels := sfCases.map fun c => (c.howGenerated, c.status, c.arguments)
  -- The engine first confirms the discovery by repeating it exactly, then goes straight to shrinking.
  -- With one failure to report, it never searches again.
  let afterFailure := sfCases.extract (firstFailIdx + 1) sfCases.size
  let confirmations := afterFailure.takeWhile (·.howGenerated == "replay")
  let probes := afterFailure.extract confirmations.size afterFailure.size
  require (confirmations.size > 0 && confirmations.all fun c =>
      c.status == "failed" && c.arguments == sfCases[firstFailIdx]!.arguments)
    s!"Confirmations must repeat the discovering case: {reprStr sfLabels}"
  require (probes.size > 0 && probes[0]!.howGenerated == "shrink")
    s!"Post-failure probes with reportMultipleFailures=false should be labeled 'shrink': {reprStr sfLabels}"
  require (probes.all fun c => c.howGenerated == "shrink" ||
      (c.howGenerated == "replay" && c.status == "failed"))
    s!"Search cases after the only failure to report: {reprStr sfLabels}"
  require (singleFailRep.stats.confirmations == (sfCases.filter (·.howGenerated == "replay")).size)
    s!"stats.confirmations disagrees with the trace: {reprStr singleFailRep.stats}, {reprStr sfLabels}"
  IO.println s!"ok: observability/{singleFailRep.stats.confirmations} engine confirmation replays counted apart from search"

  -- A flaky failure passes when the engine re-runs it. That pass belongs to the confirmation, so it
  -- must not appear as a generated case or add to any label, feature or validity count.
  let flakyRuns ← IO.mkRef 0
  let flakyCases ← IO.mkRef (#[] : Array ObservationCase)
  let flakyRep ← checkWithSink "flaky-confirmation" (do
    let n ← forAll! (Gen.nat 0 100)
    let run ← flakyRuns.modifyGet fun k => (k, k + 1)
    label "ran"
    featureNat "n" n
    assertProp! (run != 5)
  ) (some { onCase := fun c => flakyCases.modify (·.push c) })
    { settings with maxExamples := 20, reportMultipleFailures := false }
  let fcs ← flakyCases.get
  let passedAs (phase : String) := (fcs.filter fun c => c.status == "passed" && c.howGenerated == phase).size
  require (passedAs "replay" > 0)
    s!"Expected a passing confirmation, got {reprStr (fcs.map fun c => (c.howGenerated, c.status))}"
  require (flakyRep.outcome == .nondeterministic || flakyRep.outcome == .error) flakyRep.render
  require (flakyRep.stats.valid == passedAs "generate" + passedAs "shrink")
    s!"A confirmation was counted as a valid case: {reprStr flakyRep.stats}"
  let flakyGenerated := passedAs "generate"
  require ((flakyRep.labels.find? (·.name == "ran")).any (·.count == flakyGenerated) &&
      (flakyRep.features.find? (·.name == "n")).any (·.count == flakyGenerated))
    s!"A confirmation contaminated generation statistics: {reprStr flakyRep.labels}, {reprStr flakyRep.features}, generated={flakyGenerated}"
  IO.println "ok: observability/passing confirmations of a flaky failure stay out of generation statistics"

  -- `measure` must record duration even when its action aborts with a failure.
  let measCases ← IO.mkRef (#[] : Array ObservationCase)
  let _ ← checkWithSink "measure-on-fail" (do
    let _ ← measure "failing-op" (assert! false because "boom")
    pure ()
  ) (some { onCase := fun c => measCases.modify (·.push c) })
    { settings with maxExamples := 5, phases := #[.generate] }
  require ((← measCases.get).any fun c => c.observations.any (·.1 == "failing-op (µs)"))
    "Property.measure dropped timing observation when inner action aborted"

  -- `withSignature` + `assertEq!` must preserve `FailureEvidence.source` and `FailureEvidence.diff`.
  let sigDiffRep ← check "signature-preserves-diff" (do
    let n ← forAll! (Gen.nat 0 10)
    withSignature "custom/eq-bug" do
      assertEq! n (n + 1)
  ) settings
  require (sigDiffRep.outcome == .failed && !sigDiffRep.failures.isEmpty) sigDiffRep.render
  match sigDiffRep.failures[0]!.evidence with
  | .reconstructed ev =>
    require (ev.source.isSome && ev.diff.isSome)
      s!"withSignature dropped source or diff from FailureEvidence: {reprStr ev}"
  | other => throw (IO.userError s!"Expected reconstructed evidence, got {reprStr other}")

  -- Failing campaigns must not emit spurious `uncovered` health warnings.
  let failCovRep ← check "fail-no-spurious-uncovered" (do
    let n ← forAll! (Gen.nat 0 100)
    cover (n == 99) "rare" 50.0
    assertProp! (n < 10)
  ) settings
  require (failCovRep.outcome == .failed) failCovRep.render
  require (!failCovRep.healthWarnings.any (·.kind == .uncovered))
    s!"Failing campaign emitted spurious uncovered warning: {reprStr failCovRep.healthWarnings}"

  -- Early exits (property error and cleanup failure) must still flush observations, reportJson, and sink.onFinish.
  let errFinish ← IO.mkRef false
  let errObsDir := tmpDir / "err-obs"
  let errJsonPath := tmpDir / "err-reports.jsonl"
  let errRep ← checkWithSink "early-error-flushes" (do
    let n ← forAll! (Gen.nat 0 10)
    label "seen-before-error"
    if n > 0 then throw (.error "synthetic error")
  ) (some { onCase := fun _ => pure (), onFinish := fun _ => errFinish.set true })
    { settings with observationsDir := some errObsDir, reportJsonPath := some errJsonPath }
  require (errRep.outcome == .error && (← errFinish.get)) "Early error did not invoke sink.onFinish"
  require (← (errObsDir / Telemetry.safeFileName "early-error-flushes").pathExists)
    "Early error did not flush OpenPBTStats file"
  require (← errJsonPath.pathExists) "Early error did not append reportJsonPath"

  let cleanFinish ← IO.mkRef false
  let cleanObsDir := tmpDir / "clean-obs"
  let cleanJsonPath := tmpDir / "clean-reports.jsonl"
  let cleanRep ← checkWithSink "cleanup-error-flushes" (do
    let _ ← forAll! (Gen.nat 0 10)
    registerFinalizer (throw (IO.userError "cleanup fail"))
  ) (some { onCase := fun _ => pure (), onFinish := fun _ => cleanFinish.set true })
    { settings with observationsDir := some cleanObsDir, reportJsonPath := some cleanJsonPath }
  require (cleanRep.outcome == .error && (← cleanFinish.get)) "Cleanup error did not invoke sink.onFinish"
  require (← (cleanObsDir / Telemetry.safeFileName "cleanup-error-flushes").pathExists)
    "Cleanup error did not flush OpenPBTStats file"
  require (← cleanJsonPath.pathExists) "Cleanup error did not append reportJsonPath"

  -- Failing ObservationSink callbacks record `.sinkError` health warnings without aborting the campaign.
  let badSinkRep ← checkWithSink "failing-sink-warns" (do
    let _ ← forAll! (Gen.nat 0 5)
    pure ()
  ) (some {
      onCase := fun _ => throw (IO.userError "onCase boom")
      onFinish := fun _ => throw (IO.userError "onFinish boom") })
    { settings with maxExamples := 5 }
  require (badSinkRep.isSuccess && badSinkRep.healthWarnings.any (·.kind == .sinkError))
    s!"Expected passing report with sinkError warnings, got {badSinkRep.render}"

  -- Native `Hegel.genStats` must report true discard counts rather than `draws - succeeded`.
  let discardingGen : Gen Nat := do
    let n ← Gen.nat 0 100
    Gen.assume (n % 2 == 0)
    return n
  let gsDisc ← genStats "even-discarding" discardingGen 40 (settings := settings)
  require (gsDisc.succeeded == 40 && gsDisc.discarded > 0 && gsDisc.draws == gsDisc.succeeded + gsDisc.discarded + gsDisc.outOfFuel)
    s!"Native genStats misreported discards: {reprStr gsDisc}"

  -- Verify worker-branch observations fold back into the root campaign report AND native stats.
  let branchObs ← check "concurrent branch labels" (do
    let _ ← Property.Branch.concurrently (do label "left-branch"; featureNat "left-v" 1)
      (do label "right-branch"; featureNat "right-v" 2)
    pure ()
  ) { settings with maxExamples := 10, showStatistics := true }
  require branchObs.isSuccess branchObs.render
  require (branchObs.labels.any (·.name == "left-branch") && branchObs.labels.any (·.name == "right-branch"))
    s!"Concurrent branch labels did not fold: {reprStr branchObs.labels}"
  require (branchObs.engineOutput.contains "left-branch" && branchObs.engineOutput.contains "right-branch" &&
    branchObs.engineOutput.contains "left-v" && branchObs.engineOutput.contains "right-v")
    s!"Concurrent cloned-handle events missing from native engineOutput:\n{branchObs.engineOutput}"
  require (!branchObs.engineOutput.contains "Starting phase:" && !branchObs.engineOutput.contains "Running test case")
    s!"Quiet/normal verbosity leaked internal verbose lines into engineOutput:\n{branchObs.engineOutput}"

  -- Explicit verbose mode must still surface engine phase/case lines.
  let verboseRep ← check "explicit verbose output" (do
    let n ← forAll! (Gen.nat 0 5)
    assertProp! (n ≤ 5)
  ) { settings with maxExamples := 5, verbosity := .verbose }
  require verboseRep.isSuccess verboseRep.render
  require (verboseRep.engineOutput.contains "Starting phase: Generate")
    s!"Explicit verbose mode did not emit phase markers:\n{verboseRep.engineOutput}"

  -- 7. Native libhegel event/statistics forwarding (`hegel_event`, `hegel_event_value`, `showStatistics`).
  let nativeStatsRep ← check "native statistics output" (do
    let n ← forAll! (Gen.nat 0 10)
    classify (n % 2 == 0) "native-even"
    classify (n % 2 != 0) "native-odd"
    featureNat "native-n" n
    featureText "native-cat" (if n < 5 then "lo" else "hi")
    -- Embedded NULs and non-finite floats must never abort a property via native event forwarding,
    -- and `"nul\x00label"` must stay distinct from literal `"nul\\0label"` in native statistics.
    label "nul\x00label"
    label "nul\\0label"
    feature "nul\x00feat" 2.5
    feature "bad-float" (0.0 / 0.0)
    feature "bad-inf" (1.0 / 0.0)
    assertProp! (n ≤ 10)
  ) { settings with maxExamples := 40, showStatistics := true }
  require nativeStatsRep.isSuccess nativeStatsRep.render
  require (nativeStatsRep.engineOutput.contains "Statistics" &&
    nativeStatsRep.engineOutput.contains "native-even" &&
    nativeStatsRep.engineOutput.contains "native-n" &&
    nativeStatsRep.engineOutput.contains "native-cat=" &&
    nativeStatsRep.engineOutput.contains "* nul\\0label:" &&
    nativeStatsRep.engineOutput.contains "* nul\\\\0label:")
    s!"Expected distinct native libhegel statistics in engineOutput, got:\n{nativeStatsRep.engineOutput}"
  require (nativeStatsRep.labels.any (·.name == "nul\x00label") &&
    nativeStatsRep.labels.any (·.name == "nul\\0label"))
    "Exact Lean labels with embedded NUL and backslash were not preserved"

  -- Direct FFI negative controls: embedded NUL and non-finite float must return HEGEL_E_INVALID_ARG (-5).
  let ffiSession ← (Internal.openSession 5 42 true "" "ffi-event-check" false 4 0).toIO (IO.userError ∘ toString)
  try
    (Internal.startRun ffiSession).toIO (IO.userError ∘ toString)
    require (← (Internal.next ffiSession).toIO (IO.userError ∘ toString)) "Expected active test case"
    match ← (Internal.event ffiSession "bad\x00label").toBaseIO with
    | .error e => require (e.code == -5) s!"Expected code -5 for NUL event label, got {reprStr e}"
    | .ok () => throw (IO.userError "Internal.event accepted embedded NUL")
    match ← (Internal.eventValue ffiSession 1.0 "bad\x00label").toBaseIO with
    | .error e => require (e.code == -5) s!"Expected code -5 for NUL eventValue label, got {reprStr e}"
    | .ok () => throw (IO.userError "Internal.eventValue accepted embedded NUL")
    for bad in #[0.0 / 0.0, 1.0 / 0.0, -1.0 / 0.0] do
      match ← (Internal.eventValue ffiSession bad "x").toBaseIO with
      | .error e => require (e.code == -5) s!"Expected code -5 for non-finite eventValue, got {reprStr e}"
      | .ok () => throw (IO.userError s!"Internal.eventValue accepted non-finite {bad}")
    (Internal.complete ffiSession 0 "").toIO (IO.userError ∘ toString)
  finally
    (Internal.close ffiSession).toIO (IO.userError ∘ toString)

  -- `checkStrategy` must also keep inner native events out of `Report.engineOutput`.
  let stratNative ← checkStrategy "strategy native isolation" (Gen.nat 0 10) (fun n => do
    label "secret-inner-native-event"
    featureNat "secret-inner-native-feat" n
    assume (n % 2 == 0)
  ) 20.0 { settings with maxExamples := 30, showStatistics := true }
  require stratNative.isSuccess stratNative.render
  require (!stratNative.engineOutput.contains "secret-inner-native-event" &&
    !stratNative.engineOutput.contains "secret-inner-native-feat")
    s!"checkStrategy leaked inner native events into engineOutput:\n{stratNative.engineOutput}"
  IO.println "ok: observability/native libhegel event/statistics bindings, NUL/NaN safety, and isolation"

  -- 8. Shrink-phase observability isolation: shrink probes must not contaminate generation stats.
  let shrinkProp : Property Unit := do
    let n ← forAll! (Gen.nat 0 100)
    label "seen"
    cover (n < 5) "small" 1.0
    featureNat "n" n
    assertProp! (n < 5)
  -- Single-failure mode (`reportMultipleFailures := false`): first failure immediately enters shrink.
  let singleCases ← IO.mkRef (#[] : Array ObservationCase)
  let singleRep ← checkWithSink "shrink-isolation-single" shrinkProp
    (some { onCase := fun c => singleCases.modify (·.push c) })
    { settings with maxExamples := 50, reportMultipleFailures := false }
  require (singleRep.outcome == .failed) singleRep.render
  let scs ← singleCases.get
  let genPassedSingle := (scs.filter fun c => c.status == "passed" && c.howGenerated == "generate").size
  let shrinkPassedSingle := (scs.filter fun c => c.status == "passed" && c.howGenerated == "shrink").size
  require (shrinkPassedSingle > 0)
    s!"Expected passing shrink probes to exercise isolation, got 0 (valid={singleRep.stats.valid})"
  require (singleRep.stats.valid == genPassedSingle + shrinkPassedSingle)
    s!"stats.valid contract broken: {singleRep.stats.valid} vs {genPassedSingle} + {shrinkPassedSingle}"
  if genPassedSingle == 0 then
    require (singleRep.labels.isEmpty && singleRep.covers.isEmpty && singleRep.features.isEmpty)
      s!"Shrink probes contaminated empty generation stats: labels={reprStr singleRep.labels}, features={reprStr singleRep.features}"
  else
    let some lblS := singleRep.labels.find? (·.name == "seen")
      | throw (IO.userError "missing 'seen' label in singleRep")
    require (lblS.count == genPassedSingle && lblS.total == genPassedSingle)
      s!"Shrink probes contaminated singleRep labels: {reprStr lblS} vs genPassed={genPassedSingle}"
    let some featS := singleRep.features.find? (·.name == "n")
      | throw (IO.userError "missing 'n' feature in singleRep")
    require (featS.count == genPassedSingle)
      s!"Shrink probes contaminated singleRep features: {reprStr featS} vs genPassed={genPassedSingle}"

  -- Multi-failure mode (`reportMultipleFailures := true`): generation finishes at `maxExamples` valid cases,
  -- then shrink probes must NOT push feature/label/cover totals above `maxExamples`.
  let multiCases ← IO.mkRef (#[] : Array ObservationCase)
  let multiRep ← checkWithSink "shrink-isolation-multi" shrinkProp
    (some { onCase := fun c => multiCases.modify (·.push c) })
    { settings with maxExamples := 10, reportMultipleFailures := true }
  require (multiRep.outcome == .failed) multiRep.render
  let mcs ← multiCases.get
  let genPassedMulti := (mcs.filter fun c => c.status == "passed" && c.howGenerated == "generate").size
  let shrinkPassedMulti := (mcs.filter fun c => c.status == "passed" && c.howGenerated == "shrink").size
  require (genPassedMulti == 10 && shrinkPassedMulti > 0 && multiRep.stats.valid > 10)
    s!"Expected 10 gen passes + shrink passes, got gen={genPassedMulti}, shrink={shrinkPassedMulti}, stats.valid={multiRep.stats.valid}"
  let some lblM := multiRep.labels.find? (·.name == "seen")
    | throw (IO.userError "missing 'seen' label in multiRep")
  let some covM := multiRep.covers.find? (·.name == "small")
    | throw (IO.userError "missing 'small' cover in multiRep")
  let some featM := multiRep.features.find? (·.name == "n")
    | throw (IO.userError "missing 'n' feature in multiRep")
  require (lblM.count == 10 && lblM.total == 10 && covM.total == 10 && featM.count == 10)
    s!"Shrink probes contaminated multiRep stats: lbl={reprStr lblM}, cov={reprStr covM}, feat={reprStr featM}"
  -- Early-exhausted multi-failure mode: generation ends before reaching `maxExamples` due to
  -- high discards (`genPassed == 0`), yet subsequent passing shrink probes (`stats.valid > 0`)
  -- must NEVER contaminate generation-phase labels/covers/features or be tagged `"generate"`.
  let earlyExhaustCases ← IO.mkRef (#[] : Array ObservationCase)
  let earlyExhaustRep ← checkWithSink "shrink-isolation-early-exhaust" (do
    let n ← forAll! (Gen.nat 0 1000)
    assume (n >= 950)
    label "seen-early"
    cover (n < 970) "in-window" 1.0
    featureNat "n-early" n
    assertProp! (n < 970)
  ) (some { onCase := fun c => earlyExhaustCases.modify (·.push c) })
    { settings with maxExamples := 100, reportMultipleFailures := true
                    suppressHealthCheck := #[.filterTooMuch] }
  require (earlyExhaustRep.outcome == .failed) earlyExhaustRep.render
  let eecs ← earlyExhaustCases.get
  let eeGenPassed := (eecs.filter fun c => c.status == "passed" && c.howGenerated == "generate").size
  let eeShrinkPassed := (eecs.filter fun c => c.status == "passed" && c.howGenerated == "shrink").size
  require (eeShrinkPassed > 0 && earlyExhaustRep.stats.valid == eeGenPassed + eeShrinkPassed &&
    eeGenPassed < 100)
    s!"Expected early-exhausted multi-failure shrink probes: gen={eeGenPassed}, shrink={eeShrinkPassed}, valid={earlyExhaustRep.stats.valid}"
  if eeGenPassed == 0 then
    require (earlyExhaustRep.labels.isEmpty && earlyExhaustRep.covers.isEmpty && earlyExhaustRep.features.isEmpty)
      s!"Early-exhausted multi-failure shrink probes contaminated empty gen stats: labels={reprStr earlyExhaustRep.labels}, features={reprStr earlyExhaustRep.features}"
  else
    let some lblEE := earlyExhaustRep.labels.find? (·.name == "seen-early")
      | throw (IO.userError "missing 'seen-early' label")
    let some featEE := earlyExhaustRep.features.find? (·.name == "n-early")
      | throw (IO.userError "missing 'n-early' feature")
    require (lblEE.count == eeGenPassed && lblEE.total == eeGenPassed && featEE.count == eeGenPassed)
      s!"Early-exhausted multi-failure shrink probes contaminated stats: lbl={reprStr lblEE}, feat={reprStr featEE}, gen={eeGenPassed}"

  -- Database reuse phase must be tagged `"reuse"` in OpenPBTStats cases.
  let reuseDb := tmpDir / "reuse-phase-db"
  let reuseFail ← check "reuse-phase-prop" shrinkProp
    { settings with maxExamples := 20, database := some reuseDb, databaseKey := some "reuse-phase-key" }
  require (reuseFail.outcome == .failed) reuseFail.render
  let reuseCases ← IO.mkRef (#[] : Array ObservationCase)
  let reuseAgain ← checkWithSink "reuse-phase-prop" (do
    let n ← forAll! (Gen.nat 0 100)
    assertProp! (n ≤ 100)
  ) (some { onCase := fun c => reuseCases.modify (·.push c) })
    { settings with maxExamples := 5, database := some reuseDb, databaseKey := some "reuse-phase-key" }
  require reuseAgain.isSuccess reuseAgain.render
  let rcs ← reuseCases.get
  require (rcs.any (·.howGenerated == "reuse") && rcs.any (·.howGenerated == "generate"))
    s!"Expected both 'reuse' and 'generate' phases in OpenPBTStats, got: {reprStr (rcs.map (·.howGenerated))}"

  -- Replay of failing property containing label/feature must also succeed cleanly.
  let replayedShrink ← replay multiRep.failures[0]!.blob shrinkProp settings
  require (replayedShrink.status == .failed) s!"Replay with label/feature failed: {reprStr replayedShrink}"
  IO.println "ok: observability/shrink-phase isolation (single, multi, early-exhaust), reuse phase, and replay"

  -- 9. `Report.diff` (text + JSON) and `HEGEL_FILTER` (`filterTests`, `runTestsWithFilter`).
  let baseDiffRep ← check "diff-baseline" (do
    let n ← forAll! (Gen.nat 0 10)
    classify (n >= 8) "high"
    cover (n >= 15) "very-high" 10.0
    featureNat "x" n
  ) { settings with maxExamples := 40 }
  let candDiffRep ← check "diff-candidate" (do
    let n ← forAll! (Gen.nat 10 30)
    classify (n >= 8) "high"
    cover (n >= 15) "very-high" 10.0
    featureNat "x" n
  ) { settings with maxExamples := 40 }
  let rdiff := Report.diff baseDiffRep candDiffRep
  let some covDelta := rdiff.coverDeltas.find? (·.name == "very-high")
    | throw (IO.userError "Report.diff missing 'very-high' cover delta")
  require (covDelta.baselineSatisfied == some false && covDelta.candidateSatisfied == some true &&
    covDelta.deltaPercent > 50.0)
    s!"Unexpected cover delta: {reprStr covDelta}"
  let some featDelta := rdiff.featureDeltas.find? (·.name == "x")
    | throw (IO.userError "Report.diff missing 'x' feature delta")
  require ((featDelta.deltaMean.getD 0.0) > 10.0 && (featDelta.deltaP50.getD 0.0) > 10.0)
    s!"Unexpected feature delta: {reprStr featDelta}"
  require (!rdiff.resolvedHealthWarnings.isEmpty && rdiff.newHealthWarnings.isEmpty)
    s!"Expected resolved uncovered warning in Report.diff: {rdiff.render}"
  let rdiffText := rdiff.render
  require (rdiffText.contains "[fixed] very-high" && rdiffText.contains "Feature deltas:")
    s!"Unexpected ReportDiff.render:\n{rdiffText}"
  let rdiffJson ← IO.ofExcept (Lean.Json.parse rdiff.toJson.compress)
  require ((rdiffJson.getObjValAs? String "baseline_outcome").toOption == some "passed" &&
    (rdiffJson.getObjValAs? String "candidate_outcome").toOption == some "passed")
    s!"ReportDiff JSON outcome mismatch: {rdiffJson.compress}"

  -- Failure origin diffing: new, resolved, and persisting failure origins.
  let failBase ← check "fail-base" (do
    let b ← forAll! Gen.bool
    if b then withSignature "bug/old" do assert! false because "old"
    else withSignature "bug/shared" do assert! false because "shared"
  ) { settings with maxExamples := 40, reportMultipleFailures := true }
  let failCand ← check "fail-cand" (do
    let b ← forAll! Gen.bool
    if b then withSignature "bug/new" do assert! false because "new"
    else withSignature "bug/shared" do assert! false because "shared"
  ) { settings with maxExamples := 40, reportMultipleFailures := true }
  let failDiff := Report.diff failBase failCand
  require (failDiff.newFailureOrigins == #["bug/new"] &&
    failDiff.resolvedFailureOrigins == #["bug/old"] &&
    failDiff.persistingFailureOrigins == #["bug/shared"])
    s!"Unexpected failure origin diff: {reprStr failDiff}"

  -- Boundary inputs for `Report.diff`: empty reports, disjoint sets, NaN feature, and tiny negative delta rounding to +0.0.
  let emptyRep : Report := { name := "empty", outcome := .passed }
  let emptyDiff := Report.diff emptyRep emptyRep
  require (emptyDiff.labelDeltas.isEmpty && emptyDiff.coverDeltas.isEmpty && emptyDiff.featureDeltas.isEmpty &&
    emptyDiff.evaluationsDelta == 0 && (Lean.Json.parse emptyDiff.toJson.compress).isOk)
    s!"Empty Report.diff failed: {emptyDiff.render}"
  let nanBase : Report := {
    name := "nan-base", outcome := .passed
    covers := #[{ name := "only-base", hits := 5, total := 10, minPercent := 10.0, satisfied := true }]
    features := #[{ name := "f", count := 1, min := 0.0, p50 := 0.0 / 0.0, p90 := 1.0, max := 1.0, mean := 0.001 }]
  }
  let nanCand : Report := {
    name := "nan-cand", outcome := .passed
    covers := #[{ name := "only-cand", hits := 0, total := 10, minPercent := 10.0, satisfied := false }]
    features := #[{ name := "f", count := 1, min := 0.0, p50 := 5.0, p90 := 1.0, max := 1.0, mean := 0.0 }]
  }
  let nanDiff := Report.diff nanBase nanCand
  let some fNan := nanDiff.featureDeltas.find? (·.name == "f")
    | throw (IO.userError "Missing 'f' feature delta in nanDiff")
  require (fNan.deltaP50.isNone && (Lean.Json.parse nanDiff.toJson.compress).isOk)
    s!"NaN feature delta should yield none and valid JSON: {reprStr fNan}"
  let nanRendered := nanDiff.render
  require (nanRendered.contains "[removed] only-base" && nanRendered.contains "[new LOW] only-cand" &&
    nanRendered.contains "mean 0.0->0.0 (+0.0)")
    s!"Unexpected boundary ReportDiff.render:\n{nanRendered}"

  -- `HEGEL_FILTER`: matching, comma-separated, skipping unmatched failing tests, and 0-match rejection.
  let suite : Array Test := #[
    { name := "suite/alpha", property := pure (), settings := { settings with maxExamples := 5 } },
    { name := "suite/beta", property := pure (), settings := { settings with maxExamples := 5 } },
    { name := "suite/failing", property := assert! false because "deliberate", settings := { settings with maxExamples := 5 } }
  ]
  require ((filterTests none suite).size == 3 && (filterTests (some " , ") suite).size == 3)
    "Empty HEGEL_FILTER should select all tests"
  require ((filterTests (some "alpha, beta") suite).map (·.name) == #["suite/alpha", "suite/beta"])
    "Comma-separated HEGEL_FILTER mismatch"
  let filteredExit ← runTestsWithFilter (some "alpha, beta") suite
  require (filteredExit == 0) s!"Filtered passing subset returned {filteredExit}"
  let emptyMatchExit ← runTestsWithFilter (some "does-not-exist") suite
  require (emptyMatchExit == 1) s!"Non-matching HEGEL_FILTER must return exit code 1, got {emptyMatchExit}"
  IO.println "ok: observability/Report.diff (text + JSON) and HEGEL_FILTER"

  -- Verify NUL validation on new Settings paths.
  require (!({ observationsDir := some "a\x00b" } : Settings).validate.isOk) "NUL observationsDir"
  require (!({ reportJsonPath := some "a\x00b" } : Settings).validate.isOk) "NUL reportJsonPath"
  -- Clean up temporary files.
  IO.FS.removeDirAll tmpDir
  IO.println "ok: observability/OpenPBTStats JSONL, Report.toJson, sinks, early-exit flush, and concurrent fold"

end Tests.Observability
