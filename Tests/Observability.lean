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
  let lastJson ← IO.ofExcept (Lean.Json.parse obsLines.getLast!)
  require ((lastJson.getObjValAs? String "type").toOption == some "info")
    "Trailing OpenPBTStats record must have type=info"
  -- Verify Report.toJson and reportJsonPath.
  let reportLines := ((← IO.FS.readFile reportJsonFile).splitOn "\n").filter (!·.isEmpty)
  require (reportLines.length == 1) s!"Expected 1 report JSON line, got {reportLines.length}"
  let parsedReport ← IO.ofExcept (Lean.Json.parse reportLines.head!)
  require ((parsedReport.getObjValAs? String "outcome").toOption == some "passed")
    "Report JSON outcome mismatch"
  require ((parsedReport.getObjValAs? String "name").toOption == some "obs/test:case")
    "Report JSON name mismatch"
  -- Verify worker-branch observations fold back into the root campaign report.
  let branchObs ← check "concurrent branch labels" (do
    let _ ← Property.Branch.concurrently (label "left-branch") (label "right-branch")
    pure ()
  ) { settings with maxExamples := 10 }
  require branchObs.isSuccess branchObs.render
  require (branchObs.labels.any (·.name == "left-branch") && branchObs.labels.any (·.name == "right-branch"))
    s!"Concurrent branch labels did not fold: {reprStr branchObs.labels}"
  -- Verify NUL validation on new Settings paths.
  require (!({ observationsDir := some "a\x00b" } : Settings).validate.isOk) "NUL observationsDir"
  require (!({ reportJsonPath := some "a\x00b" } : Settings).validate.isOk) "NUL reportJsonPath"
  -- Clean up temporary files.
  IO.FS.removeDirAll tmpDir
  IO.println "ok: observability/OpenPBTStats JSONL, Report.toJson, sinks, and concurrent fold"

end Tests.Observability
