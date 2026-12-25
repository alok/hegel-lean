import Hegel.Property
import Hegel.Report.Style
import Hegel.Telemetry
import Std.Data.HashMap
import Std.Time.DateTime.Timestamp

namespace Hegel

inductive Outcome where
  | passed | failed | error | nondeterministic
  deriving Repr, BEq, Inhabited

inductive CaseStatus where
  | passed | discarded | overrun | failed | error
  deriving Repr, BEq, Inhabited

structure CaseResult where
  status : CaseStatus
  origin : String := ""
  message : String := ""
  annotations : Array String := #[]
  notes : Array Note := #[]
  events : Array PoolEvent := #[]
  cleanupDiagnostics : Array CleanupDiagnostic := #[]
  labels : Array String := #[]
  covers : Array CoverEntry := #[]
  features : Array (String × FeatureValue) := #[]
  observations : Array (String × FeatureValue) := #[]
  arguments : Array (Option String × String) := #[]
  maxTarget : Option Float := none
  deriving Repr, Inhabited

def CaseResult.toEvidence (result : CaseResult) : FailureEvidence :=
  let matched := result.notes.find? fun note =>
    note.isFailure && (note.source.map (·.origin == result.origin) |>.getD true)
  -- Fall back to the terminal failure note when `Property.signature` overrode `result.origin`.
  let note := matched.orElse fun _ => result.notes.reverse.find? (·.isFailure)
  let diff := note.bind fun note => match note.kind with
    | .failure diff | .branchFailure diff => diff
    | _ => none
  {
    message := result.message, notes := result.notes, events := result.events
    source := note.bind (·.source), diff }

def CaseResult.replayReason (result : CaseResult) (expectedOrigin : String) : Option ReplayReason :=
  match result.status with
  | .passed => some .unexpectedSuccess
  | .discarded => some .unexpectedDiscard
  | .overrun => some .exhaustedChoices
  | .error => some (.reconstructionAborted result.message)
  | .failed => if result.origin == expectedOrigin then none else some (.changedOrigin result.origin)

structure Failure where
  origin : String
  blob : String
  message : String
  annotations : Array String
  evidence : FailureEvidenceStatus := .diverged .missingReplayData
  notes : Array Note := #[]
  trace : Trace := {}
  cleanupDiagnostics : Array CleanupDiagnostic := #[]
  deriving Repr, Inhabited

structure Report where
  name : String
  outcome : Outcome
  /-- Body executions during the campaign, including shrinking and the engine's own confirmation
  replays (`Stats.confirmations`); excludes final report replay. -/
  evaluations : Nat := 0
  failures : Array Failure := #[]
  message : String := ""
  stats : Stats := {}
  engineOutput : String := ""
  cleanupDiagnostics : Array CleanupDiagnostic := #[]
  reproduction : Reproduction := .unstored
  labels : Array LabelStat := #[]
  covers : Array CoverStat := #[]
  features : Array FeatureSummary := #[]
  healthWarnings : Array HealthWarning := #[]
  deriving Repr, Inhabited

/-- Pluggable sink receiving every evaluated test case and the finished report. -/
structure ObservationSink where
  onCase : ObservationCase → IO Unit
  onFinish : Report → IO Unit := fun _ => pure ()

def Report.isSuccess (report : Report) : Bool := report.outcome == .passed

/-- Machine-readable JSON encoding of a campaign report for tooling and coding agents. -/
def Report.toJson (report : Report) : Lean.Json :=
  let outcomeStr := match report.outcome with
    | .passed => "passed"
    | .failed => "failed"
    | .error => "error"
    | .nondeterministic => "nondeterministic"
  let evidenceKind (e : FailureEvidenceStatus) : String := match e with
    | .reconstructed _ => "reconstructed"
    | .diverged _ => "diverged"
    | .skipped _ => "skipped"
    | .observed _ => "observed"
  let failuresJson := report.failures.map fun f =>
    Lean.Json.mkObj [
      ("origin", Lean.Json.str f.origin),
      ("message", Lean.Json.str f.message),
      ("blob", Lean.Json.str f.blob),
      ("annotations", Lean.Json.arr (f.annotations.map Lean.Json.str)),
      ("evidence", Lean.Json.str (evidenceKind f.evidence))
    ]
  let reproJson := match report.reproduction with
    | .stored key => Lean.Json.mkObj [("kind", Lean.Json.str "stored"), ("key", Lean.Json.str key)]
    | .unstored => Lean.Json.mkObj [("kind", Lean.Json.str "unstored")]
    | .unreproducible => Lean.Json.mkObj [("kind", Lean.Json.str "unreproducible")]
  Lean.Json.mkObj [
    ("name", Lean.Json.str report.name),
    ("outcome", Lean.Json.str outcomeStr),
    ("evaluations", Lean.Json.num report.evaluations),
    ("message", Lean.Json.str report.message),
    ("stats", Lean.Json.mkObj [
      ("valid", Lean.Json.num report.stats.valid),
      ("invalid", Lean.Json.num report.stats.invalid),
      ("overruns", Lean.Json.num report.stats.overruns),
      ("confirmations", Lean.Json.num report.stats.confirmations)
    ]),
    ("failures", Lean.Json.arr failuresJson),
    ("labels", Lean.Json.arr (report.labels.map Telemetry.labelStatToJson)),
    ("covers", Lean.Json.arr (report.covers.map Telemetry.coverStatToJson)),
    ("features", Lean.Json.arr (report.features.map Telemetry.featureSummaryToJson)),
    ("health_warnings", Lean.Json.arr (report.healthWarnings.map Telemetry.healthWarningToJson)),
    ("reproduction", reproJson)
  ]

/-- Per-label share comparison between a baseline and candidate campaign `Report`. -/
structure LabelDelta where
  name : String
  baselinePercent : Float
  candidatePercent : Float
  deltaPercent : Float
  deriving Repr, BEq, Inhabited

/-- Per-cover hit-rate and status comparison between a baseline and candidate campaign `Report`. -/
structure CoverDelta where
  name : String
  baselinePercent : Float
  candidatePercent : Float
  deltaPercent : Float
  baselineSatisfied : Option Bool
  candidateSatisfied : Option Bool
  deriving Repr, BEq, Inhabited

/-- Per-feature quantile comparison between a baseline and candidate campaign `Report`. -/
structure FeatureDelta where
  name : String
  baselineP50 : Option Float
  candidateP50 : Option Float
  deltaP50 : Option Float
  baselineP90 : Option Float
  candidateP90 : Option Float
  deltaP90 : Option Float
  baselineMean : Option Float
  candidateMean : Option Float
  deltaMean : Option Float
  deriving Repr, BEq, Inhabited

/-- Structured comparison between two campaign `Report`s (e.g., baseline vs tuned/evolved run). -/
structure ReportDiff where
  baselineName : String
  candidateName : String
  baselineOutcome : Outcome
  candidateOutcome : Outcome
  evaluationsDelta : Int
  validDelta : Int
  invalidDelta : Int
  overrunsDelta : Int
  newFailureOrigins : Array String := #[]
  resolvedFailureOrigins : Array String := #[]
  persistingFailureOrigins : Array String := #[]
  labelDeltas : Array LabelDelta := #[]
  coverDeltas : Array CoverDelta := #[]
  featureDeltas : Array FeatureDelta := #[]
  newHealthWarnings : Array HealthWarning := #[]
  resolvedHealthWarnings : Array HealthWarning := #[]
  deriving Repr, Inhabited

private def outcomeName : Outcome → String
  | .passed => "passed"
  | .failed => "failed"
  | .error => "error"
  | .nondeterministic => "nondeterministic"

private def formatSignedFloat1 (x : Float) : String :=
  if x.isNaN || x.isInf then Telemetry.formatFloat1 x
  else
    let s := Telemetry.formatFloat1 x
    if s.startsWith "-" then s else "+" ++ s

private def formatSignedInt (d : Int) : String :=
  if d < 0 then toString d else s!"+{d}"

private def optFloatDelta (a b : Option Float) : Option Float :=
  match a, b with
  | some x, some y =>
    let d := y - x
    if d.isNaN || d.isInf then none else some d
  | _, _ => none

private def optFloatToJson : Option Float → Lean.Json
  | some x => Telemetry.floatToJson x
  | none => Lean.Json.null

private def optBoolToJson : Option Bool → Lean.Json
  | some b => Lean.Json.bool b
  | none => Lean.Json.null

/-- Compare a baseline `Report` against a candidate `Report` to inspect outcome changes,
new/resolved failure origins, coverage/label deltas, feature quantile shifts, and health warnings. -/
def Report.diff (baseline candidate : Report) : ReportDiff := Id.run do
  let mut baseOrigins : Array String := #[]
  for f in baseline.failures do
    if !baseOrigins.contains f.origin then baseOrigins := baseOrigins.push f.origin
  let mut candOrigins : Array String := #[]
  for f in candidate.failures do
    if !candOrigins.contains f.origin then candOrigins := candOrigins.push f.origin
  let newFailureOrigins := (candOrigins.filter (!baseOrigins.contains ·)).qsort (· < ·)
  let resolvedFailureOrigins := (baseOrigins.filter (!candOrigins.contains ·)).qsort (· < ·)
  let persistingFailureOrigins := (candOrigins.filter (baseOrigins.contains ·)).qsort (· < ·)

  let mut labelNames : Array String := #[]
  for l in baseline.labels do
    if !labelNames.contains l.name then labelNames := labelNames.push l.name
  for l in candidate.labels do
    if !labelNames.contains l.name then labelNames := labelNames.push l.name
  let labelDeltas := (labelNames.qsort (· < ·)).map fun name =>
    let bp := (baseline.labels.find? (·.name == name)).map (·.percent) |>.getD 0.0
    let cp := (candidate.labels.find? (·.name == name)).map (·.percent) |>.getD 0.0
    { name, baselinePercent := bp, candidatePercent := cp, deltaPercent := cp - bp : LabelDelta }

  let mut coverNames : Array String := #[]
  for c in baseline.covers do
    if !coverNames.contains c.name then coverNames := coverNames.push c.name
  for c in candidate.covers do
    if !coverNames.contains c.name then coverNames := coverNames.push c.name
  let coverDeltas := (coverNames.qsort (· < ·)).map fun name =>
    let bc? := baseline.covers.find? (·.name == name)
    let cc? := candidate.covers.find? (·.name == name)
    let bp := bc?.map (·.percent) |>.getD 0.0
    let cp := cc?.map (·.percent) |>.getD 0.0
    { name, baselinePercent := bp, candidatePercent := cp, deltaPercent := cp - bp
      baselineSatisfied := bc?.map (·.satisfied)
      candidateSatisfied := cc?.map (·.satisfied) : CoverDelta }

  let mut featureNames : Array String := #[]
  for f in baseline.features do
    if !featureNames.contains f.name then featureNames := featureNames.push f.name
  for f in candidate.features do
    if !featureNames.contains f.name then featureNames := featureNames.push f.name
  let featureDeltas := (featureNames.qsort (· < ·)).map fun name =>
    let bf? := baseline.features.find? (·.name == name)
    let cf? := candidate.features.find? (·.name == name)
    let bp50 := bf?.map (·.p50)
    let cp50 := cf?.map (·.p50)
    let bp90 := bf?.map (·.p90)
    let cp90 := cf?.map (·.p90)
    let bmean := bf?.map (·.mean)
    let cmean := cf?.map (·.mean)
    { name
      baselineP50 := bp50, candidateP50 := cp50, deltaP50 := optFloatDelta bp50 cp50
      baselineP90 := bp90, candidateP90 := cp90, deltaP90 := optFloatDelta bp90 cp90
      baselineMean := bmean, candidateMean := cmean, deltaMean := optFloatDelta bmean cmean : FeatureDelta }

  let newHealthWarnings := candidate.healthWarnings.filter (!baseline.healthWarnings.contains ·)
  let resolvedHealthWarnings := baseline.healthWarnings.filter (!candidate.healthWarnings.contains ·)

  return {
    baselineName := baseline.name
    candidateName := candidate.name
    baselineOutcome := baseline.outcome
    candidateOutcome := candidate.outcome
    evaluationsDelta := (candidate.evaluations : Int) - (baseline.evaluations : Int)
    validDelta := (candidate.stats.valid : Int) - (baseline.stats.valid : Int)
    invalidDelta := (candidate.stats.invalid : Int) - (baseline.stats.invalid : Int)
    overrunsDelta := (candidate.stats.overruns : Int) - (baseline.stats.overruns : Int)
    newFailureOrigins, resolvedFailureOrigins, persistingFailureOrigins
    labelDeltas, coverDeltas, featureDeltas
    newHealthWarnings, resolvedHealthWarnings }

/-- Render a concise human- and agent-readable summary of a `ReportDiff`. -/
def ReportDiff.render (d : ReportDiff) : String := Id.run do
  let mut lines : Array String := #[
    s!"DIFF {d.baselineName} -> {d.candidateName}: {outcomeName d.baselineOutcome} -> {outcomeName d.candidateOutcome}",
    s!"  stats: evals {formatSignedInt d.evaluationsDelta}, valid {formatSignedInt d.validDelta}, invalid {formatSignedInt d.invalidDelta}, overruns {formatSignedInt d.overrunsDelta}"
  ]
  if !d.newFailureOrigins.isEmpty then
    lines := lines.push ("  new failures: " ++ String.intercalate ", " d.newFailureOrigins.toList)
  if !d.resolvedFailureOrigins.isEmpty then
    lines := lines.push ("  resolved failures: " ++ String.intercalate ", " d.resolvedFailureOrigins.toList)
  if !d.persistingFailureOrigins.isEmpty then
    lines := lines.push ("  persisting failures: " ++ String.intercalate ", " d.persistingFailureOrigins.toList)
  if !d.coverDeltas.isEmpty then
    lines := lines.push "  Coverage deltas:"
    for c in d.coverDeltas do
      let tag := match c.baselineSatisfied, c.candidateSatisfied with
        | some false, some true => "fixed"
        | some true, some false => "REGRESSED"
        | none, some true => "new ok"
        | none, some false => "new LOW"
        | some _, none => "removed"
        | _, some true => "ok"
        | _, _ => "LOW"
      lines := lines.push s!"    [{tag}] {c.name}: {Telemetry.formatFloat1 c.baselinePercent}% -> {Telemetry.formatFloat1 c.candidatePercent}% ({formatSignedFloat1 c.deltaPercent}%)"
  if !d.labelDeltas.isEmpty then
    lines := lines.push "  Label deltas:"
    for l in d.labelDeltas do
      lines := lines.push s!"    {l.name}: {Telemetry.formatFloat1 l.baselinePercent}% -> {Telemetry.formatFloat1 l.candidatePercent}% ({formatSignedFloat1 l.deltaPercent}%)"
  if !d.featureDeltas.isEmpty then
    lines := lines.push "  Feature deltas:"
    for f in d.featureDeltas do
      let fmtOpt (o : Option Float) := match o with | some x => Telemetry.formatFloat1 x | none => "-"
      let fmtSigned (o : Option Float) := match o with | some x => formatSignedFloat1 x | none => "-"
      lines := lines.push s!"    {f.name}: p50 {fmtOpt f.baselineP50}->{fmtOpt f.candidateP50} ({fmtSigned f.deltaP50}), p90 {fmtOpt f.baselineP90}->{fmtOpt f.candidateP90} ({fmtSigned f.deltaP90}), mean {fmtOpt f.baselineMean}->{fmtOpt f.candidateMean} ({fmtSigned f.deltaMean})"
  if !d.newHealthWarnings.isEmpty then
    lines := lines.push "  New health warnings:"
    for w in d.newHealthWarnings do
      lines := lines.push s!"    [{Telemetry.healthWarningKindName w.kind}] {w.message}"
  if !d.resolvedHealthWarnings.isEmpty then
    lines := lines.push "  Resolved health warnings:"
    for w in d.resolvedHealthWarnings do
      lines := lines.push s!"    [{Telemetry.healthWarningKindName w.kind}] {w.message}"
  return String.intercalate "\n" lines.toList

/-- Machine-readable JSON encoding of a `ReportDiff` for automated agent loops. -/
def ReportDiff.toJson (d : ReportDiff) : Lean.Json :=
  Lean.Json.mkObj [
    ("baseline_name", Lean.Json.str d.baselineName),
    ("candidate_name", Lean.Json.str d.candidateName),
    ("baseline_outcome", Lean.Json.str (outcomeName d.baselineOutcome)),
    ("candidate_outcome", Lean.Json.str (outcomeName d.candidateOutcome)),
    ("stats_delta", Lean.Json.mkObj [
      ("evaluations", Lean.Json.num d.evaluationsDelta),
      ("valid", Lean.Json.num d.validDelta),
      ("invalid", Lean.Json.num d.invalidDelta),
      ("overruns", Lean.Json.num d.overrunsDelta)
    ]),
    ("new_failure_origins", Lean.Json.arr (d.newFailureOrigins.map Lean.Json.str)),
    ("resolved_failure_origins", Lean.Json.arr (d.resolvedFailureOrigins.map Lean.Json.str)),
    ("persisting_failure_origins", Lean.Json.arr (d.persistingFailureOrigins.map Lean.Json.str)),
    ("label_deltas", Lean.Json.arr (d.labelDeltas.map fun l =>
      Lean.Json.mkObj [
        ("name", Lean.Json.str l.name),
        ("baseline_percent", Telemetry.floatToJson l.baselinePercent),
        ("candidate_percent", Telemetry.floatToJson l.candidatePercent),
        ("delta_percent", Telemetry.floatToJson l.deltaPercent)
      ])),
    ("cover_deltas", Lean.Json.arr (d.coverDeltas.map fun c =>
      Lean.Json.mkObj [
        ("name", Lean.Json.str c.name),
        ("baseline_percent", Telemetry.floatToJson c.baselinePercent),
        ("candidate_percent", Telemetry.floatToJson c.candidatePercent),
        ("delta_percent", Telemetry.floatToJson c.deltaPercent),
        ("baseline_satisfied", optBoolToJson c.baselineSatisfied),
        ("candidate_satisfied", optBoolToJson c.candidateSatisfied)
      ])),
    ("feature_deltas", Lean.Json.arr (d.featureDeltas.map fun f =>
      Lean.Json.mkObj [
        ("name", Lean.Json.str f.name),
        ("baseline_p50", optFloatToJson f.baselineP50),
        ("candidate_p50", optFloatToJson f.candidateP50),
        ("delta_p50", optFloatToJson f.deltaP50),
        ("baseline_p90", optFloatToJson f.baselineP90),
        ("candidate_p90", optFloatToJson f.candidateP90),
        ("delta_p90", optFloatToJson f.deltaP90),
        ("baseline_mean", optFloatToJson f.baselineMean),
        ("candidate_mean", optFloatToJson f.candidateMean),
        ("delta_mean", optFloatToJson f.deltaMean)
      ])),
    ("new_health_warnings", Lean.Json.arr (d.newHealthWarnings.map Telemetry.healthWarningToJson)),
    ("resolved_health_warnings", Lean.Json.arr (d.resolvedHealthWarnings.map Telemetry.healthWarningToJson))
  ]

private def Report.renderBody (report : Report) (style : ReportStyle) : String := Id.run do
  let style := { style with color := false }
  let status := match report.outcome with
    | .passed => "PASS"
    | .failed => "FAIL"
    | .error => "ERROR"
    | .nondeterministic => "NONDETERMINISTIC"
  let mut out := s!"{status} {report.name} ({report.evaluations} evaluations)"
  if !report.message.isEmpty then out := out ++ "\n  " ++ report.message
  for failure in report.failures do
    out := out ++ s!"\n  {failure.origin}: {failure.message}"
    if failure.trace.steps.any (·.index != 0) then
      out := out ++ "\n" ++ Trace.renderWith style failure.trace
    if failure.notes.isEmpty then
      for note in failure.annotations do out := out ++ "\n    " ++ note
    else out := out ++ "\n" ++ Journal.renderWith style failure.notes
    match failure.evidence with
    | .diverged reason => out := out ++ "\n  Replay diverged: " ++ reason.render
    | .skipped .afterCleanupFailure =>
      out := out ++ "\n  Reconstruction skipped after an earlier cleanup failure"
    | .skipped .afterReconstructionAbort =>
      out := out ++ "\n  Reconstruction skipped after an earlier reconstruction error"
    | .observed _ => out := out ++ "\n  Observed during execution; no deterministic reconstruction"
    | .reconstructed _ => pure ()
    if !failure.blob.isEmpty then out := out ++ "\n  Replay blob: " ++ failure.blob
  for diagnostic in report.cleanupDiagnostics do
    out := out ++ "\n  Cleanup failed: " ++ diagnostic.message
  if !report.labels.isEmpty then
    out := out ++ "\n  Labels:"
    for lbl in report.labels do
      out := out ++ s!"\n    {lbl.name}: {Telemetry.formatPercent lbl.count lbl.total} ({lbl.count}/{lbl.total})"
  if !report.covers.isEmpty then
    out := out ++ "\n  Coverage:"
    for cov in report.covers do
      let tag := if cov.satisfied then "ok" else "LOW"
      out := out ++ s!"\n    [{tag}] {cov.name}: {Telemetry.formatPercent cov.hits cov.total} ({cov.hits}/{cov.total}, min {Telemetry.formatFloat1 cov.minPercent}%)"
  if !report.features.isEmpty then
    out := out ++ "\n  Features:"
    for feat in report.features do
      out := out ++ s!"\n    {feat.name}: min={Telemetry.formatFloat1 feat.min}, p50={Telemetry.formatFloat1 feat.p50}, p90={Telemetry.formatFloat1 feat.p90}, max={Telemetry.formatFloat1 feat.max}, mean={Telemetry.formatFloat1 feat.mean} (n={feat.count})"
  if !report.healthWarnings.isEmpty then
    out := out ++ "\n  Health warnings:"
    for warning in report.healthWarnings do
      out := out ++ s!"\n    [{Telemetry.healthWarningKindName warning.kind}] {warning.message}"
  if !report.engineOutput.isEmpty then out := out ++ "\n" ++ report.engineOutput
  match report.reproduction with
  | .stored key => out := out ++ "\n  " ++ style.phrases.stored key
  | .unreproducible => out := out ++ "\n  " ++ style.phrases.unreproducible
  | .unstored => pure ()
  return out

def Report.render (report : Report) : String := report.renderBody {}

def Report.renderAnsi (report : Report) : String :=
  ReportStyle.finish { color := true } report.render

def Report.renderRichWith (report : Report) (style : ReportStyle) : IO String := do
  let style ← style.resolve
  let mut text := report.renderBody style
  let mut sources : Array SourceLocation := #[]
  for failure in report.failures do
    for note in failure.notes do
      if note.isFailure || note.isDrawn then
        if let some source := note.source then
          if !sources.contains source then
            sources := sources.push source
            let listing ← Journal.renderSource source style.sourceContext
            text := text ++ "\n" ++ ReportStyle.limitLines style.maxSourceLines listing
  return style.finish text

def Report.renderRich (report : Report) : IO String := report.renderRichWith {}

def Report.renderRichAnsiWith (report : Report) (style : ReportStyle) : IO String :=
  report.renderRichWith { style with color := true }

def Report.renderRichAnsi (report : Report) : IO String := report.renderRichAnsiWith {}

def Report.renderAuto (report : Report) : IO String := do
  let noColor ← IO.getEnv "NO_COLOR"
  let term ← IO.getEnv "TERM"
  report.renderRichWith {
    color := noColor.isNone && term.isSome && term != some "dumb"
    preference := .auto }

/-- Raise an IO error for failures, inconclusive campaigns, and execution errors. -/
def Report.throwOnFailure (report : Report) : IO Unit :=
  unless report.isSuccess do throw (IO.userError report.render)

def Internal.engineIO (action : EIO Internal.EngineError α) : IO α :=
  action.adapt (IO.userError ∘ toString)

open Internal (engineIO)

/-- Open and start a run. With `keepRecords`, `Internal.record` returns each case's observation. -/
def Internal.newSession (name : String) (settings : Settings) (keepRecords : Bool := false) :
    IO Internal.Session.type := do
  let session ← engineIO <| Internal.openSession settings.maxExamples (settings.seed.getD 0)
    settings.seed.isSome (settings.database.map toString |>.getD "") name
    settings.reportMultipleFailures settings.phaseMask settings.healthCheckMask
  try
    engineIO (settings.configure session)
    if keepRecords then engineIO (Internal.keepRecords session)
    engineIO (Internal.startRun session)
    return session
  catch e =>
    engineIO (Internal.close session)
    throw e

/-- The engine rejects empty failure origins, and shows origins in diagnostics, where a NUL would
end the text. Origins that are empty, contain NUL, or already look escaped cross the boundary as
hex-encoded UTF-8 behind a prefix, which keeps every Lean origin distinct and byte-exact. Other
origins pass unchanged. -/
private def originEscape : String := "\x1bhegel-origin:"

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def engineOrigin (origin : String) : String :=
  if origin.isEmpty || origin.contains '\x00' || origin.startsWith originEscape then
    originEscape ++ String.ofList (origin.toUTF8.data.toList.flatMap fun byte =>
      [hexDigit (byte.toNat / 16), hexDigit (byte.toNat % 16)])
  else origin

private def leanOrigin (origin : String) : String := Id.run do
  if !origin.startsWith originEscape then return origin
  let digits := (origin.drop originEscape.length).toString.toList.toArray
  if digits.size % 2 != 0 then return origin
  let value (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else none
  let mut bytes := ByteArray.empty
  for i in [:digits.size / 2] do
    let some hi := value digits[2 * i]! | return origin
    let some lo := value digits[2 * i + 1]! | return origin
    bytes := bytes.push (hi * 16 + lo).toUInt8
  return (String.fromUTF8? bytes).getD origin

/-- The one-line failure summary and full diagnostic the engine requires with a failing case.
Neither may be empty, and the summary may not span lines. -/
private def failureText (origin message : String) : String × String :=
  let detail := if !message.isEmpty then message
    else if !origin.isEmpty then origin else "property failed"
  let summary := match detail.splitOn "\n" with
    | first :: _ :: _ => first ++ " …"
    | _ => detail
  (summary, detail)

/-- Run the property once on the session's live case and report the result to the engine. -/
def Internal.execute (session : Internal.Session.type) (property : Property Unit)
    (settings : Settings) (traceObservations : Bool := false) : IO CaseResult := do
  let context ← Property.Context.new session settings traceObservations
  let result ← Property.runInContext context property
  let notes ← context.journal.get
  let events ← context.events.get
  let cleanupDiagnostics ← context.cleanupDiagnostics.get
  let labels ← context.labels.get
  let covers ← context.covers.get
  let features ← context.features.get
  let observations ← context.observations.get
  let arguments ← context.arguments.get
  let maxTarget ← context.maxTarget.get
  let annotations := (notes.filter fun note ↦ !note.isFailure).map (·.text)
  let caseResult : CaseResult := match result with
    | .ok () => { status := .passed, annotations, notes, events, labels, covers, features, observations, arguments, maxTarget }
    | .error .discard => { status := .discarded, annotations, notes, events, labels, covers, features, observations, arguments, maxTarget }
    | .error .overrun => { status := .overrun, annotations, notes, events, labels, covers, features, observations, arguments, maxTarget }
    | .error (.failure origin message) =>
      { status := .failed, origin, message, annotations, notes, events, labels, covers, features, observations, arguments, maxTarget }
    | .error (.error message) => { status := .error, message, annotations, notes, events, labels, covers, features, observations, arguments, maxTarget }
    | .error _ => {
        status := .error, message := "Recursive retry escaped its generator"
        annotations, notes, events, labels, covers, features, observations, arguments, maxTarget }
  let nativeStatus := match caseResult.status with
    | .passed => 0
    | .discarded => 1
    | .overrun | .error => 2
    | .failed => 3
  let (summary, detail) := failureText caseResult.origin caseResult.message
  engineIO (Internal.complete session nativeStatus (engineOrigin caseResult.origin) summary detail)
  return { caseResult with cleanupDiagnostics }

/-- Replay a recorded choice sequence once, returning observations from that exact execution. -/
def replay (blob : String) (property : Property Unit) (settings : Settings := {}) :
    IO CaseResult := do
  let session ← Internal.newSession "replay" { settings with database := none }
  try
    engineIO (Internal.replay session blob)
    Internal.execute session property settings
  finally engineIO (Internal.close session)

private def caseStatusOpenPBTStats : CaseStatus → String
  | .passed => "passed"
  | .failed => "failed"
  | .discarded | .overrun | .error => "gave_up"

private def currentUnixSecs : IO Float := do
  let ts ← Std.Time.Timestamp.now
  return Float.ofInt ts.toNanosecondsSinceUnixEpoch.toInt / 1000000000.0

private def buildObservabilityStats (valid : Nat)
    (labelCounts : Std.HashMap String Nat)
    (coverAccum : Std.HashMap String (Nat × Float × Bool))
    (featureAccum : Std.HashMap String (Array Float)) :
    Array LabelStat × Array CoverStat × Array FeatureSummary :=
  let labelStats := (labelCounts.toArray.map fun (k, c) =>
    ({ name := k, count := c, total := valid } : LabelStat)).qsort (·.name < ·.name)
  let coverStats := (coverAccum.toArray.map fun (k, (hits, minPct, req)) =>
    let pct := if valid == 0 then 0.0 else (hits.toFloat * 100.0) / valid.toFloat
    ({ name := k, hits, total := valid, minPercent := minPct, required := req,
       satisfied := valid > 0 && pct >= minPct } : CoverStat)).qsort (·.name < ·.name)
  let featureSummaries := (featureAccum.toArray.map fun (k, vals) =>
    Telemetry.summarizeFeature k vals).qsort (·.name < ·.name)
  (labelStats, coverStats, featureSummaries)

private def finalizeReport (settings : Settings) (sink? : Option ObservationSink)
    (runStartSecs : Float) (obsLines : Array String) (report : Report) : IO Report := do
  let mut report := report
  let pathsValid := settings.validate.isOk
  if pathsValid then
    if let some dir := settings.observationsDir then
      let infoLine := (Telemetry.reportInfoToOpenPBTStatsJson runStartSecs report.name report.render).compress
      let path := dir / Telemetry.safeFileName report.name
      if let .error err ← (Telemetry.appendJsonLines path (obsLines.push infoLine)).toBaseIO then
        report := { report with
          healthWarnings := report.healthWarnings.push { kind := .sinkError, message := toString err } }
    if let some jsonPath := settings.reportJsonPath then
      if let .error err ← (Telemetry.appendJsonLines jsonPath #[report.toJson.compress]).toBaseIO then
        report := { report with
          healthWarnings := report.healthWarnings.push { kind := .sinkError, message := toString err } }
  if let some sink := sink? then
    if let .error err ← (sink.onFinish report).toBaseIO then
      report := { report with
        healthWarnings := report.healthWarnings.push { kind := .sinkError, message := toString err } }
  return report

/-- Run and shrink a property, optionally streaming per-case observations to a sink.
Engine errors, unmet required coverage, and failed health checks never count as passes. -/
def checkWithSink (name : String) (property : Property Unit)
    (sink? : Option ObservationSink := none) (settings : Settings := {}) : IO Report := do
  let traceObservations := settings.observationsDir.isSome || sink?.isSome
  let runStartSecs ← if traceObservations then currentUnixSecs else pure 0.0
  try
    let session ← Internal.newSession name settings
    try
      let baseHowGenerated :=
        if settings.phases == #[.reuse] then "reuse"
        else if settings.phases == #[.explicit] then "explicit"
        else "generate"
      let hasShrink := settings.phases.contains .shrink
      let mut evaluations := 0
      let mut stats : Stats := {}
      let mut genValid := 0
      let mut observations : Array CaseResult := #[]
      let mut sawFailure := false
      let mut inShrink := false
      let mut labelCounts : Std.HashMap String Nat := {}
      let mut coverAccum : Std.HashMap String (Nat × Float × Bool) := {}
      let mut featureAccum : Std.HashMap String (Array Float) := {}
      let mut obsLines : Array String := #[]
      let mut sinkWarnings : Array HealthWarning := #[]
      while ← engineIO (Internal.next session) do
        let enginePhase ← engineIO (Internal.phase session)
        let isReplay := enginePhase == 6
        let caseInShrink := if enginePhase != 0 then enginePhase == 5 else inShrink
        let caseHowGenerated := match enginePhase with
          | 1 => "explicit"
          | 2 => "reuse"
          | 3 => "generate"
          | 4 => "target"
          | 5 => "shrink"
          | 6 => "replay"
          | _ => if inShrink then "shrink" else baseHowGenerated
        let startedNanos ← if traceObservations then IO.monoNanosNow else pure 0
        let result ← Internal.execute session property settings traceObservations
        let elapsedNanos ← if traceObservations then pure ((← IO.monoNanosNow) - startedNanos) else pure 0
        evaluations := evaluations + 1
        if isReplay then stats := { stats with confirmations := stats.confirmations + 1 }
        match result.status, isReplay with
        | .passed, false =>
          stats := { stats with valid := stats.valid + 1 }
          if !caseInShrink then
            genValid := genValid + 1
            -- Deduplicate labels per passing generation-phase case so label shares remain in [0%, 100%].
            let mut seenLabels : Array String := #[]
            for lbl in result.labels do
              if !seenLabels.contains lbl then seenLabels := seenLabels.push lbl
            for (featName, featVal) in result.features do
              match featVal with
              | .number x =>
                if !x.isNaN && !x.isInf then
                  let arr := featureAccum.getD featName #[]
                  featureAccum := featureAccum.insert featName (arr.push x)
              | .text s =>
                let tag := s!"{featName}={s}"
                if !seenLabels.contains tag then seenLabels := seenLabels.push tag
            for lbl in seenLabels do
              labelCounts := labelCounts.insert lbl (labelCounts.getD lbl 0 + 1)
            -- Deduplicate cover declarations per passing generation-phase case.
            let mut caseCovers : Array CoverEntry := #[]
            for entry in result.covers do
              match caseCovers.findIdx? (·.name == entry.name) with
              | some idx =>
                let prev := caseCovers[idx]!
                caseCovers := caseCovers.set! idx {
                  prev with
                  met := prev.met || entry.met
                  minPercent := max prev.minPercent entry.minPercent
                  required := prev.required || entry.required }
              | none => caseCovers := caseCovers.push entry
            for entry in caseCovers do
              let (hits, minPct, req) := coverAccum.getD entry.name (0, entry.minPercent, entry.required)
              coverAccum := coverAccum.insert entry.name
                (hits + (if entry.met then 1 else 0), max minPct entry.minPercent, req || entry.required)
        | .discarded, false => stats := { stats with invalid := stats.invalid + 1 }
        | .overrun, false => stats := { stats with overruns := stats.overruns + 1 }
        | .failed, _ =>
          sawFailure := true
          observations := observations.filter (·.origin != result.origin) |>.push result
        | _, _ => pure ()
        if hasShrink && sawFailure &&
            (!settings.reportMultipleFailures || genValid >= settings.maxExamples.toNat) then
          inShrink := true
        if traceObservations then
          let obsCase : ObservationCase := {
            property := name
            status := caseStatusOpenPBTStats result.status
            statusReason := if result.status == .failed || result.status == .error then result.message else ""
            representation := String.intercalate ", " result.annotations.toList
            arguments := if result.arguments.isEmpty then Telemetry.extractArguments result.notes
              else Telemetry.finalizeArguments result.arguments
            howGenerated := caseHowGenerated
            labels := result.labels
            covers := result.covers
            features := result.features
            observations := result.observations
            score := result.maxTarget
            elapsedNanos
            evaluationIndex := evaluations
            seed := settings.seed }
          if settings.observationsDir.isSome then
            obsLines := obsLines.push (Telemetry.observationCaseToOpenPBTStatsJson runStartSecs obsCase).compress
          if let some sink := sink? then
            if let .error err ← (sink.onCase obsCase).toBaseIO then
              sinkWarnings := sinkWarnings.push { kind := .sinkError, message := toString err }
        if !result.cleanupDiagnostics.isEmpty then
          let failures := if result.status == .failed then #[{
            origin := result.origin, blob := "", message := result.message
            annotations := result.annotations, notes := result.notes
            trace := Trace.build result.notes result.events
            cleanupDiagnostics := result.cleanupDiagnostics
            evidence := .skipped .afterCleanupFailure : Failure }] else #[]
          let (labelStats, coverStats, featureSummaries) :=
            buildObservabilityStats genValid labelCounts coverAccum featureAccum
          return ← finalizeReport settings sink? runStartSecs obsLines {
            name, outcome := .error, evaluations, stats, failures
            cleanupDiagnostics := result.cleanupDiagnostics
            labels := labelStats, covers := coverStats, features := featureSummaries
            healthWarnings := sinkWarnings
            message := "Resource cleanup failed; campaign stopped before further execution" }
        if result.status == .error then
          let (labelStats, coverStats, featureSummaries) :=
            buildObservabilityStats genValid labelCounts coverAccum featureAccum
          return ← finalizeReport settings sink? runStartSecs obsLines {
            name, outcome := .error, evaluations, stats
            labels := labelStats, covers := coverStats, features := featureSummaries
            healthWarnings := sinkWarnings, message := result.message }
      let result ← engineIO (Internal.result session)
      let mut outcome := match result.status with
        | 0 => Outcome.passed
        | 1 => .failed
        | _ => .error
      let mut failures := #[]
      let mut message := result.message
      let mut cleanupDiagnostics := #[]
      let mut skip : Option SkipReason := none
      if outcome == .passed && stats.valid == 0 then
        outcome := .error
        message := "No valid examples completed; the campaign cannot establish a passing result"
      for { origin, blob, caveat } in result.failures do
        let origin := leanOrigin origin
        -- The engine saw this failure not reproduce, so replaying it once proves nothing. Its last
        -- failing execution is the evidence, and no blob is offered as a deterministic replay.
        if !caveat.isEmpty then
          let observed := observations.find? (·.origin == origin)
          outcome := if outcome == .failed then .nondeterministic else outcome
          message := if message.isEmpty then caveat else message ++ "; " ++ caveat
          failures := failures.push {
            origin, blob := "", message := observed.map (·.message) |>.getD caveat
            annotations := observed.map (·.annotations) |>.getD #[]
            notes := observed.map (·.notes) |>.getD #[]
            trace := observed.map (fun case => Trace.build case.notes case.events) |>.getD {}
            evidence := match observed with
              | some case => .observed case.toEvidence
              | none => .diverged .missingReplayData }
          continue
        if let some reason := skip then
          failures := failures.push {
            origin, blob, message := "Reconstruction was not attempted", annotations := #[]
            evidence := .skipped reason }
        else if blob.isEmpty then
          let observed := observations.find? (·.origin == origin)
          let evidence := observed.map (·.toEvidence) |>.getD { message := "No replay blob" }
          outcome := .error
          message := "A deterministic engine failure had no replay data"
          failures := failures.push {
            origin, blob, message := evidence.message
            annotations := observed.map (·.annotations) |>.getD #[]
            notes := evidence.notes, trace := Trace.build evidence.notes evidence.events
            evidence := .diverged .missingReplayData }
        else
          let initialized ← (Internal.replay session blob).toBaseIO
          match initialized with
          | .error error =>
            outcome := .error
            message := "The engine rejected a recorded replay blob"
            failures := failures.push {
              origin, blob, message := toString error, annotations := #[]
              evidence := .diverged (.invalidReplayBlob (toString error)) }
          | .ok () =>
            let replayed ← (Internal.execute session property settings).toBaseIO
            match replayed with
            | .error error =>
              outcome := .error
              message := "Reconstruction aborted before producing a test result"
              skip := some .afterReconstructionAbort
              failures := failures.push {
                origin, blob, message := toString error, annotations := #[]
                evidence := .diverged (.reconstructionAborted (toString error)) }
            | .ok rerun =>
              let reason := rerun.replayReason origin
              if let some reason := reason then
                outcome := .error
                message := reason.render
                if rerun.status == .error then skip := some .afterReconstructionAbort
              if !rerun.cleanupDiagnostics.isEmpty then
                cleanupDiagnostics := cleanupDiagnostics ++ rerun.cleanupDiagnostics
                outcome := .error
                message := "Reconstruction cleanup failed; remaining failures were not replayed"
                skip := some .afterCleanupFailure
              failures := failures.push {
                origin, blob, message := rerun.message, annotations := rerun.annotations
                notes := rerun.notes, trace := Trace.build rerun.notes rerun.events
                cleanupDiagnostics := rerun.cleanupDiagnostics
                evidence := match reason with
                  | some reason => .diverged reason
                  | none => .reconstructed rerun.toEvidence }
      let engineOutput ← engineIO (Internal.output session)
      let reproduction := if result.failures.any (!·.caveat.isEmpty) then Reproduction.unreproducible
        else if result.status == 1 &&
            !(settings.database.map toString |>.getD "").isEmpty then
          .stored (settings.databaseKey.getD name) else .unstored
      let (labelStats, coverStats, featureSummaries) :=
        buildObservabilityStats genValid labelCounts coverAccum featureAccum
      let mut healthWarnings := sinkWarnings
      let mut unmetRequired : Array String := #[]
      if outcome == .passed then
        for cov in coverStats do
          if !cov.satisfied then
            let msg := s!"cover {cov.name.quote} met {Telemetry.formatPercent cov.hits cov.total} ({cov.hits}/{cov.total}), below required {Telemetry.formatFloat1 cov.minPercent}%"
            healthWarnings := healthWarnings.push { kind := .uncovered, message := msg }
            if cov.required || settings.failOnUncovered then
              unmetRequired := unmetRequired.push msg
      if outcome == .passed && !unmetRequired.isEmpty then
        outcome := .error
        message := "Coverage requirement not met: " ++ String.intercalate "; " unmetRequired.toList
      if outcome == .passed && stats.invalid >= 10 && stats.invalid > stats.valid then
        healthWarnings := healthWarnings.push {
          kind := .highDiscardRate
          message := s!"{stats.invalid} discarded vs {stats.valid} valid cases; consider constructing valid inputs directly" }
      let report : Report := {
        name, outcome, evaluations, failures, message, stats, engineOutput
        cleanupDiagnostics, reproduction
        labels := labelStats, covers := coverStats, features := featureSummaries
        healthWarnings }
      return ← finalizeReport settings sink? runStartSecs obsLines report
    finally engineIO (Internal.close session)
  catch e =>
    finalizeReport settings sink? runStartSecs #[] { name, outcome := .error, message := toString e }

/-- Run and shrink a property. Engine errors and failed health checks never count as passes. -/
def check (name : String) (property : Property Unit) (settings : Settings := {}) : IO Report :=
  checkWithSink name property none settings

/-- Print a report and raise an IO error unless the property passed. -/
def check! (name : String) (property : Property Unit) (settings : Settings := {}) : IO Unit := do
  let report ← check name property settings
  IO.println report.render
  report.throwOnFailure

structure Test where
  name : String
  property : Property Unit
  settings : Settings := {}

/-- Run all named properties and return an exit code suitable for `main` or `lake test`. -/
def runTests (tests : Array Test) : IO UInt32 := do
  let mut passed := true
  for test in tests do
    let report ← check test.name test.property test.settings
    IO.println report.render
    passed := passed && report.isSuccess
  return if passed then 0 else 1

/-- Parse a comma-separated `HEGEL_FILTER` string into non-empty trimmed substring patterns. -/
def parseFilterPatterns (raw : String) : List String :=
  (raw.splitOn ",").map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty)

/-- Return true when `name` matches a `HEGEL_FILTER` string (or when the filter has no patterns). -/
def matchesFilter (filter : String) (name : String) : Bool :=
  let patterns := parseFilterPatterns filter
  if patterns.isEmpty then true
  else patterns.any fun pat => name.contains pat

/-- Filter `tests` by an optional `HEGEL_FILTER` string. -/
def filterTests (filter? : Option String) (tests : Array Test) : Array Test :=
  match filter? with
  | none => tests
  | some raw => tests.filter fun t => matchesFilter raw t.name

/-- Run named properties matching an optional `HEGEL_FILTER` string, applying `HEGEL_*`
environment overrides. Fails with exit code 1 if a non-empty filter matches zero tests. -/
def runTestsWithFilter (filter? : Option String) (tests : Array Test) : IO UInt32 := do
  let hasActiveFilter := match filter? with
    | some raw => !(parseFilterPatterns raw).isEmpty
    | none => false
  let selected := filterTests filter? tests
  if hasActiveFilter && selected.isEmpty then
    IO.eprintln s!"HEGEL_FILTER={(filter?.getD "").quote} matched 0 of {tests.size} tests"
    return 1
  let mut passed := true
  for test in selected do
    let effective ← test.settings.applyEnv
    let report ← check test.name test.property effective
    IO.println report.render
    passed := passed && report.isSuccess
  return if passed then 0 else 1

/-- Run all named properties, applying `HEGEL_FILTER` and `HEGEL_*` environment overrides. -/
def runTestsWithEnv (tests : Array Test) : IO UInt32 := do
  runTestsWithFilter (← IO.getEnv "HEGEL_FILTER") tests

/-- Collected samples along with exact discard and overrun counts from a generation campaign. -/
structure SampleResult (α : Type) where
  values : Array α := #[]
  discarded : Nat := 0
  overruns : Nat := 0
  deriving Repr, Inhabited

/-- Draw from one generation-only campaign, retaining exact discard and overrun counts. -/
def samplesWithStats (count : Nat) (gen : Gen α) (settings : Settings := {}) :
    IO (SampleResult α) := do
  IO.ofExcept (settings.validate.mapError toString)
  if count >= 2 ^ 64 then throw (IO.userError "Sample count exceeds UInt64")
  if count == 0 then return {}
  let config := { settings with
    maxExamples := count.toUInt64, database := none, databaseKey := none
    phases := #[.generate] }
  let session ← Internal.newSession "samples" config
  try
    let mut values := #[]
    let mut discarded := 0
    let mut overruns := 0
    while ← engineIO (Internal.next session) do
      let observed ← IO.mkRef (none : Option α)
      let result ← Internal.execute session (do observed.set (some (← Property.draw gen))) config
      match result.status with
      | .passed =>
        let some value ← observed.get | throw (IO.userError "Sampling produced no value")
        values := values.push value
      | .discarded => discarded := discarded + 1
      | .overrun => overruns := overruns + 1
      | .failed | .error => throw (IO.userError result.message)
    let result ← engineIO (Internal.result session)
    if result.status != 0 then throw (IO.userError result.message)
    return { values, discarded, overruns }
  finally engineIO (Internal.close session)

/-- Draw from one generation-only campaign. Exhausted finite spaces can yield fewer values. -/
def samples (count : Nat) (gen : Gen α) (settings : Settings := {}) : IO (Array α) :=
  (·.values) <$> samplesWithStats count gen settings

/-- Draw exactly one case. A discard or exhausted choice budget raises an IO error. -/
def sample (gen : Gen α) (settings : Settings := {}) : IO α := do
  let config := { settings with
    maxExamples := 1, database := none, databaseKey := none, phases := #[.generate] }
  let session ← Internal.newSession "sample" config
  try
    unless ← engineIO (Internal.next session) do
      throw (IO.userError "sample: engine produced no test case")
    let observed ← IO.mkRef (none : Option α)
    let result ← Internal.execute session (do observed.set (some (← Property.draw gen))) config
    match result.status with
    | .passed =>
      let some value ← observed.get | throw (IO.userError "Sampling produced no value")
      return value
    | .discarded => throw (IO.userError "sample: generator discarded its only case")
    | .overrun => throw (IO.userError "sample: choice budget exhausted")
    | .failed | .error => throw (IO.userError result.message)
  finally engineIO (Internal.close session)

def prop [Repr α] (gen : Gen α) (body : α → IO Unit) (name : String := "property") : IO Unit :=
  check! name (Property.forEach gen body)

def engineVersion : IO String := engineIO Internal.version

end Hegel
