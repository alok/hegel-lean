import Hegel.Report.Types
import Lean.Data.Json

/-!
# Telemetry, Aggregation, and OpenPBTStats Export

Pure aggregation for passing-case labels, coverage checks, numeric feature summaries, and
machine-readable JSON serialization compatible with Tyche / OpenPBTStats.
-/

namespace Hegel.Telemetry
open Lean

/-- Encode a finite `Float` as a JSON number; non-finite values become JSON `null`. -/
def floatToJson (x : Float) : Json :=
  if x.isNaN || x.isInf then Json.null
  else match JsonNumber.fromFloat? x with
    | .inr n => Json.num n
    | .inl _ => Json.null

def featureValueToJson : FeatureValue → Json
  | .number x => floatToJson x
  | .text s => Json.str s

/-- Format `k / n` as a percentage with one decimal place using deterministic `Nat` arithmetic. -/
def formatPercent (k n : Nat) : String :=
  if n == 0 then "0.0%"
  else
    let tenths := (k * 1000 + n / 2) / n
    s!"{tenths / 10}.{tenths % 10}%"

/-- Format a finite `Float` rounded to one decimal place for compact human-readable reports. -/
def formatFloat1 (x : Float) : String :=
  if x.isNaN then "NaN"
  else if x.isInf then if x < 0.0 then "-Inf" else "Inf"
  else
    let neg := x < 0.0
    let ax := if neg then -x else x
    if ax >= 1.0e15 then toString x
    else
      let scaled := (ax * 10.0 + 0.5).toUInt64.toNat
      let sign := if neg && scaled != 0 then "-" else ""
      s!"{sign}{scaled / 10}.{scaled % 10}"

/-- Nearest-rank quantile on a non-empty sorted array of finite floats. -/
def quantile (sorted : Array Float) (pct : Nat) : Float :=
  if sorted.isEmpty then 0.0
  else
    let n := sorted.size
    let rank := (pct * n + 99) / 100
    let idx := if rank == 0 then 0 else min (n - 1) (rank - 1)
    sorted[idx]!

/-- Summarize a non-empty array of finite numeric observations. -/
def summarizeFeature (name : String) (values : Array Float) : FeatureSummary :=
  let sorted := values.qsort (· < ·)
  let sum := sorted.foldl (· + ·) 0.0
  let count := sorted.size
  { name
    count
    min := sorted[0]?.getD 0.0
    p50 := quantile sorted 50
    p90 := quantile sorted 90
    max := sorted[count - 1]?.getD 0.0
    mean := if count == 0 then 0.0 else sum / count.toFloat }

private def fnv1a64 (bytes : ByteArray) : UInt64 :=
  bytes.data.foldl (init := 14695981039346656037) fun h b =>
    (h ^^^ b.toUInt64) * 1099511628211

private def hex64 (v : UInt64) : String := Id.run do
  let digits : Array Char := #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']
  let mut chars : List Char := []
  let mut x := v
  for _ in [:16] do
    chars := digits[(x &&& 0xf).toNat]! :: chars
    x := x >>> 4
  return String.ofList chars

/-- Sanitize a property name into a deterministic, collision-resistant single filename component
(`<prefix>-<fnv1a64>.jsonl`). The 64-bit FNV-1a hash over the exact UTF-8 bytes prevents silent
collisions from punctuation normalization, Unicode mapping, or prefix truncation. -/
def safeFileName (property : String) : String :=
  let chars := property.toList.map fun c =>
    if c.isAlphanum || c == '-' || c == '_' then c else '_'
  let cleaned := String.ofList (chars.take 100)
  let stem := if cleaned.isEmpty || cleaned == "." || cleaned == ".." then "property" else cleaned
  s!"{stem}-{hex64 (fnv1a64 property.toUTF8)}.jsonl"

/-- Assign positional fallback keys (`arg1`, `arg2`, ...) to unlabeled draws and deterministically
disambiguate duplicate keys (`key`, `key_2`, ...), preserving labels containing `" = "` verbatim. -/
def finalizeArguments (raw : Array (Option String × String)) : Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  let mut usedKeys : Array String := #[]
  let mut drawIdx : Nat := 0
  for (label?, value) in raw do
    drawIdx := drawIdx + 1
    let baseKey := match label? with
      | some lbl => if lbl.isEmpty then s!"arg{drawIdx}" else lbl
      | none => s!"arg{drawIdx}"
    let mut key := baseKey
    let mut suffix := 2
    while usedKeys.contains key do
      key := s!"{baseKey}_{suffix}"
      suffix := suffix + 1
    usedKeys := usedKeys.push key
    out := out.push (key, value)
  return out

private def splitFirstEq (s : String) : Option (String × String) :=
  match s.splitOn " = " with
  | head :: tail :: rest =>
    if head.isEmpty then none
    else some (head, String.intercalate " = " (tail :: rest))
  | _ => none

/-- Fallback argument extraction from drawn journal notes when structured argument tracking was not
recorded (e.g., manually constructed `Note` arrays). -/
def extractArguments (notes : Array Note) : Array (String × String) := Id.run do
  let mut raw : Array (Option String × String) := #[]
  for note in notes do
    if note.isDrawn then
      if note.source.isNone then
        match splitFirstEq note.text with
        | some (lbl, val) => raw := raw.push (some lbl, val)
        | none => raw := raw.push (none, note.text)
      else
        raw := raw.push (none, note.text)
  return finalizeArguments raw

def labelStatToJson (s : LabelStat) : Json :=
  Json.mkObj [
    ("name", Json.str s.name),
    ("count", Json.num s.count),
    ("total", Json.num s.total),
    ("percent", floatToJson s.percent)
  ]

def coverStatToJson (s : CoverStat) : Json :=
  Json.mkObj [
    ("name", Json.str s.name),
    ("hits", Json.num s.hits),
    ("total", Json.num s.total),
    ("percent", floatToJson s.percent),
    ("min_percent", floatToJson s.minPercent),
    ("required", Json.bool s.required),
    ("satisfied", Json.bool s.satisfied)
  ]

def featureSummaryToJson (s : FeatureSummary) : Json :=
  Json.mkObj [
    ("name", Json.str s.name),
    ("count", Json.num s.count),
    ("min", floatToJson s.min),
    ("p50", floatToJson s.p50),
    ("p90", floatToJson s.p90),
    ("max", floatToJson s.max),
    ("mean", floatToJson s.mean)
  ]

def healthWarningKindName : HealthWarningKind → String
  | .uncovered => "uncovered"
  | .highDiscardRate => "high_discard_rate"
  | .sinkError => "sink_error"

def healthWarningToJson (w : HealthWarning) : Json :=
  Json.mkObj [
    ("kind", Json.str (healthWarningKindName w.kind)),
    ("message", Json.str w.message)
  ]

/-- Render one evaluated case in the OpenPBTStats JSONL format (compatible with Tyche). -/
def observationCaseToOpenPBTStatsJson (runStartSecs : Float) (c : ObservationCase) : Json := Id.run do
  let mut featureFields : Array (String × Json) := #[]
  for lbl in c.labels do
    featureFields := featureFields.push (lbl, Json.str "")
  for (name, val) in c.features do
    featureFields := featureFields.push (name, featureValueToJson val)
  for cov in c.covers do
    featureFields := featureFields.push (s!"cover:{cov.name}", Json.bool cov.met)
  if let some score := c.score then
    featureFields := featureFields.push ("target", floatToJson score)
  let argFields := c.arguments.toList.map fun (k, v) => (k, Json.str v)
  let obsFields := c.observations.toList.map fun (name, val) => (name, featureValueToJson val)
  let seedJson := match c.seed with
    | some s => Json.num s.toNat
    | none => Json.null
  return Json.mkObj [
    ("type", Json.str "test_case"),
    ("run_start", floatToJson runStartSecs),
    ("property", Json.str c.property),
    ("status", Json.str c.status),
    ("status_reason", Json.str c.statusReason),
    ("representation", Json.str c.representation),
    ("arguments", Json.mkObj argFields),
    ("how_generated", Json.str c.howGenerated),
    ("coverage", Json.null),
    ("features", Json.mkObj featureFields.toList),
    ("observations", Json.mkObj obsFields),
    ("timing", Json.mkObj [("execute:test", floatToJson (c.elapsedNanos.toFloat / 1000000000.0))]),
    ("metadata", Json.mkObj [
      ("seed", seedJson),
      ("evaluation", Json.num c.evaluationIndex)
    ])
  ]

/-- Render the trailing OpenPBTStats `info` summary record for a finished campaign. -/
def reportInfoToOpenPBTStatsJson (runStartSecs : Float) (property renderedReport : String) : Json :=
  Json.mkObj [
    ("type", Json.str "info"),
    ("run_start", floatToJson runStartSecs),
    ("property", Json.str property),
    ("title", Json.str "hegel-lean report"),
    ("content", Json.str s!"```\n{renderedReport}\n```")
  ]

/-- Append JSON lines to `path`, creating parent directories when needed. -/
def appendJsonLines (path : System.FilePath) (lines : Array String) : IO Unit := do
  if let some parent := path.parent then
    if !parent.toString.isEmpty then
      IO.FS.createDirAll parent
  let handle ← IO.FS.Handle.mk path .append
  for line in lines do
    handle.putStrLn line
  handle.flush

end Hegel.Telemetry
