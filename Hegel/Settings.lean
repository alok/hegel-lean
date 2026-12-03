import Hegel.Internal.Settings
import Hegel.Report.Types

namespace Hegel

inductive Phase where
  | explicit | reuse | generate | target | shrink
  deriving Repr, BEq, Inhabited

def Phase.mask : Phase → UInt32
  | .explicit => 1
  | .reuse => 2
  | .generate => 4
  | .target => 8
  | .shrink => 16

inductive Backend where
  | auto | default | urandom
  deriving Repr, BEq, Inhabited

def Backend.code : Backend → UInt32
  | .auto => 0
  | .default => 1
  | .urandom => 2

inductive Verbosity where
  | quiet | normal | verbose | debug
  deriving Repr, BEq, Inhabited

def Verbosity.code : Verbosity → UInt32
  | .normal => 0
  | .quiet => 1
  | .verbose => 2
  | .debug => 3

inductive HealthCheck where
  | filterTooMuch | tooSlow | testCasesTooLarge | largeInitialTestCase
  deriving Repr, BEq, Inhabited

def HealthCheck.mask : HealthCheck → UInt32
  | .filterTooMuch => 1
  | .tooSlow => 2
  | .testCasesTooLarge => 4
  | .largeInitialTestCase => 8

structure Settings where
  maxExamples : UInt64 := 100
  statefulStepCount : Nat := 50
  seed : Option UInt64 := none
  derandomize : Bool := false
  database : Option System.FilePath := some ".hegel/examples"
  databaseKey : Option String := none
  phases : Array Phase := #[.explicit, .reuse, .generate, .target, .shrink]
  backend : Backend := .default
  verbosity : Verbosity := .quiet
  reportMultipleFailures : Bool := true
  /-- Original bitmask API, combined with the typed list below. -/
  suppressHealthChecks : UInt32 := 0
  suppressHealthCheck : Array HealthCheck := #[]
  maxCloneDepth : Nat := 32
  showStatistics : Bool := false
  unboundedChoices : Bool := false
  printBlob : Bool := true
  /-- When true, any unmet `Property.cover` fails an otherwise passing campaign. -/
  failOnUncovered : Bool := false
  /-- Directory for OpenPBTStats JSONL observation traces (compatible with Tyche). -/
  observationsDir : Option System.FilePath := none
  /-- File path where each finished `Report` is appended as a JSON line. -/
  reportJsonPath : Option System.FilePath := none
  deriving Repr, Inhabited

structure SettingsError where
  diagnostic : Diagnostic
  deriving Repr, BEq, Inhabited

instance : ToString SettingsError where
  toString error := error.diagnostic.render

def Settings.withDatabaseKey (settings : Settings) (key : String) : Settings :=
  { settings with databaseKey := some key }

def Settings.phaseMask (settings : Settings) : UInt32 :=
  settings.phases.foldl (fun mask phase => mask ||| phase.mask) 0

def Settings.healthCheckMask (settings : Settings) : UInt32 :=
  settings.suppressHealthCheck.foldl (fun mask check => mask ||| check.mask)
    settings.suppressHealthChecks

def Settings.validate (settings : Settings) : Except SettingsError Unit := do
  if settings.statefulStepCount == 0 then
    throw ⟨{ context := "Settings.statefulStepCount", detail := "must be at least 1" }⟩
  if settings.statefulStepCount > UInt64.size - 1 then
    throw ⟨{ context := "Settings.statefulStepCount", detail := "exceeds UInt64" }⟩
  if settings.healthCheckMask &&& 0xfffffff0 != 0 then
    throw ⟨{ context := "Settings.suppressHealthChecks", detail := "unknown health-check bits" }⟩
  for (name, value) in #[
      ("database", settings.database.map toString |>.getD ""),
      ("databaseKey", settings.databaseKey.getD ""),
      ("observationsDir", settings.observationsDir.map toString |>.getD ""),
      ("reportJsonPath", settings.reportJsonPath.map toString |>.getD "")] do
    if value.contains '\x00' then
      throw ⟨{ context := "Settings." ++ name, detail := "contains an embedded NUL" }⟩

private def parseEnvBool (name value : String) : Except String Bool :=
  match value.toLower with
  | "1" | "true" | "yes" | "on" => .ok true
  | "0" | "false" | "no" | "off" => .ok false
  | _ => .error s!"{name}: expected boolean (0/1/true/false), got {value.quote}"

/-- Pure environment-variable override parser, testable without mutating process state. -/
def Settings.applyEnvLookup (lookup : String → Option String) (settings : Settings := {}) :
    Except String Settings := do
  let mut s := settings
  if let some v := lookup "HEGEL_SEED" then
    if !v.isEmpty then
      match v.toNat? with
      | some n =>
        if n >= UInt64.size then
          throw s!"HEGEL_SEED: value {v} exceeds UInt64"
        s := { s with seed := some n.toUInt64 }
      | none => throw s!"HEGEL_SEED: expected unsigned integer, got {v.quote}"
  if let some v := lookup "HEGEL_EXAMPLES" then
    if !v.isEmpty then
      match v.toNat? with
      | some n =>
        if n >= UInt64.size then
          throw s!"HEGEL_EXAMPLES: value {v} exceeds UInt64"
        s := { s with maxExamples := n.toUInt64 }
      | none => throw s!"HEGEL_EXAMPLES: expected unsigned integer, got {v.quote}"
  if let some v := lookup "HEGEL_DATABASE" then
    if v.isEmpty || v == "none" || v == "0" then
      s := { s with database := none }
    else
      s := { s with database := some v }
  if let some v := lookup "HEGEL_VERBOSITY" then
    if !v.isEmpty then
      let verb ← match v.toLower with
        | "quiet" => pure Verbosity.quiet
        | "normal" => pure .normal
        | "verbose" => pure .verbose
        | "debug" => pure .debug
        | _ => throw s!"HEGEL_VERBOSITY: expected quiet/normal/verbose/debug, got {v.quote}"
      s := { s with verbosity := verb }
  if let some v := lookup "HEGEL_SHOW_STATISTICS" then
    if !v.isEmpty then
      s := { s with showStatistics := ← parseEnvBool "HEGEL_SHOW_STATISTICS" v }
  if let some v := lookup "HEGEL_FAIL_ON_UNCOVERED" then
    if !v.isEmpty then
      s := { s with failOnUncovered := ← parseEnvBool "HEGEL_FAIL_ON_UNCOVERED" v }
  if let some v := lookup "HEGEL_OBSERVATIONS" then
    if !v.isEmpty then
      s := { s with observationsDir := some v }
  if let some v := lookup "HEGEL_REPORT_JSON" then
    if !v.isEmpty then
      s := { s with reportJsonPath := some v }
  return s

/-- Apply explicit `HEGEL_*` environment variable overrides without recompiling.
Malformed values raise an IO error rather than being silently ignored. -/
def Settings.applyEnv (settings : Settings := {}) : IO Settings := do
  let names := #[
    "HEGEL_SEED", "HEGEL_EXAMPLES", "HEGEL_DATABASE", "HEGEL_VERBOSITY",
    "HEGEL_SHOW_STATISTICS", "HEGEL_FAIL_ON_UNCOVERED", "HEGEL_OBSERVATIONS", "HEGEL_REPORT_JSON"]
  let mut entries : Array (String × Option String) := #[]
  for name in names do
    entries := entries.push (name, ← IO.getEnv name)
  let lookup := fun name => (entries.find? (·.1 == name)).bind (·.2)
  IO.ofExcept ((settings.applyEnvLookup lookup).mapError IO.userError)

/-- Configure additional engine options after allocation and before starting the campaign. -/
def Settings.configure (session : Internal.Session.type) (settings : Settings) :
    EIO Internal.EngineError Unit := do
  match settings.validate with
  | .error error => throw { code := -1, message := toString error }
  | .ok () => pure ()
  Internal.configure session settings.backend.code settings.verbosity.code settings.derandomize
    settings.showStatistics settings.unboundedChoices settings.printBlob
    (settings.databaseKey.getD "") settings.databaseKey.isSome

end Hegel
