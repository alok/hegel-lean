import Hegel.Property

/-!
# Property Observability and Dynamic Failure Signatures

First-class observability primitives inspired by Ephyra and OpenPBTStats:
* `Property.label` / `Property.classify` tag passing test cases and aggregate label shares;
* `Property.cover` / `Property.cover!` require a minimum share of passing cases to satisfy a
  condition (emitting health warnings or failing under-covered campaigns);
* `Property.feature*` records numeric quantiles (`min`, `p50`, `p90`, `max`, `mean`) and
  categorical feature distributions;
* `Property.observe*` and `Property.measure` lazily record trace-only values and microsecond
  timings with zero overhead when no observation sink is enabled;
* `Property.signature` / `Property.withSignature` dynamically categorize failure origins so
  `reportMultipleFailures` discovers, separates, shrinks, and replays distinct bug classes.
-/

namespace Hegel.Property

/-- Injectively escape embedded NULs for `libhegel`'s NUL-terminated C-string API while
leaving ordinary labels (without `\` or `\x00`) untouched. -/
private def sanitizeNativeLabel (name : String) : String :=
  if name.contains '\x00' || name.contains '\\' then
    (name.replace "\\" "\\\\").replace "\x00" "\\0"
  else name

/-- Tag the current test case with `name`. Passing-case shares appear in `Report.labels`,
and are forwarded to `libhegel`'s native `hegel_event` statistics when enabled. -/
def label (name : String) : Property Unit := do
  let context ← getContext
  context.labels.modify (·.push name)
  if context.forwardNativeEvents then
    draw (Gen.native (Internal.event · (sanitizeNativeLabel name)))

/-- Tag the current test case with `name` when `condition` holds. -/
def classify (condition : Bool) (name : String) : Property Unit :=
  if condition then label name else pure ()

/-- Declare a case that at least `minPercent`% of passing inputs should exercise.
Unmet thresholds emit a `HealthWarning` (or fail the campaign when `Settings.failOnUncovered`). -/
def cover (condition : Bool) (name : String) (minPercent : Float := 5.0) : Property Unit := do
  let pct := if minPercent.isNaN || minPercent < 0.0 then 0.0
    else if minPercent > 100.0 then 100.0 else minPercent
  (← getContext).covers.modify (·.push { name, met := condition, minPercent := pct, required := false })

/-- Required coverage check: if the campaign otherwise passes with fewer than `minPercent`% of
passing cases satisfying `condition`, the campaign ends with an error instead of passing. -/
def cover! (condition : Bool) (name : String) (minPercent : Float := 5.0) : Property Unit := do
  let pct := if minPercent.isNaN || minPercent < 0.0 then 0.0
    else if minPercent > 100.0 then 100.0 else minPercent
  (← getContext).covers.modify (·.push { name, met := condition, minPercent := pct, required := true })

/-- Record a finite numeric feature of the current input (non-finite values are ignored).
Forwarded to `libhegel`'s native `hegel_event_value` statistics when enabled. -/
def feature (name : String) (value : Float) : Property Unit := do
  if !value.isNaN && !value.isInf then
    let context ← getContext
    context.features.modify (·.push (name, .number value))
    if context.forwardNativeEvents then
      draw (Gen.native (Internal.eventValue · value (sanitizeNativeLabel name)))

/-- Record a natural-number feature of the current input. -/
def featureNat (name : String) (value : Nat) : Property Unit :=
  feature name value.toFloat

/-- Record an integer feature of the current input. -/
def featureInt (name : String) (value : Int) : Property Unit :=
  feature name (Float.ofInt value)

/-- Record a categorical feature of the current input; also counted as label `name=value`
and forwarded to `libhegel`'s native `hegel_event`. -/
def featureText (name : String) (value : String) : Property Unit := do
  let context ← getContext
  context.features.modify (·.push (name, .text value))
  if context.forwardNativeEvents then
    draw (Gen.native (Internal.event · (sanitizeNativeLabel s!"{name}={value}")))

/-- Lazily record a trace-only observation. `value` is evaluated only when an observation sink
or `Settings.observationsDir` is active, adding no cost to ordinary runs. -/
def observe (name : String) (value : Unit → FeatureValue) : Property Unit := do
  let context ← getContext
  if context.traceObservations then
    match value () with
    | .number x =>
      if !x.isNaN && !x.isInf then
        context.observations.modify (·.push (name, .number x))
    | .text s =>
      context.observations.modify (·.push (name, .text s))

/-- Lazily record a natural-number trace-only observation. -/
def observeNat (name : String) (value : Unit → Nat) : Property Unit :=
  observe name (fun _ => .number (value ()).toFloat)

/-- Lazily record a floating-point trace-only observation (non-finite values ignored). -/
def observeFloat (name : String) (value : Unit → Float) : Property Unit :=
  observe name (fun _ => .number (value ()))

/-- Lazily record a text trace-only observation. -/
def observeText (name : String) (value : Unit → String) : Property Unit :=
  observe name (fun _ => .text (value ()))

/-- Run `action`, recording its elapsed duration in microseconds (`name (µs)`) when an
observation sink is active, even if `action` aborts. Zero timing overhead when tracing is off. -/
def measure (name : String) (action : Property α) : Property α := fun context => do
  if !context.traceObservations then
    return ← action context
  let started ← IO.monoNanosNow
  let result ← (action context).toBaseIO
  let elapsed := (← IO.monoNanosNow) - started
  let micros := elapsed.toFloat / 1000.0
  if !micros.isNaN && !micros.isInf then
    context.observations.modify (·.push (s!"{name} (µs)", .number micros))
  match result with
  | .ok value => return value
  | .error e => throw e

/-- Override the failure origin for subsequent assertions in this test case.
Distinct signatures allow `reportMultipleFailures` to separate, shrink, and replay
multiple bug classes discovered through a single assertion. -/
def signature (name : String) : Property Unit := do
  (← getContext).signature.set (some name)

/-- Restore default call-site failure origins for subsequent assertions in this test case. -/
def clearSignature : Property Unit := do
  (← getContext).signature.set none

/-- Run `action` under failure signature `name`, restoring the previous signature on exit or abort. -/
def withSignature (name : String) (action : Property α) : Property α := fun context => do
  let previous ← context.signature.get
  context.signature.set (some name)
  let result ← (action context).toBaseIO
  context.signature.set previous
  match result with
  | .ok value => return value
  | .error e => throw e

end Hegel.Property
