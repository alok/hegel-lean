import Hegel.Property
import Std.Sync.Channel

namespace Hegel.Property.Worker

structure Result (α : Type) where
  outcome : Except Abort α
  notes : Array Note := #[]
  events : Array PoolEvent := #[]
  cleanupDiagnostics : Array CleanupDiagnostic := #[]
  labels : Array String := #[]
  covers : Array CoverEntry := #[]
  features : Array (String × FeatureValue) := #[]
  observations : Array (String × FeatureValue) := #[]
  arguments : Array (Option String × String) := #[]
  maxTarget : Option Float := none

def native (action : EIO Internal.EngineError α) : EIO Abort α :=
  action.adapt fun error ↦
    if error.code == -1 then .overrun
    else if error.code == -2 then .discard
    else .error (toString error)

/-- Pause between polls of a child. Most children finish within microseconds, and `IO.sleep` has a
1 ms floor, so a poll loop spins for the first 200 µs (measured from `start`) before sleeping. -/
def pollPause (start : Nat) : BaseIO Unit := do
  if (← IO.monoNanosNow) - start >= 200000 then IO.sleep 1

/-- Waiting on a child remains a cancellation boundary, so nested forks settle transitively. -/
private partial def waitReady (task : Task α) (start : Nat) : BaseIO Unit := do
  unless ← IO.hasFinished task do
    if ← IO.checkCanceled then IO.cancel task
    pollPause start
    waitReady task start

def waitTask (task : Task α) : BaseIO α := do
  waitReady task (← IO.monoNanosNow)
  IO.wait task

def checkDepth (context : Context) : EIO Abort Unit := do
  if context.cloneDepth >= context.settings.maxCloneDepth then
    throw (.error "Maximum property clone depth exceeded")

def childContext (parent : Context) (session : Internal.Session.type) : BaseIO Context := do
  let child ← Context.new session parent.settings parent.traceObservations parent.forwardNativeEvents
  child.signature.set (← parent.signature.get)
  return { child with
    cloneDepth := parent.cloneDepth + 1
    scope := parent.scope
    poolLabels := parent.poolLabels }

def run (context : Context) (action : Property α) : BaseIO (Result α) := do
  context.journal.set #[]
  context.events.set #[]
  context.clock.set 0
  context.cleanupDiagnostics.set #[]
  context.labels.set #[]
  context.covers.set #[]
  context.features.set #[]
  context.observations.set #[]
  context.arguments.set #[]
  context.maxTarget.set none
  let outcome ← runInContext context action
  return {
    outcome, notes := ← context.journal.get, events := ← context.events.get
    cleanupDiagnostics := ← context.cleanupDiagnostics.get
    labels := ← context.labels.get, covers := ← context.covers.get
    features := ← context.features.get, observations := ← context.observations.get
    arguments := ← context.arguments.get
    maxTarget := ← context.maxTarget.get }

/-- Merge a completed worker at the join point, retaining its local event ordering. -/
def fold (index : Nat) (result : Result α) (label : String := "Branch") : Property Unit := do
  note (.branchHeader index) s!"{label} {index}"
  let parent ← getContext
  parent.cleanupDiagnostics.modify (· ++ result.cleanupDiagnostics)
  parent.labels.modify (· ++ result.labels)
  parent.covers.modify (· ++ result.covers)
  parent.features.modify (· ++ result.features)
  parent.observations.modify (· ++ result.observations)
  parent.arguments.modify (· ++ result.arguments)
  if let some s := result.maxTarget then
    parent.maxTarget.modify fun prev => some (match prev with | some b => max b s | none => s)
  let offset ← parent.clock.get
  let maxClock := result.notes.foldl (fun n note ↦ max n (note.clock + 1)) 0
  let maxClock := result.events.foldl (fun n event ↦ max n (event.clock + 1)) maxClock
  parent.clock.set (offset + maxClock)
  parent.journal.modify (· ++ result.notes.map fun item ↦ {
    item with
    clock := offset + item.clock
    depth := parent.depth + item.depth + 1
    kind := match item.kind with | .failure diff => .branchFailure diff | kind => kind })
  parent.events.modify (· ++ result.events.map fun event ↦ {
    event with clock := offset + event.clock })

/-- Engine errors take precedence; ordinary branch failures use input order. -/
def chooseError (results : Array (Result α)) : Option Abort :=
  let errors := results.filterMap fun result ↦ match result.outcome with
    | .ok _ => none
    | .error error => some error
  errors.find? (fun error ↦ match error with | .error _ => true | _ => false)
    |>.orElse (fun _ ↦ errors.find? (fun error ↦ match error with | .overrun => true | _ => false))
    |>.orElse (fun _ ↦ errors.find? (fun error ↦ match error with | .discard => true | _ => false))
    |>.orElse (fun _ ↦ errors[0]?)

end Hegel.Property.Worker
