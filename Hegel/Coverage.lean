import Hegel.Runner
import Lean.Data.Json

/-! Experimental coverage-guided search.

The code under test must be compiled with branch counters. In a lakefile, give its library

  `moreLeancArgs := #["-fsanitize-coverage=inline-8bit-counters,trace-cmp",
      "-include", (__dir__ / ".lake/packages/hegel-lean/c/hegel_instrument.h").toString]`

`checkGuided` then runs the engine's ordinary random search and, interleaved with it, cases mutated
from the ones that reached new branches. Cases are mutated as sequences of typed engine choices, so
every mutant is still a value the generator can produce, and a failure shrinks, replays and reports
exactly as one found by `check`. Counters are global to the process: run one guided search at a
time. In a program with instrumented code the engine also records every case's choices, which makes
plain `check` runs slower there; setting `HEGEL_EXPERIMENTAL_OBSERVABILITY_CHOICES=0` avoids that and
turns guided search off. This module is not imported by `Hegel`, and its interface may change. -/

namespace Hegel
open Internal (engineIO)
open Lean (Json)

namespace Guided

inductive Value where
  | int (value lo hi : Int)
  | bool (value : Bool)
  | float (bits : UInt64)
  | bytes (value : ByteArray)
  | text (value : Array UInt32) (alphabet : Array (UInt32 × UInt32))
  | clone (children : Array Value)
  deriving Inhabited

structure Span where
  label : String
  start : Nat
  stop : Nat
  deriving Inhabited

/-- A case that reached a branch, or a hit count of one, that no earlier case had. -/
structure Entry where
  choices : Array Value
  spans : Array Span := #[]
  /-- What it was the first to reach. -/
  features : Array Nat := #[]
  /-- Operands `(a, b)` of comparisons in the code under test that came out unequal. -/
  comparisons : Array (UInt64 × UInt64) := #[]
  deriving Inhabited

/-! ### Reading the engine's records -/

private def jsonInt (json : Json) : Except String Int :=
  match json with
  | .arr #[.str "integer", .str digits] =>
    match digits.toInt? with
    | some n => .ok n
    | none => .error "not an integer"
  | _ => json.getInt?

private def base64 (text : String) : ByteArray := Id.run do
  let digit (c : Char) : Option UInt32 :=
    if 'A' ≤ c && c ≤ 'Z' then some (c.val - 65)
    else if 'a' ≤ c && c ≤ 'z' then some (c.val - 71)
    else if '0' ≤ c && c ≤ '9' then some (c.val + 4)
    else if c == '+' then some 62 else if c == '/' then some 63 else none
  let mut out := ByteArray.empty
  let mut bits : UInt32 := 0
  let mut count := 0
  for c in text.toList do
    if let some d := digit c then
      bits := (bits <<< 6 ||| d) &&& 0xffff
      count := count + 6
      if count ≥ 8 then
        count := count - 8
        out := out.push (bits >>> count.toUInt32).toUInt8
  return out

private partial def readChoice (json : Json) : Except String Value := do
  let value ← json.getObjVal? "value"
  match ← json.getObjValAs? String "type" with
  | "integer" =>
    let limits ← json.getObjVal? "constraints"
    return .int (← jsonInt value) (← jsonInt (← limits.getObjVal? "min_value"))
      (← jsonInt (← limits.getObjVal? "max_value"))
  | "boolean" => return .bool (← value.getBool?)
  | "float" => match value with
    | .arr #[.str "float", bits] => return .float (← bits.getNat?).toUInt64
    | _ => return .float (← value.getNum?).toFloat.toBits
  | "bytes" => match value with
    | .arr #[_, .str text] => return .bytes (base64 text)
    | _ => throw "malformed bytes"
  | "string" =>
    let points ← match value with
      | .str text => pure (text.toList.toArray.map (·.val))
      | .arr #[_, .arr points] => points.mapM fun p => return (← p.getNat?).toUInt32
      | _ => throw "malformed string"
    let limits ← json.getObjVal? "constraints"
    let alphabet ← (← (← limits.getObjVal? "intervals").getArr?).mapM fun pair => do
      match pair with
      | .arr #[lo, hi] => return ((← lo.getNat?).toUInt32, (← hi.getNat?).toUInt32)
      | _ => throw "malformed interval"
    return .text points alphabet
  | "clone" => return .clone (← (← value.getArr?).mapM readChoice)
  | other => throw s!"unknown choice type {other}"

def readEntry (record : String) : Except String Entry := do
  -- Lean's JSON numbers have no negative zero, so spell it as the engine spells infinities and NaNs.
  -- Inside a JSON string the quotes would be escaped, so this only matches a drawn float.
  let record := record.replace "\"value\":-0.0," "\"value\":[\"float\",9223372036854775808],"
  let metadata ← (← Json.parse record).getObjVal? "metadata"
  let nodes ← metadata.getObjVal? "choice_nodes"
  if nodes.isNull then throw "it does not list the case's choices, which the engine does only when \
    HEGEL_EXPERIMENTAL_OBSERVABILITY_CHOICES is 1 before its first run in the process"
  let choices ← (← nodes.getArr?).mapM readChoice
  let spans ← (← (← metadata.getObjVal? "choice_spans").getArr?).filterMapM fun span => do
    match span with
    | .arr #[.str label, start, stop, _] =>
      let start ← start.getNat?
      let stop ← stop.getNat?
      return if start < stop && stop ≤ choices.size then some { label, start, stop } else none
    | _ => throw "malformed span"
  return { choices, spans }

/-! ### Writing the engine's example database

The engine replays every stored sequence in its reuse phase, and draws at random past the end of a
short one. That is what runs mutants, so this repeats the engine's storage format; the round-trip
test in `Tests/Coverage.lean` fails if a new engine changes it. -/

private def u32 (n : Nat) : ByteArray :=
  ⟨#[n.toUInt8, (n >>> 8).toUInt8, (n >>> 16).toUInt8, (n >>> 24).toUInt8]⟩

private partial def signedBytes (n : Int) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut n := n
  repeat
    let byte := (n % 256).toNat
    out := out.push byte.toUInt8
    n := n / 256
    if (n == 0 && byte < 128) || (n == -1 && byte ≥ 128) then break
  return out

private partial def writeChoices (out : ByteArray) (choices : Array Value) : ByteArray :=
  choices.foldl (init := out ++ u32 choices.size) fun out choice => match choice with
    | .int n _ _ => let bytes := signedBytes n; (out.push 0).push 10 ++ u32 bytes.size ++ bytes
    | .bool b => (out.push 1).push (if b then 1 else 0)
    | .float bits => (Array.range 8).foldl (init := out.push 2) fun out i =>
        out.push (bits >>> (8 * i).toUInt64).toUInt8
    | .bytes bytes => out.push 3 ++ u32 bytes.size ++ bytes
    | .text points _ => points.foldl (init := out.push 4 ++ u32 points.size) fun out p =>
        out ++ u32 p.toNat
    | .clone children => writeChoices (out.push 5) children

private def fnv (bytes : ByteArray) : UInt64 := Id.run do
  let mut hash : UInt64 := 0xcbf29ce484222325
  for byte in bytes do hash := (hash ^^^ byte.toUInt64) * 0x100000001b3
  return hash

private def fileName (bytes : ByteArray) : String :=
  let digits := String.ofList (Nat.toDigits 16 (fnv bytes).toNat)
  String.ofList (List.replicate (16 - digits.length) '0') ++ digits

def keyDirectory (database : System.FilePath) (key : String) : System.FilePath :=
  database / fileName ("native:" ++ key).toUTF8

/-- Store a choice sequence where `check` looks for past failures of `key`. -/
def store (database : System.FilePath) (key : String) (choices : Array Value) : IO Unit := do
  let bytes := writeChoices .empty choices
  let directory := keyDirectory database key
  IO.FS.createDirAll directory
  IO.FS.writeBinFile (directory / fileName bytes) bytes

/-! ### Mutation -/

/-- SplitMix64. -/
abbrev Random := StateM UInt64

def next : Random UInt64 := modifyGet fun (state : UInt64) =>
  let state := state + 0x9e3779b97f4a7c15
  let z := (state ^^^ (state >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), state)

private def below (n : Nat) : Random Nat := do
  if n ≤ 1 then return 0
  else if n < 2 ^ 32 then return (← next).toNat % n
  else
    let mut value := (← next).toNat
    -- 64 bits more than `n` has, so that the remainder is close to uniform.
    for _ in [:n.log2 / 64 + 1] do value := value * 2 ^ 64 + (← next).toNat
    return value % n

private def pick [Inhabited α] (xs : Array α) : Random α := return xs[← below xs.size]!

/-- Small distances most often, any up to about a million sometimes. -/
private def step : Random Nat := do return 1 + (← below (2 ^ (← below 20)))

private def mutateInt (value lo hi : Int) : Random Int := do
  let clamp (n : Int) := max lo (min hi n)
  match ← below 5 with
  | 0 => return clamp (value + (← step))
  | 1 => return clamp (value - (← step))
  | 2 => return if (← below 2) == 0 then lo else hi
  | _ => return lo + (← below (hi - lo + 1).toNat)

private def mutateValue (value : Value) : Random Value := do
  match value with
  | .int n lo hi => return .int (← mutateInt n lo hi) lo hi
  | .bool b => return .bool (!b)
  | .float bits => match ← below 4 with
    | 0 => return .float (bits + 1)
    | 1 => return .float (bits - 1)
    | 2 => return .float (bits ^^^ (1 <<< (← below 64).toUInt64))
    | _ => return .float (← next)
  | .bytes bytes =>
    let at_ ← below bytes.size
    let byte := (← next).toUInt8
    match ← below 4 with
    | 0 => return .bytes (bytes.extract 0 at_ ++ ⟨#[byte]⟩ ++ bytes.extract at_ bytes.size)
    | 1 => return .bytes (bytes.extract 0 at_ ++ bytes.extract (at_ + 1) bytes.size)
    | _ => return .bytes (if bytes.isEmpty then bytes else bytes.set! at_ byte)
  | .text points alphabet =>
    if alphabet.isEmpty then return value
    let at_ ← below points.size
    let (lo, hi) ← pick alphabet
    let point := lo + (← below (hi - lo + 1).toNat).toUInt32
    match ← below 4 with
    | 0 => return .text (points.extract 0 at_ ++ #[point] ++ points.extract at_ points.size) alphabet
    | 1 => return .text (points.extract 0 at_ ++ points.extract (at_ + 1) points.size) alphabet
    | _ => return .text (points.setIfInBounds at_ point) alphabet
  | .clone children => return .clone children

/-- Replace a drawn value that the code under test compared with something by that something. -/
private def matchComparison (entry : Entry) (choices : Array Value) : Random (Array Value) := do
  let (a, b) ← pick entry.comparisons
  -- The hooks see machine words, which may stand for signed numbers.
  let signed := (← below 2) == 0
  let read (word : UInt64) : Int := if signed then word.toInt64.toInt else word.toNat
  let (a, b) := (read a, read b)
  let (left, right) := if (← below 2) == 0 then (a, b) else (b, a)
  let wanted := right + (← pick #[0, 0, 0, 1, -1])
  let mut places := #[]
  for h : i in [:choices.size] do
    match choices[i] with
    | .int n _ _ => if n == left then places := places.push i
    | .bytes bytes => if bytes.data.any (·.toNat == left.toNat) then places := places.push i
    | .text points _ => if points.any (·.toNat == left.toNat) then places := places.push i
    | _ => pure ()
  let at_ ← if places.isEmpty then below choices.size else pick places
  return choices.modify at_ fun
    | .int _ lo hi => .int (max lo (min hi wanted)) lo hi
    | .bytes bytes => .bytes ⟨match bytes.data.findIdx? (·.toNat == left.toNat) with
        | some i => bytes.data.setIfInBounds i wanted.toNat.toUInt8
        | none => bytes.data⟩
    | .text points alphabet => .text (match points.findIdx? (·.toNat == left.toNat) with
        | some i => points.setIfInBounds i wanted.toNat.toUInt32
        | none => points) alphabet
    | other => other

/-- Choose an entry. Mostly by weight, the reciprocal of how many cases have reached what the entry
was first to reach, so effort goes where cases seldom get. -/
private def choose (corpus : Array Entry) (weights : Array Float) : Random Nat := do
  if (← below 4) == 0 then return ← below corpus.size
  let mut left := weights.foldl (· + ·) 0 * (← below (2 ^ 30)).toFloat / (2 ^ 30 : Nat).toFloat
  for h : i in [:weights.size] do
    left := left - weights[i]
    if left < 0 then return i
  return corpus.size - 1

/-- One mutant of a corpus entry, and whether the engine will draw the rest of it at random. Spans
are positions in the original, so at most one operation that moves choices is applied, and it goes
first. -/
private def mutate (corpus : Array Entry) (weights : Array Float) (useComparisons : Bool) :
    Random (Array Value × Bool) := do
  let entry := corpus[← choose corpus weights]!
  if entry.choices.isEmpty then return (#[], true)
  let mut choices := entry.choices
  let operation ← below 10
  if operation < 2 then
    -- Keep a prefix; the engine draws the rest at random.
    choices := choices.extract 0 (← below choices.size)
  else if operation < 5 && !entry.spans.isEmpty then
    let span ← pick entry.spans
    let body := choices.extract span.start span.stop
    let before := choices.extract 0 span.start
    let after := choices.extract span.stop choices.size
    if operation == 2 then choices := before ++ body ++ body ++ after
    else if operation == 3 then choices := before ++ after
    else
      let donor ← pick corpus
      let same := donor.spans.filter (·.label == span.label)
      unless same.isEmpty do
        let other ← pick same
        choices := before ++ donor.choices.extract other.start other.stop ++ after
  if choices.isEmpty then return (choices, true)
  let edits := (← pick #[0, 0, 1, 2]) + (if operation < 5 then 0 else 1)
  for _ in [:edits] do
    if useComparisons && !entry.comparisons.isEmpty && (← below 3) == 0 then
      choices ← matchComparison entry choices
    else
      let at_ ← below choices.size
      choices := choices.set! at_ (← mutateValue choices[at_]!)
  return (choices, operation < 2)

end Guided

structure GuidedOptions where
  /-- Mutated cases per batch. Each batch opens one engine run. -/
  batch : Nat := 64
  /-- Random cases between two batches. Random search never stops, so guidance can cost at most
  its own share of the budget. -/
  randomBetween : Nat := 64
  /-- Also try values the code under test compared a drawn value with. -/
  comparisons : Bool := true
  /-- Also count a case as new when a comparison in the code under test came nearer to equal than
  it ever had, measured by how many bits the difference takes. -/
  distances : Bool := true
  /-- When off, the corpus is a random sample of cases instead of those that reached something new.
  Only useful as an experiment's control, to see what the counters themselves contribute. -/
  novelty : Bool := true
  deriving Repr

structure GuidedReport where
  report : Report
  /-- Cases run before the first failure, or in all when there was none. -/
  searched : Nat := 0
  mutated : Nat := 0
  corpus : Nat := 0
  /-- Distinct branches the search reached, of those in instrumented code. -/
  branches : Nat := 0
  /-- Everything that counted as new: branches, their hit counts, and nearer comparisons. -/
  features : Nat := 0
  /-- Whether a mutated case, not a random one, found the failure. -/
  foundByMutation : Bool := false

private structure Search where
  corpus : Array Guided.Entry := #[]
  searched : Nat := 0
  mutated : Nat := 0
  features : Nat := 0
  stats : Stats := {}

private inductive Step where
  | more | done
  /-- The case failed, or could not run: `check` decides which from the same choices. -/
  | stop (choices : Array Guided.Value)

/-- Run the live case, then move to the next one, which is when the engine hands over the record of
the case just run. -/
private def runCase (session : Internal.Session.type) (property : Property Unit)
    (settings : Settings) (options : GuidedOptions) (mutated : Bool) (search : Search) :
    IO (Search × Step) := do
  engineIO Internal.coverageReset
  let result ← Internal.execute session property settings
  let (_, fresh) ← engineIO Internal.coverageCommit
  let keep := if options.novelty then !fresh.isEmpty else search.searched % 127 == 0
  let compared ← if keep && options.comparisons then engineIO Internal.coverageComparisons else pure #[]
  let more ← engineIO (Internal.next session)
  let stopped := result.status == .failed || result.status == .error ||
    !result.cleanupDiagnostics.isEmpty
  let mut search := { search with
    searched := search.searched + 1
    mutated := search.mutated + (if mutated then 1 else 0)
    features := search.features + fresh.size
    stats := match result.status with
      | .passed => { search.stats with valid := search.stats.valid + 1 }
      | .discarded => { search.stats with invalid := search.stats.invalid + 1 }
      | .overrun => { search.stats with overruns := search.stats.overruns + 1 }
      | _ => search.stats }
  if keep || stopped then
    match Guided.readEntry (← engineIO (Internal.record session)) with
    | .error message => throw (IO.userError s!"Unreadable engine record: {message}")
    | .ok entry =>
      if stopped then return (search, .stop entry.choices)
      let pairs := (Array.range (compared.size / 2)).map fun i =>
        (compared[2 * i]!, compared[2 * i + 1]!)
      search := { search with
        corpus := search.corpus.push { entry with
          features := if options.novelty then fresh else #[], comparisons := pairs } }
  return (search, if more then .more else .done)

private def search (name : String) (property : Property Unit) (settings : Settings := {})
    (options : GuidedOptions := {}) : IO GuidedReport := do
  let refuse (message : String) : GuidedReport :=
    { report := { name, outcome := .error, evaluations := 0, message } }
  if (← engineIO Internal.coverageCounters) == 0 then
    return refuse "No code in this process was compiled with coverage counters"
  if settings.failOnUncovered || settings.observationsDir.isSome then
    return refuse "Guided search does not evaluate cover requirements or write observations"
  let key := settings.databaseKey.getD name
  let budget := settings.maxExamples.toNat
  let scratch ← IO.FS.createTempDir
  try
    engineIO (Internal.coverageForget options.distances)
    let random ← Internal.newSession name (keepRecords := true)
      { settings with phases := settings.phases.filter (· != .shrink) }
    let mut search : Search := {}
    let clock ← IO.monoNanosNow
    let mut state := settings.seed.getD <|
      if settings.derandomize then Guided.fnv key.toUTF8 else clock.toUInt64
    let mut failed : Option (Array Guided.Value) := none
    let mut byMutation := false
    let mut problem := ""
    let mut batches := 0
    let mut tried : Std.HashSet UInt64 := {}
    try
      let mut live ← engineIO (Internal.next random)
      if !live then problem := (← engineIO (Internal.result random)).message
      while live && failed.isNone && search.stats.valid < budget do
        for _ in [:max 1 options.randomBetween] do
          if search.stats.valid ≥ budget then break
          let (after, step) ← runCase random property settings options false search
          search := after
          match step with
          | .more => pure ()
          | .done =>
            live := false
            problem := (← engineIO (Internal.result random)).message
            break
          | .stop choices => failed := some choices; break
        if !live || failed.isSome || search.corpus.isEmpty || options.batch == 0 then continue
        let weights ← search.corpus.mapM fun entry => do
          return 1.0 / (max 1 (← engineIO (Internal.coverageRarity entry.features))).toFloat
        -- At the end of a run the engine moves what it replayed to a second list, and replays that
        -- too in the next run. A new database each time keeps old mutants from coming back.
        batches := batches + 1
        let database := scratch / toString batches
        let batchDirectory := Guided.keyDirectory database key
        IO.FS.createDirAll batchDirectory
        for i in [:min options.batch (budget - search.stats.valid)] do
          let mut bytes := ByteArray.empty
          for _ in [:4] do
            let ((choices, open_), after) :=
              (Guided.mutate search.corpus weights options.comparisons).run state
            state := after
            bytes := Guided.writeChoices .empty choices
            -- Running the same complete case again would show nothing new.
            if open_ then break
            let (known, after) := tried.containsThenInsert (Guided.fnv bytes)
            tried := after
            if !known then break
          IO.FS.writeBinFile (batchDirectory / toString i) bytes
        -- The engine draws the ends of open mutants from this seed, so it must differ too.
        let (seed, after) := Guided.next.run state
        state := after
        let batch ← Internal.newSession name (keepRecords := true) { settings with
          seed := some seed, derandomize := false
          database := some database, databaseKey := some key, phases := #[.reuse]
          suppressHealthChecks := 15, reportMultipleFailures := false }
        try
          let mut more ← engineIO (Internal.next batch)
          while more && failed.isNone && search.stats.valid < budget do
            let (after, step) ← runCase batch property settings options true search
            search := after
            match step with
            | .more => pure ()
            | .done => more := false
            | .stop choices => failed := some choices; byMutation := true
        finally
          engineIO (Internal.close batch)
          IO.FS.removeDirAll database
    finally engineIO (Internal.close random)
    let branches ← engineIO Internal.coverageBranches
    let summary (report : Report) : GuidedReport := {
      report, branches, searched := search.searched, mutated := search.mutated
      corpus := search.corpus.size, features := search.features, foundByMutation := byMutation }
    match failed with
    | some choices =>
      let database := settings.database.getD scratch
      Guided.store database key choices
      let report ← check name property
        { settings with
          database := some database
          phases := if settings.phases.contains .shrink then #[.reuse, .shrink] else #[.reuse] }
      let report := { report with
        evaluations := report.evaluations + search.searched
        stats := { report.stats with
          valid := report.stats.valid + search.stats.valid
          invalid := report.stats.invalid + search.stats.invalid
          overruns := report.stats.overruns + search.stats.overruns }
        reproduction := match report.reproduction, settings.database with
          | .stored _, none => Reproduction.unstored
          | other, _ => other }
      if report.outcome == .passed then
        return summary { report with
          outcome := .nondeterministic
          message := "The search saw a failure that did not happen again on the same choices" }
      return summary report
    | none =>
      let outcome := if !problem.isEmpty || search.stats.valid == 0 then Outcome.error else .passed
      let message := if !problem.isEmpty then problem
        else if search.stats.valid == 0 then
          "No valid examples completed; the campaign cannot establish a passing result"
        else ""
      return summary { name, outcome, message, evaluations := search.searched, stats := search.stats }
  finally IO.FS.removeDirAll scratch

/-- Search with coverage guidance, then shrink and report the first failure as `check` does.
Labels, `cover` requirements, observation files and Tyche output belong to `check`; settings that
ask for them are refused rather than ignored. -/
def checkGuided (name : String) (property : Property Unit) (settings : Settings := {})
    (options : GuidedOptions := {}) : IO GuidedReport := do
  try search name property settings options
  catch e => return { report := { name, outcome := .error, evaluations := 0, message := toString e } }

end Hegel
