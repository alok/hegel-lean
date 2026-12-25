/-! Small programs with planted bugs. They and the properties that call them are compiled with branch
counters; Hegel itself and the engine are not. -/

namespace CoverageTargets

/-- Four guards, each needing one byte. Coverage sees every guard that is passed. -/
@[noinline] def guards (a b c d : Nat) : Bool :=
  if a == 171 then
    if b == 18 then
      if c == 244 then
        if d == 97 then true else false
      else false
    else false
  else false

/-- One comparison with a 32-bit constant. No branch shows partial progress. -/
@[noinline] def magic (n : Nat) : Bool := n == 0x9e3779b9

/-- UTF-8 decoding that rejects overlong two- and four-byte forms but forgets three-byte ones. -/
def decodeUtf8 (bytes : List Nat) : Option (List Nat) :=
  let continuation (n : Nat) : Bool := 0x80 ≤ n && n < 0xc0
  match bytes with
  | [] => some []
  | a :: rest =>
    if a < 0x80 then (decodeUtf8 rest).map (a :: ·)
    else if 0xc2 ≤ a && a < 0xe0 then
      match rest with
      | b :: rest => if continuation b then
          (decodeUtf8 rest).map (((a - 0xc0) * 64 + (b - 0x80)) :: ·) else none
      | _ => none
    else if 0xe0 ≤ a && a < 0xf0 then
      match rest with
      | b :: c :: rest =>
        let point := (a - 0xe0) * 4096 + (b - 0x80) * 64 + (c - 0x80)
        if continuation b && continuation c && !(0xd800 ≤ point && point < 0xe000) then
          (decodeUtf8 rest).map (point :: ·) else none
      | _ => none
    else if 0xf0 ≤ a && a < 0xf5 then
      match rest with
      | b :: c :: d :: rest =>
        let point := (a - 0xf0) * 262144 + (b - 0x80) * 4096 + (c - 0x80) * 64 + (d - 0x80)
        if continuation b && continuation c && continuation d &&
            0x10000 ≤ point && point < 0x110000 then
          (decodeUtf8 rest).map (point :: ·) else none
      | _ => none
    else none

def encodeUtf8 (points : List Nat) : List Nat :=
  points.flatMap fun n =>
    if n < 0x80 then [n]
    else if n < 0x800 then [0xc0 + n / 64, 0x80 + n % 64]
    else if n < 0x10000 then [0xe0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
    else [0xf0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

/-- A keypad that opens on 7 3 9 1 4 and forgets its progress at a wrong digit. -/
@[noinline] def lockOpens (digits : List Nat) : Bool := Id.run do
  let mut progress := 0
  for digit in digits do
    match progress with
    | 0 => if digit == 7 then progress := 1
    | 1 => progress := if digit == 3 then 2 else 0
    | 2 => progress := if digit == 9 then 3 else 0
    | 3 => progress := if digit == 1 then 4 else 0
    | 4 => progress := if digit == 4 then 5 else 0
    | _ => pure ()
  return progress == 5

inductive Op where
  | push (n : Nat) | add | sub | mul | dup | swap | pop | neg
  deriving Repr

def step (stack : List Int) (op : Op) : List Int :=
  match op, stack with
  | .push n, s => (n : Int) :: s
  | .add, a :: b :: s => (b + a) :: s
  | .sub, a :: b :: s => (b - a) :: s
  | .mul, a :: b :: s => (b * a) :: s
  | .dup, a :: s => a :: a :: s
  | .swap, a :: b :: s => b :: a :: s
  | .pop, _ :: s => s
  | .neg, a :: s => (-a) :: s
  | _, s => s

def eval (program : List Op) : List Int := program.foldl step []

/-- A peephole optimizer. The rule for `push a; push b; swap; sub` subtracts the wrong way round. -/
def optimize : List Op → List Op
  | .push a :: .push b :: .add :: rest => .push (a + b) :: optimize rest
  | .push a :: .push b :: .mul :: rest => .push (a * b) :: optimize rest
  | .push a :: .push b :: .swap :: .sub :: rest =>
    if b ≤ a then .push (a - b) :: optimize rest else .push a :: .push b :: .swap :: .sub :: optimize rest
  | .swap :: .swap :: .swap :: rest => .swap :: optimize rest
  | .dup :: .pop :: rest => optimize rest
  | op :: rest => op :: optimize rest
  | [] => []

/-- How many list elements reach ten, by a loop whose count a hit counter can see. -/
@[noinline] def countLarge (xs : List Nat) : Nat := Id.run do
  let mut count := 0
  for x in xs do
    if x ≥ 10 then count := count + 1
  return count

@[noinline] def meanInBounds (xs : List Float) : Bool :=
  match xs with
  | [] => true
  | x :: rest =>
    let low := rest.foldl (fun a b ↦ if b < a then b else a) x
    let high := rest.foldl (fun a b ↦ if b > a then b else a) x
    let mean := xs.foldl (· + ·) 0 / xs.length.toFloat
    low ≤ mean && mean ≤ high

@[noinline] def distance (m n : Int) : Nat := if m < n then (n - m).toNat else (m - n).toNat

/-- Insertion sort that drops an element equal to the one it lands beside. -/
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: rest => if x < y then x :: y :: rest else if x == y then y :: rest else y :: insert x rest

@[noinline] def sort (xs : List Nat) : List Nat := xs.foldr insert []

/-! The next three were written after the mutator was frozen, to test it on code it was not tuned
on. -/

/-- A dotted-quad parser that lets an octet reach 256. -/
def parseOctet (digits : List Char) (value count : Nat) : Option (Nat × List Char) :=
  match digits with
  | c :: rest =>
    if '0' ≤ c && c ≤ '9' then
      if count == 3 then none else parseOctet rest (value * 10 + (c.toNat - 48)) (count + 1)
    else if count == 0 then none else some (value, digits)
  | [] => if count == 0 then none else some (value, [])

@[noinline] def parseAddress (text : String) : Option (List Nat) := Id.run do
  let mut rest := text.toList
  let mut octets := []
  for i in [:4] do
    if i > 0 then
      match rest with
      | '.' :: after => rest := after
      | _ => return none
    match parseOctet rest 0 0 with
    | some (n, after) =>
      if n > 256 then return none
      octets := n :: octets
      rest := after
    | none => return none
  return if rest.isEmpty then some octets.reverse else none

/-- Days since 0001-01-01. When `correct` is off, every century year counts as a leap year. -/
@[noinline] def dayNumber (year month day : Nat) (correct : Bool) : Nat :=
  let gregorian := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
  let leap := gregorian || (!correct && year % 100 == 0)
  let before := #[0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334][month - 1]!
  365 * (year - 1) + before + day + (if leap && month > 2 then 1 else 0)

inductive Command where
  | deposit (n : Nat) | withdraw (n : Nat) | freeze | thaw | close
  deriving Repr

/-- An account whose balance goes wrong if it is closed while frozen, thawed, then drawn on. -/
@[noinline] def account (commands : List Command) : Int := Id.run do
  let mut balance : Int := 0
  let mut frozen := false
  let mut closed := false
  for command in commands do
    match command with
    | .deposit n => if !frozen && !closed then balance := balance + n
    | .withdraw n =>
      if frozen then pure ()
      else if closed then
        if n > 90 then balance := balance - n
      else if n ≤ balance then balance := balance - n
    | .freeze => if !closed then frozen := true
    | .thaw => frozen := false
    | .close => if frozen && balance > 0 then closed := true
  return balance

/-! The next two were written after comparison distances were added, for the same reason. -/

/-- A bracket checker that keeps only six levels, and calls anything deeper balanced. -/
@[noinline] def balanced (text : List Nat) (depthLimit : Nat) : Bool := Id.run do
  let mut stack : List Nat := []
  for c in text do
    if c == 0 || c == 1 then
      stack := c :: stack
      if stack.length > depthLimit then return true
    else
      match stack with
      | top :: rest => if top == c - 2 then stack := rest else return false
      | [] => return false
  return stack.isEmpty

/-- A spending limit that is off by one: reaching it exactly is allowed. -/
@[noinline] def withinLimit (amounts : List Nat) : Bool := amounts.foldl (· + ·) 0 ≤ 777777

@[noinline] def belowLimit (amounts : List Nat) : Bool := amounts.foldl (· + ·) 0 < 777777

end CoverageTargets
