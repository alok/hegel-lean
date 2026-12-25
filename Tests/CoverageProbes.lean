import Hegel.Coverage
import Tests.CoverageTargets

/-! The properties whose bugs the guided-search tests and sweep look for. -/

namespace CoverageProbes
open Hegel Hegel.Property CoverageTargets

structure Probe where
  name : String
  property : Property Unit

private def byte : Gen Nat := Gen.nat 0 255

private def op : Gen Op := do
  match ← Gen.nat 0 7 with
  | 0 => return .push (← Gen.nat 0 20)
  | 1 => return .add
  | 2 => return .sub
  | 3 => return .mul
  | 4 => return .dup
  | 5 => return .swap
  | 6 => return .pop
  | _ => return .neg

def guards : Probe := { name := "guards", property := do
  let a ← draw byte; let b ← draw byte; let c ← draw byte; let d ← draw byte
  assertThat (!CoverageTargets.guards a b c d) "guards" }

def utf8 : Probe := { name := "utf8-overlong", property := do
  let bytes ← draw (Gen.list byte 0 12)
  match decodeUtf8 bytes with
  | none => pure ()
  | some points => assertThat (encodeUtf8 points == bytes) "utf8" }

def lock : Probe := { name := "keypad-lock", property := do
  let digits ← draw (Gen.list (Gen.nat 0 9) 0 20)
  assertThat (!lockOpens digits) "lock" }

def optimizer : Probe := { name := "peephole-optimizer", property := do
  let program ← draw (Gen.list op 0 20)
  assertThat (eval (optimize program) == eval program) "optimizer" }

def magic : Probe := { name := "magic-32-bit", property := do
  assertThat (!CoverageTargets.magic (← draw (Gen.nat 0 (2^32 - 1)))) "magic" }

def seventy : Probe := { name := "seventy-large", property := do
  let xs ← draw (Gen.list (Gen.nat 0 1000) 0 100)
  assertThat (countLarge xs < 70) "seventy" }

def mean : Probe := { name := "float-mean", property := do
  assertThat (meanInBounds (← draw (Gen.list Gen.float 0 12))) "mean" }

def adjacent : Probe := { name := "adjacent-uint64", property := do
  let (m, n) ← draw (Gen.filter (fun (m, n) ↦ m != n)
    (Gen.pair (Gen.int 0 (2^64 - 1)) (Gen.int 0 (2^64 - 1))) 10)
  assertThat (distance m n > 1) "adjacent" }

def sorting : Probe := { name := "sort-drops-duplicates", property := do
  let xs ← draw (Gen.list (Gen.nat 0 1000000) 0 20)
  assertThat ((CoverageTargets.sort xs).length == xs.length) "sort" }

def address : Probe := { name := "dotted-quad", property := do
  let text ← draw (Gen.text { maxSize := 15, minCodepoint := 46, maxCodepoint := 57 })
  match parseAddress text with
  | none => pure ()
  | some octets => assertThat (octets.all (· < 256)) "address" }

def date : Probe := { name := "leap-century", property := do
  let year ← draw (Gen.nat 1 9999); let month ← draw (Gen.nat 1 12); let day ← draw (Gen.nat 1 28)
  assertThat (dayNumber year month day false == dayNumber year month day true) "date" }

private def command : Gen Command := do
  match ← Gen.nat 0 4 with
  | 0 => return .deposit (← Gen.nat 0 100)
  | 1 => return .withdraw (← Gen.nat 0 100)
  | 2 => return .freeze
  | 3 => return .thaw
  | _ => return .close

def account : Probe := { name := "frozen-account", property := do
  let commands ← draw (Gen.list command 0 20)
  assertThat (CoverageTargets.account commands ≥ 0) "account" }

def brackets : Probe := { name := "bracket-depth", property := do
  let text ← draw (Gen.list (Gen.nat 0 3) 0 24)
  assertThat (balanced text 6 == balanced text 100) "brackets" }

def limit : Probe := { name := "limit-off-by-one", property := do
  let amounts ← draw (Gen.list (Gen.nat 0 300000) 0 8)
  assertThat (withinLimit amounts == belowLimit amounts) "limit" }

def all : Array Probe :=
  #[guards, utf8, lock, optimizer, magic, seventy, mean, adjacent, sorting, address, date, account,
    brackets, limit]

end CoverageProbes
