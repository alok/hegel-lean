#!/usr/bin/env python3
"""How much of real parsers guided search reaches, against random search on the same budget.

Copies four parsers from the pinned Lean toolchain's own library into a scratch package, renames
their namespaces, compiles the copies with branch counters and feeds them random text or bytes.
Usage: measure_real_code.py [SEEDS as FIRST:COUNT] [CASES] [DIRECTORY]. Prints one JSON line a run.
"""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PREFIX = Path(subprocess.run(['lake', 'env', 'lean', '--print-prefix'], cwd=ROOT, check=True,
                             capture_output=True, text=True).stdout.strip())
COPIES = {
    'Json': ('Lean/Data/Json/Parser.lean', [
        ('namespace Lean.Json.Parser', 'open Lean Lean.Json\nnamespace Lean.Copied.Json.Parser'),
        ('end Json\n\nend Lean', 'end Json\n\nend Lean.Copied')]),
    'Uri': ('Std/Http/Data/URI/Parser.lean', [
        ('namespace Std.Http.URI.Parser', 'namespace Std.Http.URI.Copied'),
        ('end Std.Http.URI.Parser', 'end Std.Http.URI.Copied')]),
    'PosixTz': ('Std/Time/Zoned/Database/PosixTz.lean', [
        ('namespace Std.Time.TimeZone', 'namespace Std.Time.TimeZone.Copied'),
        ('end Std.Time.TimeZone', 'end Std.Time.TimeZone.Copied')]),
    'Lrat': ('Std/Tactic/BVDecide/LRAT/Parser.lean', [
        ('namespace LRAT\n', 'namespace Copied\nopen LRAT\n'), ('end LRAT\n', 'end Copied\n')]),
}
LAKEFILE = '''import Lake
open Lake DSL
package real
require «hegel-lean» from %s
lean_lib Copied where
  roots := #[`Copied.Json, `Copied.Uri, `Copied.PosixTz, `Copied.Lrat]
  moreLeancArgs := #["-fsanitize-coverage=inline-8bit-counters,trace-cmp", "-include", %s]
lean_exe reach where
  root := `Measure
'''
MEASURE = '''import Hegel.Coverage
import Copied.Json
import Copied.Uri
import Copied.PosixTz
import Copied.Lrat
open Hegel Hegel.Property Lean

private def ascii (size : Nat) : Gen String :=
  Gen.text { maxSize := size, minCodepoint := 32, maxCodepoint := 126 }

/-- Printing a huge exponent takes huge memory, so only small ones are printed. -/
private def smallNumbers : Json → Bool
  | .num n => n.exponent < 400 && n.mantissa.natAbs.log2 < 2000
  | .arr xs => xs.attach.all fun ⟨x, _⟩ => smallNumbers x
  | .obj _ => false
  | _ => true

private def json : Property Unit := do
  let text ← draw (ascii 24)
  match Lean.Copied.Json.parse text with
  | .error _ => pure ()
  | .ok value =>
    if smallNumbers value then
      match Lean.Copied.Json.parse value.compress with
      -- `0.0` and `0` are different values that print alike, so compare what is printed.
      | .ok again => assertThat (again.compress == value.compress) "json round trip" s!"{text.quote}: {value.compress}"
      | .error e => failure "json reparse" s!"{text.quote}: {value.compress}: {e}"

private def uri : Property Unit := do
  let text ← draw (ascii 40)
  let parse (text : String) := (Std.Http.URI.Copied.parseURIReference {}).run text.toUTF8
  match parse text with
  | .error _ => pure ()
  | .ok value =>
    let printed := toString value
    match parse printed with
    | .ok again => assertThat (toString again == printed) "uri round trip" s!"{text}: {again}"
    | .error e => failure "uri reparse" s!"{text}: {printed}: {e}"

private def posixTz : Property Unit := do
  let text ← draw (ascii 40)
  let parsed := Std.Time.TimeZone.Copied.parsePosixTz text (← draw Gen.bool)
  -- Always true, but it keeps the compiler from dropping the call.
  assertThat (parsed.isOk || text.length ≤ 40) "posix-tz"

private def lrat : Property Unit := do
  let bytes ← draw (Gen.bytes 0 40)
  let parsed := Std.Tactic.BVDecide.Copied.parseLRATProof bytes
  assertThat (parsed.isOk || bytes.size ≤ 40) "lrat"

def main (args : List String) : IO Unit := do
  let [target, method, first, count, cases] := args | throw (IO.userError "Bad arguments")
  let some property := [("json", json), ("uri", uri), ("posix-tz", posixTz), ("lrat", lrat)].lookup target
    | throw (IO.userError "Unknown target")
  let options : GuidedOptions := if method == "random" then { batch := 0, distances := false } else {}
  for seed in [first.toNat! : first.toNat! + count.toNat!] do
    let start ← IO.monoMsNow
    let result ← checkGuided target property {
      seed := some seed.toUInt64
      database := none
      maxExamples := cases.toNat!.toUInt64
      reportMultipleFailures := false } options
    IO.println (Json.mkObj [("target", toJson target), ("method", toJson method),
      ("seed", toJson seed), ("branches", toJson result.branches), ("cases", toJson result.searched),
      ("ms", toJson ((← IO.monoMsNow) - start)), ("outcome", toJson (reprStr result.report.outcome)),
      ("message", toJson ((result.report.failures[0]?.map (·.message)).getD result.report.message))]).compress
'''


def build(directory: Path) -> Path:
    (directory / 'Copied').mkdir(parents=True, exist_ok=True)
    (directory / 'lean-toolchain').write_text((ROOT / 'lean-toolchain').read_text())
    (directory / 'lakefile.lean').write_text(
        LAKEFILE % (json.dumps(str(ROOT)), json.dumps(str(ROOT / 'c/hegel_instrument.h'))))
    (directory / 'Measure.lean').write_text(MEASURE)
    for name, (source, changes) in COPIES.items():
        text = (PREFIX / 'src/lean' / source).read_text()
        for old, new in changes:
            if text.count(old) != 1:
                raise SystemExit(f'{source}: expected one {old!r}')
            text = text.replace(old, new)
        (directory / f'Copied/{name}.lean').write_text(text)
    subprocess.run(['lake', 'build', 'reach'], cwd=directory, check=True, stdout=sys.stderr)
    return directory / '.lake/build/bin/reach'


def main() -> None:
    first, count = (sys.argv[1] if len(sys.argv) > 1 else '0:5').split(':')
    cases = sys.argv[2] if len(sys.argv) > 2 else '20000'
    with tempfile.TemporaryDirectory(prefix='hegel-real-') as scratch:
        measure = build(Path(sys.argv[3] if len(sys.argv) > 3 else scratch))
        for target in ['json', 'uri', 'posix-tz', 'lrat']:
            for method in ['random', 'guided']:
                subprocess.run([measure, target, method, first, count, cases], check=True)


if __name__ == '__main__':
    main()
