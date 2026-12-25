#!/usr/bin/env python3
"""Check that an ordinary Lake consumer inherits the native link dependencies."""
from pathlib import Path
import json
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
with tempfile.TemporaryDirectory(prefix='hegel-consumer-') as d:
    dest = Path(d)
    (dest / 'lean-toolchain').write_text((ROOT / 'lean-toolchain').read_text())
    (dest / 'lakefile.lean').write_text('''import Lake
open Lake DSL
package consumer
require «hegel-lean» from ''' + json.dumps(str(ROOT)) + '''
@[default_target, test_driver]
lean_exe consumer where
  root := `Main
lean_lib Consumer
lean_lib Checked where
  moreLeancArgs := #["-fsanitize-coverage=inline-8bit-counters,trace-cmp", "-include", ''' +
        json.dumps(str(ROOT / 'c/hegel_instrument.h')) + ''']
lean_exe guided where
  root := `Guided
lean_exe unguided where
  root := `Unguided
''')
    (dest / 'Checked.lean').write_text('''@[noinline] def checkedMagic (n : Nat) : Bool := n == 3735928559
''')
    guided = '''import Hegel.Coverage
%s
open Hegel Hegel.Property
def main : IO UInt32 := do
  let result ← checkGuided "magic" (do
    assertThat (!checkedMagic (← draw (Gen.nat 0 4294967295))) "magic")
    { database := none, seed := some 42, maxExamples := 5000 }
  IO.println result.report.render
  return if result.report.outcome == .failed then 1 else 2
'''
    (dest / 'Guided.lean').write_text(guided % 'import Checked')
    (dest / 'Unguided.lean').write_text(
        guided % 'def checkedMagic (n : Nat) : Bool := n == 3735928559')
    (dest / 'Consumer').mkdir()
    (dest / 'Consumer/Opaque.lean').write_text('''import Hegel
namespace Consumer.Opaque
structure OpaqueBox where
  private mk ::
  value : Nat
  deriving Repr

def OpaqueBox.ofNat (n : Nat) : OpaqueBox := ⟨n⟩

inductive SecretBranch where
  | private hidden (n : Nat)
  | visible (n : Nat)
  deriving Repr

def SecretBranch.mkHidden (n : Nat) : SecretBranch := .hidden n
end Consumer.Opaque
''')
    (dest / 'Consumer/Properties.lean').write_text('''import Hegel
import Consumer.Opaque
open Hegel Hegel.Property Consumer.Opaque
namespace Consumer
structure Packet where
  n : Nat
  value : Fin (n + 1)
  valid : value.val ≤ n
  deriving Repr, Arbitrary
def genOpaqueBox [MonadChoice m] : m OpaqueBox := do
  let n ← MonadChoice.chooseNat 0 5 (Nat.zero_le 5)
  return OpaqueBox.ofNat n.val
def genSecretBranch [MonadChoice m] : m SecretBranch :=
  Choice.oneOf [
    (fun n => SecretBranch.mkHidden n.val) <$> MonadChoice.chooseNat 0 3 (Nat.zero_le 3),
    (fun n => SecretBranch.visible n.val) <$> MonadChoice.chooseNat 0 3 (Nat.zero_le 3)
  ] (List.cons_ne_nil _ _)
#guard_msgs (drop info) in
#genstats (draws := 12) (seed := 0) genOpaqueBox
#guard_msgs (drop info) in
#genstats (draws := 12) (seed := 0) genSecretBranch
@[hegel_test] def derived : Property Unit :=
  property% (fun p : Packet => decide (p.value.val ≤ p.n))
@[hegel_test] def reverseTwice : Property Unit :=
  property% (fun xs : List Nat => xs.reverse.reverse == xs)
@[hegel_test] def native : Property Unit := do
  let n ← forAll (Gen.int 0 100)
  assertProp! (n ≥ 0)
  let pool ← Pool.named "consumer values"
  pool.add n
  assertEq! (← draw pool.reuse) n
  let date ← draw (Gen.date ⟨2024, 2, 29⟩ ⟨2024, 2, 29⟩)
  assert! date.valid
  let pair ← Property.Branch.concurrently (pure (1 : Nat)) (pure (2 : Nat))
  assertEq! pair (1, 2)
end Consumer
''')
    (dest / 'Main.lean').write_text('''import Consumer.Properties
open Hegel
def main (args : List String) : IO UInt32 := do
  if args.contains "fail" then
    runTests #[{ name := "deliberate generated failure"
                 property := property% (fun n : Nat => decide (n < 5))
                 settings := { database := none, seed := some 42 } }]
  else
    let tests : Array Test := hegel_suite% in Consumer
    runTestsWithEnv (tests.map fun t => { t with
      settings := { database := none, seed := some 42, maxExamples := 10 } })
''')
    subprocess.run(['lake', 'build'], cwd=dest, check=True)
    subprocess.run(['lake', 'test'], cwd=dest, check=True)
    filtered = subprocess.run(['lake', 'exe', 'consumer'], cwd=dest,
                              env={**os.environ, 'HEGEL_FILTER': 'reverseTwice'},
                              capture_output=True, text=True, timeout=60)
    if filtered.returncode != 0 or 'reverseTwice' not in filtered.stdout or 'derived' in filtered.stdout:
        raise SystemExit('Downstream HEGEL_FILTER did not run only reverseTwice:\n' +
                         filtered.stdout + filtered.stderr)
    unmatched = subprocess.run(['lake', 'exe', 'consumer'], cwd=dest,
                               env={**os.environ, 'HEGEL_FILTER': 'no_such_property'},
                               capture_output=True, text=True, timeout=60)
    if unmatched.returncode != 1 or 'matched 0' not in unmatched.stdout + unmatched.stderr:
        raise SystemExit('Downstream unmatched HEGEL_FILTER did not exit 1:\n' +
                         unmatched.stdout + unmatched.stderr)
    failure = subprocess.run(['lake', 'exe', 'consumer', 'fail'], cwd=dest,
                             capture_output=True, text=True, timeout=60)
    if failure.returncode != 1 or 'Draw 1: 5' not in failure.stdout + failure.stderr:
        raise SystemExit('Downstream generated failure did not shrink and exit 1:\n' +
                         failure.stdout + failure.stderr)
    for name, status, text in [
            ('guided', 1, 'magic: Assertion failed'),
            ('unguided', 2, 'No code in this process was compiled with coverage counters')]:
        run = subprocess.run(['lake', 'exe', name], cwd=dest, capture_output=True, text=True,
                             timeout=600)
        if run.returncode != status or text not in run.stdout:
            raise SystemExit(f'Downstream {name} search: exit {run.returncode}\n' +
                             run.stdout + run.stderr)
    print('Downstream derivation, cross-module #genstats private ctors, HEGEL_FILTER, lake test, failure exit code, and guided search passed.')
