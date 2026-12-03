#!/usr/bin/env python3
"""Exercise compiler rejection paths for generator derivation and test registration."""
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
subprocess.run(['lake', 'build', 'Hegel'], cwd=ROOT,
               env=dict(os.environ, LAKE_RESTORE_ARTIFACTS='true'), check=True)
CASES = [
    ('indexed', '''inductive Indexed : Nat → Type where
  | zero : Indexed 0
  deriving Arbitrary
''', 'does not support indexed inductives'),
    ('mutual', '''mutual
inductive A where
  | leaf | node (b : B)
  deriving Arbitrary
inductive B where
  | node (a : A)
  deriving Arbitrary
end
''', 'does not support mutual inductives'),
    ('type_field', '''structure DynamicValue where
  ty : Type
  value : ty
  deriving Arbitrary
''', 'cannot generate a type-valued field'),
    ('missing_instance', '''opaque Custom : Type
structure Missing where
  value : Custom
  deriving Arbitrary
''', 'Arbitrary Custom'),
    ('bad_registration', '@[hegel_test] def wrong : Nat := 10\n',
     'requires Hegel.Test or Hegel.Property Unit'),
    ('bare_function', '@[hegel_test] def wrong (b : Bool) : Bool := b\n',
     'use property% to generate function arguments'),
    ('axiom_registration', '@[hegel_test] axiom missing : Property Unit\n',
     'requires an executable definition'),
    ('empty_suite', 'def empty : Array Test := hegel_suite% in Missing.Namespace\n',
     'found no registered tests'),
    ('proof_field', '''structure Uncheckable (p : Prop) where
  evidence : p
  deriving Arbitrary
''', 'Decidable'),
    ('spec_check_undecidable', '''axiom undecidableSpec (n : Nat) (h : ∃ k : Nat, k * k = n) : n ≥ 0
example : Property Unit := spec_check% undecidableSpec
''', 'is not Decidable'),
    ('spec_check_type_param', '''axiom polySpec {α : Type} (x : α) : x = x
example : Property Unit := spec_check% polySpec
''', 'type parameter'),
    ('spec_check_not_prop', '''example : Property Unit := spec_check% (42 : Nat)
''', 'is not a proof of a proposition'),
    ('tuning_schema_dup', '''tuning_schema DupTuning where
  | branch => (1, 0), (2, 0)
  | branch => (3, 0)
''', 'duplicate site'),
    ('tuning_schema_reserved', '''tuning_schema ReservedTuning where
  | schema => (1, 0)
''', 'is reserved'),
    ('tuned_choice_arity', '''tuning_schema SmallTuning where
  | pair => (1, 0), (2, 0)
example [MonadChoice m] (θ : Tuning) : m Nat :=
  tuned_choice% θ, SmallTuning.pair, 0 =>
    | pure 0
    | pure 1
    | pure 2
''', 'site expects 2 branches, got 3'),
    ('tuned_choice_computed_arity', '''def computedSite : Tuning.Site := { name := `k, offset := 0, arity := 1 + 2 }
example [MonadChoice m] (θ : Tuning) : m Nat :=
  tuned_choice% θ, computedSite, 0 =>
    | pure 0
''', 'site expects 3 branches, got 1'),
    ('tuned_choice_zero_arity', '''def zeroSite : Tuning.Site := { name := `z, offset := 0, arity := 0 }
example [MonadChoice m] (θ : Tuning) : m Nat :=
  tuned_choice% θ, zeroSite, 0 =>
    | pure 0
''', 'site expects 0 branches, got 1'),
]
with tempfile.TemporaryDirectory(prefix='elaboration-', dir=ROOT / '.lake') as d:
    for name, code, expected in CASES:
        path = Path(d) / f'{name}.lean'
        path.write_text('import Hegel\nopen Hegel\n' + code)
        result = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=ROOT,
                                capture_output=True, text=True, timeout=30)
        output = result.stdout + result.stderr
        if result.returncode == 0 or expected not in output:
            raise SystemExit(f'{name}: expected rejection containing {expected!r}\n{output}')
        print(f'ok: elaboration rejects {name}')
print(f'All {len(CASES)} compiler rejection checks passed.')
