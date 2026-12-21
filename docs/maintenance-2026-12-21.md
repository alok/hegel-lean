# December 21, 2026 maintenance

## Lean upgrade

Current main moves from Lean 4.36.0 to
[Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1).
The frontend builds without Lean or C source changes. `lean-toolchain`, the
README and the port inventory now agree on the new compiler version. The
immutable release tags retain their original toolchains.

Before this change, the [weekly CI run](https://github.com/alok/hegel-lean/actions/runs/50846070571)
passed on Linux x86-64, Linux ARM64 and macOS ARM64 at `87ceced`.
The checks below validate Lean 4.37.1 locally on macOS ARM64; the push's CI run
provides the separate Linux and macOS results.

## Local validation

The build and all required checks passed:

```sh
lake build hegel_tests hegel_examples hegel_lean_examples hegel_maciver_tests hegel_panic_probe hegel_concurrency_tests hegel_adjacent_sweep hegel_fuzz hegel_fuzz_harness
lake test
python3 scripts/check_ffi.py
python3 scripts/check_port.py
python3 scripts/test_elaboration.py
python3 scripts/test_safety.py
python3 scripts/test_concurrency.py
python3 scripts/test_downstream.py
python3 scripts/test_engine_update.py
```

The ABI check matched 49 Lean/C signatures. The port inventory validated 165 API
targets across 29 feature families, and all 17 compiler rejection checks passed.
The integration suite exercised derivation, proof-carrying generators, property
syntax, registration, observability, formal generator models, shrinking and
replay against libhegel 0.43.1. The downstream consumer passed derivation,
cross-module private-constructor statistics, test filtering and failure-exit
checks. The panic subprocess terminated with exit 1 as required.

All 39 fixed MacIver regressions passed. Four of six separate discovery probes
missed their bug; these remain coverage misses, not successful bug discoveries.
The generator fuzz smoke reported zero failing properties. Of 200 generated
programs, 35 passed, 157 failed and replayed successfully, eight exhausted and
zero exposed harness bugs. The machine harness produced 38 passes and 12
replayed failures across 50 programs, with no exhaustion or harness bugs.
Exhausted programs are not counted as passes.

Both example executables passed. The deliberately failing example exited 1 and
shrank to `n = 5`. Additional commands were:

```sh
lake exe hegel_examples
lake exe hegel_lean_examples
lake exe hegel_examples fail  # expected exit 1 and n = 5
lake exe hegel_fuzz 2 200
lake exe hegel_fuzz_harness 0 200 100
lake exe hegel_fuzz_harness 0 50 50 machines
```

Local logs and command exit codes are retained under
`.lake/maintenance-2026-12-21/`; generated artifacts are not committed.

## Engine and reference review

Libhegel remains pinned to 0.43.1; `engine-lock.json`, its source revision and
all asset digests are unchanged.
[0.53.7](https://github.com/hegeldev/hegel/releases/tag/libhegel%2F0.53.7)
changes observability output and shrinking, including redundant-case avoidance
and integer reduction across separate failure ranges.
[0.53.8](https://github.com/hegeldev/hegel/releases/tag/libhegel%2F0.53.8)
adds Antithesis setup-completion reporting.

The [0.53.8 runner source](https://github.com/hegeldev/hegel/blob/d5c3c7388768de8c039a46bc09edb44344ec438f/libhegel/src/native/test_runner.rs)
was compared with 0.53.6 at `852c07bba663c688d7985ff7af62833fb0d91eb7`.
Its `first_check_replays` implementation and generation-phase block are
unchanged. This source review does not resolve the observation-phase
compatibility failure recorded in the [December 14 validation](maintenance-2026-12-14.md).
No 0.53.8 runtime compatibility or shrinking result is claimed here. Promoting a
new engine still requires explicit confirmation-replay accounting and a passing
integration gate; the earlier failure assertion remains intact.

The reviewed API reference head is unchanged at
`603eec1c70f4f6e1e445cdf0847c6723fd63997e`. No reference-driven frontend change
was needed in this review.
