# November 30, 2026 maintenance

The public frontend remains on Lean 4.36.0 and libhegel 0.43.1. The
[weekly CI run](https://github.com/alok/hegel-lean/actions/runs/46462463780)
passed on Linux x86-64, Linux ARM64 and macOS ARM64. Lean 4.36.0 remains
the latest stable compiler, and the reviewed Haskell reference head remains
`603eec1c70f4f6e1e445cdf0847c6723fd63997e`.

## Libhegel 0.53.2 candidate

[Libhegel 0.53.2](https://github.com/hegeldev/hegel/releases/tag/libhegel%2F0.53.2)
stops a mutation attempt after five consecutive random continuations exhaust
their input. The local branch `codex/libhegel-0.53.2-candidate` at
`799da3ce08a93e490535aa2a76b890f2d83d5817` uses engine source
`5bb1e6b2cb5d8b9e306d9db63c2336568c35b1d2`, retaining the
[previous candidate's ABI adaptations](maintenance-2026-11-23.md).
Its lock records the header and all three platform archive digests. The
downloaded header and macOS ARM64 archive passed their digest checks.

The candidate passed the required build, integration, FFI, port inventory,
elaboration, panic, concurrency and downstream checks on macOS ARM64. This
includes 48 native signatures, 165 API targets, nine compiler rejection checks,
and all 39 fixed MacIver regressions. The release-updater checks and both example
executables also passed. Three of six separate discovery probes missed a bug,
as on 0.53.1.

The generator fuzz smoke reported zero failing properties. The generated-program
harness classified 200 programs as 33 passing, 159 failing with successful replay,
and eight exhausted, with zero harness bugs. The machine harness classified 50
programs as 38 passing and 12 failing with successful replay, with no exhaustion
or harness bugs. Exhausted programs are not counted as passes.

## Measured change

Compared with 0.53.1 on the same compiler and machine, six fixed regression runs
used 180 fewer property evaluations each. Their final witnesses were unchanged.

| Regression | Seed | 0.53.1 evaluations | 0.53.2 evaluations | Final witness |
| --- | ---: | ---: | ---: | --- |
| irrelevant-option | 0 | 1,256 | 1,076 | `(none, 10)` |
| irrelevant-option | 1 | 1,257 | 1,077 | `(none, 10)` |
| irrelevant-option | 42 | 1,256 | 1,076 | `(none, 10)` |
| multiple-bugs | 0 | 1,330 | 1,150 | `[]` and `[NaN]` |
| multiple-bugs | 1 | 1,330 | 1,150 | `[]` and `[NaN]` |
| multiple-bugs | 42 | 1,330 | 1,150 | `[]` and `[NaN]` |

The remaining fixed regressions retained their witnesses and evaluation counts.
These are execution counts, not a wall-clock speedup measurement.

## Shrinking results and pin decision

The adjacent-UInt64 diagnostic ran seeds 0–199 with 1,000 examples per seed on
both candidates. Each exited 1, with 171 minimal witnesses, 27 nonminimal
witnesses, two discovery misses, and zero engine or replay errors. All 198 found
witnesses replayed twice. Every per-seed record, including evaluation counts,
was identical between 0.53.1 and 0.53.2 and matches the
[November 9 candidate receipt](adjacent-sweep-results-2026-11-09.json).

Seeds 88 and 120 still missed their failure; the published engine found and
minimized both in the [November 16 comparison](maintenance-2026-11-16.md).
The lower execution counts do not resolve those discovery regressions or the
engine-version requirement on existing replay tokens, so main retains 0.43.1.
The published engine also has nonminimal results and discovery misses in the
wider diagnostic. The candidate remains local and was tested on macOS ARM64;
hosted CI covers the published pin.
