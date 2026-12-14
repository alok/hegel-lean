# December 14, 2026 maintenance

The public frontend remains on Lean 4.36.0 and libhegel 0.43.1.
The [weekly CI run](https://github.com/alok/hegel-lean/actions/runs/49335979862)
passed on Linux x86-64, Linux ARM64 and macOS ARM64 at `b095682`.
Lean 4.36.0 remains the latest stable compiler. The reviewed Haskell reference
head is unchanged at `603eec1c70f4f6e1e445cdf0847c6723fd63997e`.

## Candidate and compatibility gate

[Libhegel 0.53.4](https://github.com/hegeldev/hegel/releases/tag/libhegel%2F0.53.4)
changes seeded generation by visiting span labels in first-occurrence order.
[0.53.6](https://github.com/hegeldev/hegel/releases/tag/libhegel%2F0.53.6)
adds native observation callbacks, JSON Lines output and expanded statistics.
The local branch `codex/libhegel-0.53.6-candidate` at
`18df0ec0b9ef5439ce8bfe633e209029f9c16e5a` merges current public main into the
previous candidate. It uses engine source
`852c07bba663c688d7985ff7af62833fb0d91eb7`. Its lock records the header and
all three platform archive digests; the downloaded header and macOS ARM64
archive passed their digest checks.

The candidate builds, but **the full integration check fails**. The frontend's
existing observation test expects the first execution after a discovered failure
in single-failure mode to be labeled `shrink`. The candidate instead reports four
confirmation executions as `generate` before entering `shrink`. The engine's
`first_check_replays` confirms a discovery while the generation phase is still
active; reading the phase markers alone cannot distinguish those confirmations
from search cases. The assertion remains in place, with the observed statuses
added to its failure message.

This mismatch was exposed by combining the newer engine with current main's
observability features. It is not a passing compatibility result, and this review
does not establish which prior candidate release first introduced it. The
frontend needs explicit confirmation-replay accounting before promotion. The
candidate does not yet bind the new native observation callbacks.

The separate checks passed on macOS ARM64: 51 Lean/C signatures, 165 API targets,
17 compiler rejection cases, panic safety, concurrency, downstream Lake use,
release discovery and the example executables. The standalone MacIver suite
passed all 39 fixed regressions; three of its six separate discovery probes
still missed a bug. The generator fuzz smoke reported zero failing properties.
The generated-program harness reported 33 passes, 159 failures with successful
replay, eight exhausted programs and zero harness bugs. The machine harness
reported 38 passes, 12 failures with successful replay and zero harness bugs.
Exhausted programs are not counted as passes. The full integration run stops at
the observation assertion, so checks after it are not claimed as executed.

## Discovery and shrinking

Both engines were run locally on Lean 4.36.0 with the identical
`Tests/AdjacentSweep.lean` driver, seeds 0–199, 1,000 examples per seed and no
database. The [complete receipt](adjacent-sweep-results-2026-12-14.json) records
every witness, outcome, evaluation count and replay count.

| Engine | Minimal | Nonminimal | Missed | Engine or replay errors |
| --- | ---: | ---: | ---: | ---: |
| Published 0.43.1 | 167 | 29 | 4 | 0 |
| Candidate 0.53.6 | 173 | 27 | 0 | 0 |

The candidate found all 200 failures, and every witness replayed twice. This
includes seeds 88 and 120, which the 0.53.2 candidate missed. Shrinking remains
mixed: compared with that candidate, seeds 78 and 163 now reach `(0, 1)`, while
seeds 15 and 160 stop at nonminimal witnesses. Both current diagnostic runs
exited 1; neither is reported as a successful shrinking test.

Main retains 0.43.1 because the candidate does not pass the frontend's integration
gate. The better discovery result does not override that failure. The candidate
is local and unpushed, and has only been tested on macOS ARM64. Hosted CI covers
the published pin. Existing replay tokens remain engine-version-sensitive.
