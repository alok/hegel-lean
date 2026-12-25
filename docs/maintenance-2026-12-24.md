# December 24, 2026 maintenance

The pinned engine moves from libhegel 0.43.1 to
[0.53.10](https://github.com/hegeldev/hegel/releases/tag/libhegel%2F0.53.10), source
`8b15d3dab89bf34fb7a78ae2378b0dd56551350f`. Lean stays at 4.37.1. Replay tokens name their engine
version, so tokens and database entries saved with 0.43.1 do not carry over.

## The blocker

The [December 14 candidate](maintenance-2026-12-14.md) failed one observation check. In
single-failure mode the case after a discovery must be a shrink probe, and it was labeled
`generate`. Reproduced here with 0.53.10 and the original check, the trace after the discovery is:

| Execution | Label with 0.53.10, before | Label now |
| --- | --- | --- |
| `arg1 = 81`, the discovery | `generate` | `generate` |
| `arg1 = 81`, four more times | `generate` | `replay` |
| `arg1 = 81`, then `0`, `1`, … | `shrink` | `shrink` |

Since 0.44 the engine repeats each new failure four times, to learn whether it is deterministic
before shrinking it. It does this without leaving the generation phase, and the bridge knew the
phase only from the engine's phase messages. The engine also re-runs every failure once more after
the last phase ends.

The label was the visible part. For a flaky failure, a repeat can pass, and the frontend then
counted that pass as a generated case: in `stats.valid`, label shares, cover rates and features.

The engine does know which cases are repeats, because it leaves them out of its own observation
records, and `hegel_test_case_wants_observation` says so per case. The bridge now registers an
observation callback that discards its input, and reads that answer. Repeats are labeled `replay`,
counted in the new `Stats.confirmations`, and kept out of every other total. The records cost about
5 µs a case (a 60-seed adjacent sweep took 5.3 to 5.8 s against 4.5 s without them).

## What else the new engine changed

- **Maximum sizes.** `2^64 - 2` now means "use the engine's default". An explicit bound of exactly
  that value is passed as unbounded, so it keeps its meaning.
- **Output.** Verbose output now includes each case's own trace. The bridge always asks for verbose
  output, to follow the phases, so it now drops anything not printed by the engine itself unless
  the caller chose a verbose level.
- **Concurrent machines.** The engine may change how many workers are active from round to round;
  round notes give that number instead of the maximum. Concurrency alone no longer makes a failure
  nondeterministic. A failure that reproduces every time is shrunk and has a blob. One that was also
  seen to pass is `nondeterministic`, with the engine's evidence in `Report.message` and no blob.
- **Empty regex languages.** `[^\s\S]` is rejected at once instead of after 50 discarded cases.
- **Environment.** The engine reads its own `HEGEL_*` variables. Settings the frontend sets still
  win, but a value the engine cannot parse, such as `HEGEL_VERBOSITY=Quiet` with a capital, is now
  an error where `Settings.applyEnv` accepts it.

## Tests whose expectation changed

Three existing expectations described the old engine and were rewritten, not removed:

- **Single failure:** the case after a discovery had to be labeled `shrink`. Now every case between
  the discovery and the first `shrink` must be a `replay` with the discovery's exact arguments,
  there must be at least one, and nothing after them may be labeled `generate`.
- **Shrinking disabled:** every case had to be labeled `generate`. Now every case that is not a
  `replay` must be, and each `replay` must repeat an earlier failing case.
- **Concurrent failure:** a rule that always fails had to be `nondeterministic` without a blob. That
  rule must now fail with a blob that replays, and a rule that fails only on some executions carries
  the old expectation.

The empty-language fuzz probe expects the new error. A new test makes a flaky failure pass during
confirmation and checks that no statistic moves.

## Finding bugs

Both engines, same Lean, same drivers, seeds 0–199, 1,000 examples per seed, no database, Linux
x86-64. Every row is in the [receipt](engine-sweep-results-2026-12-24.json).

| Probe | 0.43.1 missed | 0.53.10 missed |
| --- | ---: | ---: |
| Adjacent `UInt64` values | 4 | 0 |
| NaN among default floats (`multiple-bugs-default-discovery`) | 89 | 24 |
| 70 elements of 10 or more (`seventy-default-discovery`) | 200 | 199 |

On the NaN probe, 75 seeds were found only by 0.53.10 and 10 only by 0.43.1. The 70-element probe is
out of reach of random generation at this budget on either engine: with 20,000 examples and 20 seeds,
0.43.1 found it 4 times and 0.53.10 once, too few to separate them. In the MacIver suite, whose
three seeds are the "six discovery probes" of earlier records, 0.43.1 misses four and 0.53.10 three.

Shrinking stays mixed. In the adjacent sweep:

| Engine | Minimal | Nonminimal | Missed | Errors |
| --- | ---: | ---: | ---: | ---: |
| 0.43.1 | 167 | 29 | 4 | 0 |
| 0.53.10 | 173 | 27 | 0 | 0 |

These counts equal the December 14 macOS ARM64 measurement of 0.53.6.

## Validation

Local, Linux x86-64: `lake test`, 49 FFI signatures, 165 API targets, 17 compiler rejection checks,
panic safety, the concurrency watchdog, the downstream consumer, the release updater, both example
programs and the deliberate failure (`n = 5`). All 39 fixed MacIver regressions pass. Fuzz smoke:
no failing generator properties; 200 random programs, 33 passed, 159 failed and replayed, 8
exhausted, no harness bugs; 50 random machines, 38 passed, 12 failed and replayed.

GitHub Actions passed the same steps on Linux x86-64, Linux ARM64 and macOS 15 ARM64 at `7f61335`
before it went to `main`.
