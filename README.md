# Hegel for Lean 4

[![CI](https://github.com/alok/hegel-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/alok/hegel-lean/actions/workflows/ci.yml)

Write generators, properties, and state machines in Lean. Hegel generates inputs, shrinks
failures, and saves counterexamples for the next run.

```lean
import Hegel
open Hegel Hegel.Property

@[hegel_test] def reverseTwice : Property Unit :=
  property% (fun xs : List Nat => xs.reverse.reverse == xs)

def main : IO UInt32 := runTests hegel_suite%
```

The frontend uses native **libhegel 0.53.10** and **Lean 4.37.1**. It includes typed generator
builders, finite enumeration and filtering, native recursion budgets, source-aware assertions,
resource management, pools, sequential and concurrent state machines, forks, structured reports,
and persistent replay. The [port inventory](scripts/port-api.json) maps the reference API's
feature families to Lean implementations, tests, and explicit language adaptations.

V2 adds `deriving Arbitrary`, size-aware default generators, dependent data and proof-carrying
subtypes, compiler-checked test registration, `spec_check%` for theorem and axiom statements
(including dependent hypotheses and `optParam`/`autoParam` binders), first-class observability
(`label`, `classify`, `cover!`, `feature`, native `libhegel` statistics forwarding, lazy
`observe`/`measure`, dynamic `signature`, JSON reports, `Report.diff`, `HEGEL_FILTER`,
OpenPBTStats/Tyche traces), and a zero-dependency tagless-final generator model (`MonadChoice`,
swarm testing, formal `Model.Support` and rational `Model.Dist`/`CostDist` uniformity/cost proofs,
declarative `tuning_schema`/`tuned_choice%`, `#genstats`, `GenStats.Report.diff`,
`checkGenerator`, `checkStrategy`, and `hillClimbTuning`). See
[Lean integration](docs/lean-integration.md),
[Spec checking, observability, and formal generator models](docs/observability-and-verification.md),
and [Agent-driven testing workflow](docs/agent-workflow.md) for examples and supported types. The
complete v1 API remains available, and its stable baseline is preserved at
[v1.0.0](https://github.com/alok/hegel-lean/releases/tag/v1.0.0).

## Install and run

Install [elan](https://github.com/leanprover/elan), a C compiler, Python 3, and curl. On macOS,
install the Xcode command-line tools. No Haskell toolchain, Rust compiler, or testing server is
needed. The first build downloads the platform's static engine archive and header and checks
both SHA-256 hashes against [engine-lock.json](engine-lock.json). Cached builds work offline.

```sh
git clone https://github.com/alok/hegel-lean.git
cd hegel-lean
lake build hegel_tests hegel_examples
lake test
lake exe hegel_examples
lake exe hegel_examples fail  # deliberately fails and shrinks n to 5
```

The supported platforms are Linux x86-64, Linux ARM64, and Apple Silicon macOS. CI tests all
three. Windows and Intel macOS are not supported by the build integration.

In another Lake project using the same Lean toolchain:

```lean
require «hegel-lean» from git "https://github.com/alok/hegel-lean" @ "main"
```

The immutable `v2.0.0` release uses Lean 4.34.0; current `main` uses Lean 4.37.1.
Run `lake update` and commit `lake-manifest.json` to retain the resolved revision. Engine fetching
and native linking propagate to the consumer's executable. Properties run in compiled Lake
executables; the native engine is not loaded into the editor's `#eval` process.

Mark your test executable with `@[test_driver]` in `lakefile.lean` and use
`runTests hegel_suite%` as its `main : IO UInt32`. `lake test` then runs all imported
`@[hegel_test]` properties. [The complete Lean example](Examples/Lean.lean) also demonstrates
derived generators with dependent proof fields: `lake exe hegel_lean_examples`.

## Generators

`Gen α` supports `pure`, `<$>`, `<*>`, and dependent `do` notation. Public composition records
shrinking spans. Finite alternatives retain enumeration metadata, allowing `Gen.filtered` and
`Gen.mapMaybe` to eliminate impossible alternatives before drawing.

| Family | API |
| --- | --- |
| Numbers | `Gen.bool`, arbitrary-precision `int` and `nat`, signed and unsigned machine widths, `float`, `float32` |
| Text and binary | `char`, `text`, `bytes`, `regex`, `email`, `url`, `domain`, `uri`, `uuid` |
| Alphabets | Unicode categories, explicit inclusion/exclusion, codecs, and named character sets |
| Collections | Lists, arrays, fixed vectors, nonempty lists, unique collections, ordered and hash maps/sets |
| Alternatives | Finite choice, weighted choice, options, pairs, static filtering, bounded dynamic filtering |
| Time | Validated dates, times and datetimes; exact arbitrary-precision picosecond durations |
| Recursion | Explicit depth-bounded recursion or native shared depth/leaf budgets |
| Typed builders | `Gen.Builder` constructors with type-directed bounds, sizes, alphabets, and recursion modifiers |

```lean
def interval : Gen (Int × Int) := do
  let lo ← Gen.int (-1000) 1000
  let hi ← Gen.int lo (lo + 100)
  return (lo, hi)
```

`Gen.fin` and `Gen.vector` return values with checked bound and length proofs. Functions can also
be generated by mapping ordinary values to closures; use `draw` when the result lacks `Repr`.
Finite enumeration is optional metadata, not a promise to enumerate infinite domains.

Direct low-level generators preserve their existing error API. Invalid configurations in the
new builders and higher-level generators produce stable, shrinkable validation failures.
Engine invariants and native-handle errors abort the campaign. See [generator details](docs/generators.md).

## Properties and replay

`forAll!` records generated values, while `draw` omits their representation. `assert!`,
`assertEq!`, `assertNe!`, `assertProp!`, and `failure!` capture source locations. Their failure
origins include the Lean module and source position, avoiding absolute checkout paths in replay
identities. Explicit-origin `assertThat`, `assertEq`, `assertNe`, and `assertProp` remain available.

```lean
def bounded : Property Unit := do
  let n ← forAll! (Gen.int 0 100)
  assert! (n < 5) because "expected a small number"

def inspect : IO Unit := do
  let report ← check "bounded" bounded { seed := some 42, database := none }
  IO.println (← report.renderRich)
  for failure in report.failures do
    if !failure.blob.isEmpty then
      IO.println (reprStr (← replay failure.blob bounded))
```

This property shrinks to `n = 5`. Blobs require the same engine version and compatible property
code. Changing an assertion's location or the order of draws can invalidate earlier replay.

- `check` returns a `Report` distinguishing passing, failing, engine/error, and nondeterministic
  outcomes. Evidence distinguishes reconstructed counterexamples from observations without replay.
- `check!` prints the report and raises an IO error for every non-passing outcome. `runTests`
  returns a process exit code and fits a Lake test driver.
- Campaigns with no valid examples cannot pass, including when rejection health checks are
  suppressed or the selected phases execute nothing.
- `resource acquire release` and `registerFinalizer` release per-case resources in reverse order
  after workers settle. Every cleanup is attempted. Cleanup errors retain the original evidence
  and stop the campaign before further execution.
- `annotate`, `footnote`, structural diffs, source excerpts, pool lineage, and worker/round notes
  support plain, styled, ASCII, and Unicode reporting.
- `Property.io` runs effects on each execution, including shrinking and replay. Reset mutable
  state in case setup. `target` guides generation toward larger finite scores.
- `sample` draws exactly one case and raises an error if it rejects. `samples` collects from
  one generation-only campaign; finite-space exhaustion can return fewer values than requested.

The default database is `.hegel/examples`, keyed by a stable test name. Set `database := none`
for ephemeral tests. `Settings` also controls phases, seed/derandomization, backend, verbosity,
stateful step count, clone depth, health checks, multiple failures, and engine output.
`Report.evaluations` includes shrinking executions and excludes final evidence reconstruction.

## Coverage-guided search (experimental)

`import Hegel.Coverage` adds `checkGuided`, which mixes the engine's random search with mutants of
cases that reached new branches of the code under test, and with values that code compared its
inputs to. Failures shrink, replay and report as usual. The code under test needs branch counters,
which are compiler flags on its library:

```lean
lean_lib MyCode where
  moreLeancArgs := #["-fsanitize-coverage=inline-8bit-counters,trace-cmp",
    "-include", (__dir__ / ".lake/packages/hegel-lean/c/hegel_instrument.h").toString]
```

```lean
let result ← checkGuided "parser" property { maxExamples := 20000 }
IO.println result.report.render
```

On 14 small programs with planted bugs it was far ahead on the seven that random search missed most
or all of the time, and two to ten times slower on the seven that random search finds anyway. On four
parsers from Lean's own library it reached 23 to 87% more branches in the same time, and found no bug.
On the eight real bugs found so far it did no better than random search.
[The comparison](docs/coverage-guided-2026-12-24.md) has the numbers and the limits. Its interface may
change.

## Stateful and concurrent properties

`Stateful.Machine` combines initial state, weighted rules, and invariants. The native engine
selects rules, rejects unavailable actions, and shrinks action sequences. `Pool α` tracks values
that rules create, reuse, consume, and transfer, with their lineage retained in reports.

`Stateful.Concurrent` adds concurrency bounds and rule groups. Dedicated OS threads retain one
cloned engine stream per worker across rounds. A round joins before root-thread invariants run;
rules in different groups do not overlap.

`Property.Branch` offers pairs, mapping, replication, and bounded fan-out. Bounded replication
caps both active workers and native clones. Results retain input order and every branch settles
before a failure returns. `Property.Fork` offers `spawn`, `join`,
`poll`, `cancel`, and `scoped`. Polling does not discharge a fork's join-or-cancel obligation;
a fork left open after a normal return is a malformed test. Early failure, discard, or exhaustion
cancels and settles open forks while preserving the original outcome and cleanup diagnostics.

Choice streams can replay; real-time thread interleavings cannot be guaranteed to replay. When
the engine sees a failure pass on a replay of the same choices, the outcome is `nondeterministic`:
the report keeps the last failing execution's journal and the engine's evidence, and offers no
blob. A concurrent failure that reproduces every time is an ordinary failure, shrunk and replayable.
Cancellation uses Lean's cooperative task cancellation at draw and `Property.io` boundaries.
A worker blocked forever inside foreign IO cannot be forcibly interrupted by Lean. Shared state
must use suitable synchronization, and clone creation must occur in a consistent order.

## Verification

See the [v1 validation record](docs/validation.md) for suite coverage and the concrete audit fixes.
The [v2 validation details](docs/lean-integration.md#validation) cover deriving, proof-carrying
shrinking, test registration, and downstream Lake use. The [December 24 maintenance record](docs/maintenance-2026-12-24.md)
covers the move from libhegel 0.43.1 to 0.53.10: what changed for callers, and how the two
engines compare at finding and shrinking bugs.

`lake test` executes the real pinned engine. Tests cover bounds, enumeration, native recursion,
shrinking minima, exact replay, persistence, source identities, cleanup, pool lifecycle,
sequential schedules, concurrent overlap, worker groups, and error propagation.

```sh
python3 scripts/check_ffi.py        # compile against every Lean-emitted native prototype
python3 scripts/test_safety.py      # unchecked Lean panic must fail in a subprocess
python3 scripts/test_downstream.py  # build and execute a separate Lake consumer
```

[David R. MacIver blog regressions](docs/maciver-tests.md) include 13 scenarios across three seeds,
the 70-copies-of-10 stress case, dependent generators, Unicode, and distinct NaN/empty-list
failures. Two discovery probes retain observed coverage misses rather than treating them as
proofs of coverage. CI uploads machine-readable receipts. Run `lake exe hegel_maciver_tests`
for this suite alone.

The native bridge checks thread ownership, case-family identity, closed handles, and string
lengths, including embedded NULs. Each native allocation has an explicit matching release;
external-object finalizers provide fallback cleanup.

Lean checks frontend types and proof fields. This is **not a formal verification of the engine
or C bridge**. Native code, the compiler/runtime, and the ABI remain trusted. Starting a campaign
enables Lean's process-wide fatal-panic policy: an unchecked `panic!` or out-of-bounds `get!`
terminates the executable with failure rather than supplying a default value and reporting a
false pass. Ordinary property assertion failures still shrink and replay.

## Maintenance

CI runs on pushes, pull requests, manual dispatch, and weekly. Engine updates are deliberate:

```sh
python3 scripts/update_engine.py --dry-run  # inspect the proposed lock
python3 scripts/update_engine.py
lake build hegel_tests hegel_examples
lake test
python3 scripts/check_ffi.py
python3 scripts/test_safety.py
python3 scripts/test_downstream.py
```

Review upstream changes and all platform results before accepting a new pin. Engine source,
release tag, artifact URLs, and hashes are recorded in `engine-lock.json`; builds never silently
follow upstream `main`. The current [engine source](https://github.com/hegeldev/hegel/tree/8b15d3dab89bf34fb7a78ae2378b0dd56551350f/libhegel)
is pinned for inspection. New releases are discovered in the
[engine monorepo](https://github.com/hegeldev/hegel/releases); legacy `libhegel-v*` tags
remain available through `--tag`, and existing locked downloads keep their original URLs.

MIT licensed. See [LICENSE](LICENSE) and the engine's [license](vendor/HEGEL-LICENSE).
This is an independent frontend.

## Acknowledgments

The API and behavioral contracts were informed by Mercury Technologies' Haskell
[zizek client at 6b25365](https://github.com/MercuryTechnologies/zizek/tree/6b25365f6c6e2d9bbe6970a3eb892ba4c076e241),
and the regression scenarios by David R. MacIver's writing on property-based testing.
