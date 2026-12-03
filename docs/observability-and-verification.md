# Spec Checking, Observability, and Formal Generator Models

`hegel-lean` combines native choice-sequence shrinking (`libhegel`) with four verification and
observability layers informed by recent property-based testing research:

1. **Specification testing (`spec_check%`)** — test theorem, axiom, and `sorry`'d statements
   directly (inspired by Verus SpecCheck).
2. **Observability, coverage, and OpenPBTStats export** — labels, coverage requirements, feature
   quantiles, lazy trace observations, dynamic failure signatures, JSON reports, and Tyche traces
   (inspired by Datadog Systems Research's [Ephyra](https://github.com/datadog-labs/ephyra),
   arXiv:2611.23282).
3. **Tagless-final generators, formal proofs, and `#genstats`** — write a generator once over
   `MonadChoice`, prove soundness/completeness (`Model.Support`) and exact rational distributions
   (`Model.Dist`, `Model.CostDist`) with zero Mathlib dependency, inspect distributions in `#eval`
   with `#genstats`, and execute the same term on native `libhegel` (inspired by
   [Basalt](https://github.com/hgoldstein95/basalt), arXiv:2611.21058).
4. **Generator verification and runtime `Tuning`** — `checkGenerator`, `checkStrategy`, runtime
   affine weight schedules (`Tuning`), and `hillClimbTuning`, backed by a kernel theorem proving
   that tuning weights never alters generator support.

## Testing theorem and axiom statements (`spec_check%`)

`spec_check% thm` inspects the *type* of a theorem, axiom, or `sorry`'d declaration and elaborates
it into a `Property Unit`:

```lean
axiom subAddSpec (a b : Nat) (h : b ≤ a + 1) : a - b + b = a
theorem headSpec (xs : List Nat) (h : xs ≠ []) : xs.head h = xs.headD 0 := by sorry

def checkSub : Property Unit := spec_check% subAddSpec               -- refutes with #["0", "1"]
def checkHead : Property Unit := spec_check% (size := 12) headSpec   -- dependent `h` via `dite`
```

- Explicit and implicit data binders `(x : α)` / `{x : α}` draw from `Arbitrary α` and record their
  `Repr` strings like `property%`.
- Typeclass binders `[C]` are synthesized.
- Non-dependent `Prop` hypotheses discard via `Property.assume (decide P)` rather than counting
  vacuous cases as passes; campaigns with zero valid examples always error.
- **Dependent `Prop` hypotheses** (used in later types or terms, such as `(⟨0, h⟩ : Fin n)` or
  `xs.head h`) elaborate through `dite`, supplying a genuine kernel proof `h : P` on the accepted
  branch and `Property.discard` otherwise.
- `let` bindings in the telescope are preserved without zeta-duplicating their right-hand sides.
- `optParam` and `autoParam` binders (such as `(n : Nat := 0)` or `(h : 0 < n := by omega)`) have
  their default/tactic annotations stripped (including through `abbrev` aliases, local hypotheses,
  wildcard type ascriptions, and partial/named applications like `spec_check% (optPolySpec (α := Nat))`)
  so `spec_check%` tests across the full `Arbitrary` domain instead of collapsing to defaults.
  Local variables shadow globals with the same name as expected.
- Polymorphic or universe-polymorphic statements must be instantiated explicitly, e.g.
  `spec_check% (List.reverse_append (α := Nat))` or `spec_check% (@List.reverse_reverse Nat)`;
  remaining implicit value/proof binders are automatically abstracted into generated parameters or
  preconditions. Undecidable hypotheses or conclusions are compile-time errors.

## Observability, coverage, signatures, and OpenPBTStats

Inside any `Property`:

```lean
let n ← forAll! (Gen.nat 0 50)
Property.classify (n == 0) "zero"
Property.cover! (n >= 25) "upper-half" 20.0
Property.featureNat "n" n
Property.featureText "parity" (if n % 2 == 0 then "even" else "odd")
Property.observeNat "expensive-metric" (fun _ => n * n)   -- evaluated only when a sink is active
let _ ← Property.measure "work" (pure ())                 -- timed in µs only when tracing
```

- `Property.label` / `Property.classify` aggregate deduplicated generation-phase passing-case shares
  into `Report.labels` and forward to native `libhegel` (`hegel_event`, with injective escaping for
  embedded NULs and backslashes) so `Settings.showStatistics := true` emits native statistics in
  `Report.engineOutput` (including events emitted on concurrent cloned branch handles). Shrink-phase
  probes are identified from exact `libhegel` engine phase transitions (`Internal.phase`) and
  excluded from label, coverage, and feature aggregation—even on early-exhausted multi-failure
  campaigns—so failing-campaign statistics are never contaminated by shrink probes.
- `Property.cover` emits a `HealthWarning` (`.uncovered`) if fewer than `minPercent`% of
  generation-phase passing cases satisfy the condition; `Property.cover!` (or
  `Settings.failOnUncovered := true`) turns an otherwise-passing under-covered campaign into
  `Outcome.error`.
- `Property.feature*` computes `min`, `p50`, `p90`, `max`, and `mean` across generation-phase
  passing cases (ignoring `NaN`/`±Inf`), forwards finite observations to native `hegel_event_value`,
  and `featureText` also records `"name=value"` labels and native events.
- `Property.observe*` and `Property.measure` are strictly lazy: their closures and timers run only
  when `Settings.observationsDir` is set or `checkWithSink` attaches an `ObservationSink`.
  `Property.measure` still records elapsed time when its inner action aborts.
- `Property.signature` and `Property.withSignature` override the failure origin for assertions
  inside a case while preserving assertion `SourceLocation` and structural `Diff` evidence,
  letting `reportMultipleFailures := true` discover, separate, shrink, and replay distinct bug
  classes raised from a single assertion (including origins containing embedded NULs).
- `Report.toJson` encodes the full report (outcome, stats, failures, labels, covers, features,
  health warnings), and `Report.diff` (`ReportDiff.render` / `ReportDiff.toJson`) compares baseline
  and candidate campaigns across outcomes, stats, new/resolved failure origins, coverage/label
  deltas, feature quantile shifts, and health warnings. Setting `Settings.reportJsonPath` appends
  one JSON line per run; setting `Settings.observationsDir` writes collision-resistant (FNV-1a
  suffixed) OpenPBTStats JSONL traces (with Unix epoch `run_start`, drawn `"arguments"`,
  `"coverage": null`, and boolean cover features) compatible with
  [Tyche](https://github.com/tyche-pbt/tyche-extension). Sinks and trace files are flushed on
  normal completion as well as on early property or cleanup errors.
- `Settings.applyEnv` and `runTestsWithEnv` apply `HEGEL_FILTER` (comma-separated test-name
  substrings; exits 1 on 0 matches), `HEGEL_SEED`, `HEGEL_EXAMPLES`, `HEGEL_DATABASE`,
  `HEGEL_VERBOSITY`, `HEGEL_SHOW_STATISTICS`, `HEGEL_FAIL_ON_UNCOVERED`, `HEGEL_OBSERVATIONS`, and
  `HEGEL_REPORT_JSON` without recompiling, rejecting malformed values explicitly. See
  [Agent-Driven Testing Workflow](agent-workflow.md) for an end-to-end iterative loop.

## Tagless-final generators, formal proofs, `Tuning`, and `#genstats`

Write a generator once polymorphically over `[MonadChoice m]` (`Hegel/Model.lean`):

```lean
def genBST [MonadChoice m] (θ : Tuning) : Nat → Nat → Nat → m BST
  | 0, _, _ => pure .leaf
  | d + 1, lo, hi =>
    if h : lo ≤ hi then
      Choice.frequencyTuned θ 0 (d + 1)
        [ pure .leaf
        , do
            let k ← MonadChoice.chooseNat lo hi h
            let l ← if k.val == 0 then pure .leaf else genBST θ d lo (k.val - 1)
            let r ← genBST θ d (k.val + 1) hi
            return .node l k.val r ]
        (List.cons_ne_nil _ _)
    else pure .leaf
```

The same definition has four interpretations:

| Interpretation | Module | Purpose |
| --- | --- | --- |
| `Hegel.Gen` | `Hegel.Model` | Native `libhegel` execution with shrinking, targeting, and replay |
| `Model.Support` | `Hegel.Model` | Kernel-checked `IsSoundFor`, `IsCompleteFor`, `IsSoundAndComplete` (0 Mathlib) |
| `Model.Dist`, `Model.CostDist` | `Hegel.Model` | Exact rational sub-probability mass functions (`Rat`), `Dist.compress`, `IsAlmostSure`, `IsUniform`, `IsCostBounded`, `IsMaxCostBounded`, and compositional sub-probability & choice-cost laws |
| `Model.StatGen` | `Hegel.Model`, `Hegel.GenStats` | Pure seeded `StdGen` interpreter driving editor-time `#genstats` and `GenStats.Report.diff` |

Recursive polymorphic generators can use `Choice.boundedFix` or `MonadChoice.defer` to delay
recursive edges in strict monads (`Hegel.Gen`, `Model.StatGen`) while staying definitionally
transparent in `Model.Support`, `Model.Dist`, and `Model.CostDist`.

### Swarm testing (`Choice.swarm*`)

Per-case nonempty feature masks (`Choice.swarmSubset`, `Choice.swarmWith`, `Choice.swarmOneOf`,
`Choice.swarmReplicateM`, `Choice.swarmList`, `Choice.swarmWithTuned`) implement Groce et al.'s
swarm testing polymorphically over `[MonadChoice m]`: one anchor branch is guaranteed active and
every other branch is toggled with `Choice.chooseBool` (which `libhegel` shrinks toward `false`,
minimizing the active feature mask on failure). `Model.support_swarmWith` /
`Model.support_swarmWithTuned`, `Model.support_swarmSubset_sublist`, `Model.Dist.totalMass_swarm*`,
`Model.CostDist.expectedChoices_swarmSubset`, and `Model.CostDist.isMaxCostBounded_swarm*` prove in
Lean's kernel that swarm masking preserves support, never rejects (`totalMass = 1`), can enable any
nonempty subset of cooperating branches without suppressors, and costs exactly `xs.length` random
choices for the mask.

### Runtime `Tuning`, `tuning_schema`, and `tuned_choice%`

`Tuning` stores affine depth-dependent weights `(base, slope)` evaluated as
`max base 1 + depth * slope` (`Tuning.weight_pos` proves `0 < θ.weight i d`). For multi-site
generators, `tuning_schema` declaratively generates `.schema`, `.initial`, and typed per-site
`Tuning.Site` definitions with contiguous offsets, while `tuned_choice%` verifies branch arity
against `site.arity` at compile time and expands directly to `Choice.frequencyAt`:

```lean
tuning_schema ArithTuning where
  | kind => (10, 0), (1, 0), (1, 0)
  | binop => (10, 0), (1, 0)
```

Because every branch retains positive weight, `Model.support_frequencyTuned_eq_oneOf`,
`Model.Dist.totalMass_frequencyTuned`, and `Model.CostDist.isCostBounded_frequencyTuned` prove in
Lean's kernel that changing `Tuning` never alters a generator's support, breaks almost-sure
termination, or invalidates branch cost bounds. Thus `hillClimbTuning` (or an external agent
editing `Tuning.toJson`/`Tuning.fromJson?`) can optimize empirical objectives like diversity or
tree depth while preserving formal proofs (see `Tests/Model.lean`).

### Inspecting and verifying generators

- **Editor-time `#genstats`**: `#genstats (draws := 500) (seed := 7) myGen` runs `Model.StatGen`
  in `#eval` (no native library needed, no module-environment pollution), uses O(1) built-in sizes
  for standard types (`Nat`, `Int`, `String`, `List`, `Array`, `ByteArray`, `Fin`, `Vector`) and
  inline structural constructor-count sizes / head-constructor histograms for recursive and
  multi-constructor inductives (skipping private-constructor types safely, with optional
  `(size := ...)` and `(category := ...)` overrides), formatting output with `Nat`-only arithmetic
  so it is testable under `#guard_msgs`.
- **Runtime `genStats` and `GenStats.Report.diff`**: `genStats "label" myHegelGen 200` produces the
  same `GenStats.Report` (text + JSON) from real `libhegel` samples via `samplesWithStats`,
  including exact discard and overrun counts; `GenStats.Report.diff` compares baseline vs. tuned
  snapshots in deterministic text or JSON.
- **`checkGenerator` / `checkGeneratorProp`**: tests that every generated value satisfies a support
  predicate, shrinking and replaying violations while tracking user metrics as features.
- **`checkStrategy`**: checks a generator against a property's `assume` domain in an isolated
  child context so inner labels, features, signatures, and finalizers cannot leak into the strategy
  report, rejecting generators whose in-domain rate falls below `minValidPercent`%.

## Trust boundaries

- `Model.Support`, `Model.Dist`, `Model.CostDist`, and `Tuning` theorems are kernel-checked by Lean
  with only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry` or Mathlib.
- `spec_check%`, `checkGenerator`, `checkStrategy`, `cover!`, and `genStats` provide empirical
  evidence executed through native `libhegel` (or `StdGen` for `#genstats`); passing a finite
  campaign never proves a universally quantified theorem, and the C bridge and native engine remain
  outside Lean's kernel.
