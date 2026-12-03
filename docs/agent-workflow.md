# Agent-Driven Testing Workflow

`hegel-lean` supports closed-loop, agent-driven property-based testing inspired by
[Ephyra](https://github.com/datadog-labs/ephyra), [Basalt](https://github.com/hgoldstein95/basalt),
and [Tyche / OpenPBTStats](https://github.com/tyche-pbt/tyche-extension). A coding agent can
smoke-check specifications, inspect generator distributions without leaving Lean's editor, optimize
runtime weight schedules without breaking formal proofs, and diff baseline vs. evolved campaigns.

## 1. Smoke-check specifications before proving (`spec_check%`)

Refute broken theorem statements, `sorry`'d lemmas, and axioms before investing proof effort:

```lean
axiom candidateSpec (n : Nat := 0) (h : 0 < n := by omega) : (⟨0, h⟩ : Fin n).val = 0
def checkCandidate : Property Unit := spec_check% candidateSpec
```

`spec_check%` strips `optParam` and `autoParam` defaults so optional parameters are still generated
across their full `Arbitrary` domain, and dependent `Prop` hypotheses elaborate through `dite`.
If a campaign refutes the statement, `libhegel` shrinks and replays the minimal counterexample.

## 2. Write one generator over `[MonadChoice m]`

Author domain generators polymorphically over `[MonadChoice m]` (`Hegel/Model.lean`):

- Declare multi-site branch weights with `tuning_schema` and dispatch with `tuned_choice%` so site
  offsets are computed automatically and branch arities are checked at compile time.
- Use `Choice.swarmSubset`, `Choice.swarmWith`, `Choice.swarmReplicateM`, `Choice.swarmList`, or
  `Choice.swarmWithTuned` to disable suppressor operations on a per-case basis while letting
  `libhegel` shrink the active feature subset on failure.
- Prove soundness/completeness (`Model.Support`), almost-sure termination (`Model.IsAlmostSure`),
  uniformity (`Model.IsUniform`), expected choice-cost bounds (`Model.IsCostBounded`), and
  worst-case choice-cost bounds (`Model.IsMaxCostBounded`) once in Lean's kernel (zero `sorry`,
  zero Mathlib). Because `Model.support_frequencyTuned_eq_oneOf` and `Model.support_swarmWith` hold
  for every `Tuning` schedule, runtime tuning cannot break support proofs.

```lean
tuning_schema ExprTuning where
  | kind => (10, 0), (1, 0), (1, 0)
  | binop => (10, 0), (1, 0)
```

## 3. Diagnose generator distributions before running properties

- **Editor-time (`#genstats`)**: run `#genstats (draws := 500) (seed := 7) myGen` in Lean without
  loading `libhegel` to inspect outcomes, diversity, choice counts, structural sizes, and head
  constructors.
- **Runtime (`genStats`, `checkGenerator`, `checkStrategy`)**:
  - `genStats "label" myGen 200` samples the native engine with exact discard and overrun counts.
  - `checkGenerator` empirically verifies a generator's support predicate and shrinks violations.
  - `checkStrategy` checks a generator's in-domain rate against a property's `assume` preconditions
    in an isolated child context without failing on real property bugs.

## 4. Run observable, filterable campaigns from the CLI

Use `runTestsWithEnv hegel_suite%` as the test executable's `main` so agents can retarget, scale,
and instrument campaigns without recompiling:

```sh
HEGEL_FILTER="bst,swarm" \
HEGEL_SEED=42 \
HEGEL_EXAMPLES=500 \
HEGEL_SHOW_STATISTICS=true \
HEGEL_FAIL_ON_UNCOVERED=true \
HEGEL_OBSERVATIONS=.lake/observations \
HEGEL_REPORT_JSON=.lake/reports.jsonl \
  lake test
```

- `HEGEL_FILTER` accepts comma-separated substrings and exits with code `1` if a non-empty filter
  matches zero tests (preventing silent false passes).
- `Property.label`, `Property.classify`, `Property.feature*`, and `Property.cover` / `cover!`
  aggregate strictly over generation-phase passing cases (shrink probes never contaminate label,
  coverage, or feature statistics) and forward events/values to `libhegel`'s native statistics
  report when `Settings.showStatistics := true`.
- `Settings.observationsDir` writes collision-safe OpenPBTStats `.jsonl` files (including
  `"arguments"`, `"coverage": null`, `"features"`, `"observations"`, and `"timing"`) readable by
  Tyche. `Property.observe*` and `Property.measure` incur zero cost unless tracing is active.
- `Property.signature` / `Property.withSignature` separate multiple bug classes raised through a
  single assertion so `reportMultipleFailures` discovers, shrinks, and replays each distinct class.

## 5. Tune, diff, and iterate

Close the loop by comparing baseline and tuned/evolved runs quantitatively:

- Run `hillClimbTuning` (or edit `Tuning.toJson` / `Tuning.fromJson?` / `Tuning.Schema.toJson`
  externally) against a diversity, size, or coverage objective.
- Compare generator snapshots with `GenStats.Report.diff baseline candidate` (`.render` for
  deterministic text, `.toJson` for machine consumption).
- Compare full campaign outcomes with `Report.diff baseline candidate` (`.render` and `.toJson`)
  to inspect new/resolved failure origins, coverage satisfaction transitions (`[fixed]` /
  `[REGRESSED]`), label deltas, feature `p50`/`p90`/`mean` shifts, and health-warning changes.

## Trust boundaries

Kernel proofs over `Model.Support`, `Model.Dist`, `Model.CostDist`, and `Tuning` use only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical runs (`spec_check%`,
`check`, `checkGenerator`, `checkStrategy`, `genStats`, `hillClimbTuning`) execute outside the
kernel through `libhegel` or `StdGen` and can refute statements or measure distributions, never
prove universal theorems.
