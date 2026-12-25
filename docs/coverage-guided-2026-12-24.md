# Coverage-guided search: a first measured step

Status: experimental. `Hegel.Coverage` is not imported by `Hegel`.

## What it does

`checkGuided` runs the engine's own random search. Between stretches of it, it runs cases mutated
from earlier ones that reached a branch, or a hit count of a branch, that no case had reached.
Half the cases stay random, so guidance can cost at most half the budget.

- Branches: the code under test is compiled with clang's 8-bit edge counters. Lean's own C goes
  through clang, so this needs only compiler flags on that library.
- Comparisons: the operands of unequal comparisons in a corpus case are kept, and some mutants put
  one operand where the other was drawn. `Nat` and `Int` are pointers in Lean's C, which clang does
  not trace, so `c/hegel_instrument.h` adds them.
- Mutants: sequences of the engine's typed choices, not bytes. A mutant changes values within their
  drawn range, repeats, removes or swaps generator spans, or keeps a prefix and lets the engine draw
  the rest. Every mutant is a value the generator can make.
- Running mutants: the engine has no call to run a proposed sequence, so mutants go through its
  example database, one engine run per batch of 64.
- Failures: the failing choices go to `check`, which shrinks, replays and reports them as usual.

## The comparison, as fixed before it was run

Methods: `random` (the engine's search, as `check` runs it), `target` (the same, with the number of
branches a case reached given to the engine as a score), `mutate` (guided, branch counters only),
`guided` (branch counters and comparisons).

Twelve planted bugs, in `Tests/CoverageTargets.lean`. The mutator was tuned only on `guards` and
`utf8-overlong`, at seeds from 1000. Seven others had been run at three seeds before tuning. The
last three (`dotted-quad`, `leap-century`, `frozen-account`) were written after the mutator was
frozen and had never been run.

Budget: seeds 0 to 99, 20,000 cases each. Main measure: seeds that find the bug. Second: total
cases, and total milliseconds, divided by bugs found.

Predictions:

1. `guided` finds `guards`, `utf8-overlong`, `magic-32-bit` and `dotted-quad` in more seeds than
   `random`.
2. `mutate` does no better than `random` on `magic-32-bit`: no branch shows progress.
3. Guidance does not help on `float-mean`, `adjacent-uint64`, `sort-drops-duplicates` or
   `leap-century`, which random search finds quickly, and needs at most twice the cases there.
4. It does not help on `seventy-large`: hit counts are recorded in ranges, and 32 to 127 is one.
5. A guided case costs several times a random one, so on easy bugs guidance loses on time.
