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

## The second comparison, as fixed before it was run

The first comparison left two things to settle. `dotted-quad`, whose bug needs an octet of exactly
256, stayed hard: the program compares the number, but what is drawn is its digits. And nothing yet
showed that the coverage feedback, not the mutator, did the work.

- `distance` is `guided` where a comparison that comes nearer to equal than ever before, in bits of
  difference, also counts as something new. The properties are now instrumented along with the code
  they test, so an assertion's own comparison can guide the search.
- `blind` is the control. It has the same mutants, operands and random half as `guided`, but its
  corpus is every 128th case instead of the cases that reached something new.

`distance` was developed on `guards`, `dotted-quad` and `seventy-large` at seeds from 1000. Two new
probes, `bracket-depth` and `limit-off-by-one`, were written after it was frozen.

Budget as before, at fresh seeds, 200 to 299. Predictions:

1. `distance` finds `dotted-quad` and `seventy-large` in more seeds than `guided`.
2. `distance` loses to `guided` on `guards`: more cases look new, so effort spreads out.
3. `blind` does far worse than `guided` on `guards`, `utf8-overlong` and `keypad-lock`, and as well
   on `magic-32-bit`, where one operand is the whole answer.

## Why both were run again

A review of the code after those runs found defects in the search itself, not in the plan:

- The engine kept each batch's mutants on a second list and replayed up to 50 of them with the next
  batch, so about 40% of mutants were repeats and random search got 37% of the cases, not half.
- Every batch used the same engine seed, so the ends it drew for unfinished mutants repeated.
- A failed resource cleanup in a discarded case was lost, and `maxExamples` counted discarded cases,
  which `check` does not.

All are fixed, each with a test. The final comparison repeats every method on every probe with the
fixed version, at seeds not used before, 300 to 399. The predictions stay as they are.
