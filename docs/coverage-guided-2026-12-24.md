# Coverage-guided search: a first measured step

Status: experimental. `Hegel.Coverage` is not imported by `Hegel`.

## What it does

`checkGuided` runs the engine's own random search. Between stretches of it, it runs cases mutated
from earlier ones that reached something new: a branch, a hit count of a branch, or a comparison nearer to
equal than any before. Half the cases stay random, so guidance can cost at most half the budget.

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

## Result

On 14 small programs with planted bugs, over 100 seeds of at most 20,000 cases each, the best guided
method (`distance`, the default) was far ahead of random search on the seven bugs that random search
missed most or all of the time, in cases and in time. On the seven that random search nearly always
finds it needed from two fifths to one and a quarter times the cases, and two to ten times as long.

Seeds of 100 that found the bug:

| Bug | `random` | `target` | `mutate` | `guided` | `distance` | `blind` |
|---|---:|---:|---:|---:|---:|---:|
| `guards` | 0 | 0 | 68 | 100 | 100 | 0 |
| `utf8-overlong` | 40 | 74 | 75 | 100 | 100 | 58 |
| `keypad-lock` | 24 | 48 | 98 | 100 | 100 | 25 |
| `peephole-optimizer` | 97 | 98 | 100 | 100 | 100 | 93 |
| `magic-32-bit` | 0 | 0 | 0 | 100 | 100 | 100 |
| `seventy-large` | 3 | 2 | 33 | 29 | 98 | 11 |
| `dotted-quad` | 0 | 0 | 8 | 6 | 61 | 0 |
| `limit-off-by-one` | 0 | 0 | 0 | 1 | 100 | 0 |
| `bracket-depth` | 100 | 100 | 100 | 100 | 100 | 100 |
| `float-mean` | 100 | 100 | 100 | 100 | 100 | 100 |
| `adjacent-uint64` | 100 | 100 | 100 | 100 | 100 | 100 |
| `sort-drops-duplicates` | 100 | 100 | 100 | 100 | 100 | 100 |
| `leap-century` | 100 | 100 | 100 | 100 | 100 | 100 |
| `frozen-account` | 100 | 100 | 100 | 100 | 100 | 100 |

Cases per bug found:

| Bug | `random` | `target` | `mutate` | `guided` | `distance` | `blind` |
|---|---:|---:|---:|---:|---:|---:|
| `guards` | – | – | 22,239 | 1,087 | 1,339 | – |
| `utf8-overlong` | 38,802 | 11,249 | 13,824 | 2,918 | 2,042 | 24,109 |
| `keypad-lock` | 71,699 | 28,920 | 4,699 | 2,900 | 1,974 | 69,755 |
| `peephole-optimizer` | 6,017 | 5,635 | 2,679 | 2,281 | 2,265 | 7,384 |
| `magic-32-bit` | – | – | – | 142 | 142 | 142 |
| `seventy-large` | 658,094 | 993,978 | 48,472 | 55,521 | 3,573 | 173,946 |
| `dotted-quad` | – | – | 238,495 | 319,593 | 22,045 | – |
| `limit-off-by-one` | – | – | – | 1,992,535 | 4,706 | – |
| `bracket-depth` | 204 | 223 | 83 | 81 | 82 | 147 |
| `float-mean` | 5.0 | 5.0 | 5.0 | 5.0 | 5.0 | 5.0 |
| `adjacent-uint64` | 154 | 144 | 113 | 78 | 80 | 63 |
| `sort-drops-duplicates` | 7.9 | 7.9 | 7.9 | 7.9 | 7.9 | 7.9 |
| `leap-century` | 195 | 159 | 223 | 236 | 247 | 280 |
| `frozen-account` | 577 | 461 | 373 | 356 | 390 | 499 |

Milliseconds per bug found:

| Bug | `random` | `target` | `mutate` | `guided` | `distance` | `blind` |
|---|---:|---:|---:|---:|---:|---:|
| `guards` | – | – | 1,945 | 104 | 132 | – |
| `utf8-overlong` | 1,203 | 503 | 1,919 | 431 | 322 | 3,625 |
| `keypad-lock` | 2,534 | 1,238 | 765 | 511 | 370 | 11,819 |
| `peephole-optimizer` | 279 | 306 | 543 | 516 | 537 | 1,434 |
| `magic-32-bit` | – | – | – | 11 | 9.3 | 11 |
| `seventy-large` | 24,183 | 48,060 | 9,158 | 11,336 | 871 | 31,884 |
| `dotted-quad` | – | – | 16,541 | 23,212 | 1,737 | – |
| `limit-off-by-one` | – | – | – | 239,656 | 647 | – |
| `bracket-depth` | 7.1 | 10 | 13 | 17 | 15 | 24 |
| `float-mean` | 0.5 | 0.5 | 3.9 | 4.4 | 4.6 | 3.8 |
| `adjacent-uint64` | 5.8 | 6.7 | 15 | 11 | 13 | 9.5 |
| `sort-drops-duplicates` | 0.6 | 0.7 | 3.3 | 3.6 | 3.6 | 2.4 |
| `leap-century` | 4.4 | 5.1 | 18 | 22 | 24 | 27 |
| `frozen-account` | 26 | 29 | 89 | 100 | 104 | 98 |

Microseconds per case:

| Bug | `random` | `target` | `mutate` | `guided` | `distance` | `blind` |
|---|---:|---:|---:|---:|---:|---:|
| `guards` | 22 | 32 | 87 | 95 | 99 | 93 |
| `utf8-overlong` | 31 | 45 | 139 | 148 | 157 | 150 |
| `keypad-lock` | 35 | 43 | 163 | 176 | 187 | 169 |
| `peephole-optimizer` | 46 | 54 | 202 | 226 | 237 | 194 |
| `magic-32-bit` | 20 | 28 | 63 | 78 | 66 | 75 |
| `seventy-large` | 37 | 48 | 189 | 204 | 244 | 183 |
| `dotted-quad` | 22 | 29 | 69 | 73 | 79 | 72 |
| `limit-off-by-one` | 32 | 41 | 114 | 120 | 138 | 133 |
| `bracket-depth` | 35 | 45 | 163 | 208 | 182 | 162 |
| `float-mean` | 95 | 94 | 779 | 880 | 931 | 758 |
| `adjacent-uint64` | 38 | 47 | 135 | 141 | 159 | 152 |
| `sort-drops-duplicates` | 75 | 88 | 422 | 456 | 459 | 302 |
| `leap-century` | 22 | 32 | 81 | 91 | 95 | 95 |
| `frozen-account` | 45 | 62 | 239 | 282 | 266 | 196 |

Per-seed counts are in [the results file](coverage-guided-results-2026-12-24.json).

What does the work:

- Coverage does, not the mutator. `blind` has the same mutants and operands without the feedback, and
  does about as well as `random` on `guards`, `keypad-lock`, `dotted-quad` and `limit-off-by-one`.
  Only `magic-32-bit` needs no feedback: one operand is the whole answer.
- Branches alone (`mutate`) are not enough for bugs behind an exact number. Operands help when the
  number compared is the number drawn, and distances when it is computed from what was drawn, as with
  the digits of an address or a sum.
- `seventy-large` is the MacIver discovery probe (70 of up to 100 elements at least 10) that both
  engine versions miss in at least 199 of 200 seeds at 1,000 cases. Guided search finds it in 98 of
  100 at 20,000, against 3 for random search, by following the assertion's own `count < 70`.
- The engine's `target`, given the number of branches as a score, costs up to half as much again
  per case and helps on two bugs of the 14. It needs nothing but the counters.

What it does not show:

- The bugs were planted by the author of the search. On real code it has found only bugs that random
  search finds as quickly (below).
- A guided case takes three to ten times as long as a random one. Much of that is files: mutants reach
  the engine through its example database on disk. A property that takes milliseconds to run would
  not notice; these take microseconds.
- Times are from one shared four-core Linux machine. Cases are exact for a seed; times are not.

### Real code

`scripts/measure_real_code.py` copies four parsers from the pinned Lean toolchain's own library,
compiles the copies with counters and feeds them random printable text (random bytes for LRAT). There
is no planted bug, so the measure is how many distinct branches a run reaches. A guided case here
takes about twice as long as a random one, so random search also gets twice the cases. Median of 20
seeds, with the range:

| Parser | Random, 20,000 cases | Random, 40,000 (same time) | Guided, 20,000 | Gain at the same time |
|---|---:|---:|---:|---:|
| JSON | 302 (252–322) | 322 (298–342) | 397 (358–434) | 23% |
| URI | 931 (902–989) | 977 (941–1,026) | 1,242 (1,190–1,282) | 27% |
| POSIX time zone | 316 (277–370) | 326 (287–392) | 440 (395–491) | 35% |
| LRAT proof | 177 (157–224) | 205 (164–245) | 383 (264–467) | 87% |

In all four the worst guided run reached more than the best random one. The generators here are naive
on purpose; one that writes mostly valid JSON would leave less to gain.

The JSON and URI properties also check that a parsed value prints to text that parses to a value
that prints the same. Guided search ran 3.2 million cases of each and found no failure.

### Real bugs

A hunt the same evening put 77 properties on Lean 4.37.1's own library (times, TOML, JSON, tries,
diffs, containers, encodings) and nine on other libraries, and ran each with both searches. It found
eight real bugs there, all shallow, and guided search had no advantage on any. The first cases of a guided run
are random ones, and at these sizes that is nearly the whole run. Seeds that found each bug, the same
number for both methods in every cell:

| Bug in | 10 cases | 30 cases | 100 cases | 300 cases |
|---|---:|---:|---:|---:|
| floats printed as JSON | 39 of 40 | 40 | 40 | 40 |
| longest prefix in a trie | 25 of 40 | 32 | 40 | 40 |
| histogram behind a diff | 40 of 40 | 40 | 40 | 40 |
| printing an empty TOML key | 40 of 40 | 40 | 40 | 40 |
| printing a TOML time | 30 of 40 | 39 | 40 | 40 |
| adding milliseconds | 39 of 40 | 40 | 40 | 40 |
| setting milliseconds | 35 of 40 | 40 | 40 | 40 |
| longest prefix, module copied and compiled with counters | 56 of 100 | 79 | 100 | |
| histogram, module copied and compiled with counters | 100 of 100 | 100 | 100 | |
| an XML printer, compiled with counters | 87 of 100 | 100 | 100 | 100 |

In the first seven rows only the property and the generic code it specializes had counters, because
the toolchain's library comes compiled without them. The rest had counters throughout. On copies of
seven more structures compiled with counters (two tries, two persistent containers, diff, edit
distance, strong components), 380,000 guided cases and as many random ones found nothing. So the
advantage above holds for planted bugs behind rare conditions, and no real bug of that kind has turned
up yet. The hunt's worst bugs came from differential tests against an independent program, outside
HegelLean.

### The predictions

| Prediction | Outcome |
|---|---|
| `guided` beats `random` on `guards`, `utf8-overlong`, `magic-32-bit`, `dotted-quad` | Yes, though `dotted-quad` only 6 to 0 |
| `mutate` does no better than `random` on `magic-32-bit` | Yes, 0 and 0 |
| At most twice the cases on the four easy bugs, and no help there | Yes, but for `adjacent-uint64`, where it halved them |
| No help on `seventy-large` | Wrong: 29 to 3 |
| Loses on time on easy bugs | Yes |
| `distance` beats `guided` on `dotted-quad` and `seventy-large` | Yes, 61 to 6 and 98 to 29 |
| `distance` loses to `guided` on `guards` | In cases, by a quarter; both find it every time |
| `blind` far worse than `guided` on `guards`, `utf8-overlong`, `keypad-lock`, equal on `magic-32-bit` | Yes |

## What was decided before each run

### The first comparison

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

### The second comparison

The first comparison left two things to settle. `dotted-quad`, whose bug needs an octet of exactly
256, stayed hard: the program compares the number, but what is drawn is its digits. And nothing yet
showed that the coverage feedback, not the mutator, did the work.

- `distance` is `guided` where a comparison that comes nearer to equal than ever before, in bits of
  difference, also counts as something new. The properties are now instrumented along with the code
  they test, so an assertion's own comparison can guide the search.
- `blind` is the control. It has the same mutants, operands and random half as `guided`, but its
  corpus is every 128th case (127th in the final run) instead of the cases that reached something new.

`distance` was developed on `guards`, `dotted-quad` and `seventy-large` at seeds from 1000. Two new
probes, `bracket-depth` and `limit-off-by-one`, were written after it was frozen.

Budget as before, at fresh seeds, 200 to 299. Predictions:

1. `distance` finds `dotted-quad` and `seventy-large` in more seeds than `guided`.
2. `distance` loses to `guided` on `guards`: more cases look new, so effort spreads out.
3. `blind` does far worse than `guided` on `guards`, `utf8-overlong` and `keypad-lock`, and as well
   on `magic-32-bit`, where one operand is the whole answer.

### Why both were run again

A review of the code after those runs found defects in the search itself, not in the plan:

- The engine kept each batch's mutants on a second list and replayed up to 50 of them with the next
  batch, so about 40% of mutants were repeats and random search got 37% of the cases, not half.
- Every batch used the same engine seed, so the ends it drew for unfinished mutants repeated.
- A failed resource cleanup in a discarded case was lost, and `maxExamples` counted discarded cases,
  which `check` does not.

All are fixed, each with a test. The final comparison repeats every method on every probe with the
fixed version, at seeds not used before, 300 to 399. The predictions stay as they are. Only the final
run is reported above.
