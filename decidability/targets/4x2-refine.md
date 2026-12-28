# (4, 2): refining the walk's abstraction where A fails (2026-12-28)

The 248 sides of `../data/4x2-afail-holes.tsv`: the tail set is finite and V
passes, and only the walk check A fails (the abstract walk over K-prefix
words has a cycle outside the glider). The lead: look at what the spurious
cycles rest on, then refine the abstraction where it fails rather than
guess a measure (`4x2-blocks.md` sections 5 and "Where this leaves the
holes"; `4x2-extent.md` sections 6-10).

Scratch (probes) is in the session scratchpad, `lane-refine/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

### 1. What the cycles rest on, by hand [ran, hand]

`probe.py` (walkref's K = 7 abstract walk with translated cyclers, its
strongly connected parts outside the glider) and `look1.py` (2,000 real
walks from random words, each abstracted to K-prefix nodes: which abstract
edges of a cycle some real step takes) on four sides:

- `---0LB_0LC0RC_1RD1LD_1RB1LA` R (mirrored `---0RB_0RC0LC_1LD1RD_1LB1RA`):
  the cycle is `D:1001100` to itself, and the self-loop is real. From `D`
  on `(1001)^k (101)^j Z` each step of the walk turns one `101` below the
  run into another `1001` on it (the visit runs down the run and shifts
  its phase), `j` steps, then it halts. So the walk is unbounded, and no
  partition alone (without a ranking) can make A pass.
- `---0LB_0LC0RD_1LA1RC_1RB1RD` L: `B:1010101 -> D:0101010 -> B:...`, all
  edges real: `B: (10)^k 11 Z -> D -> B: (10)^(k+2) Z`. The same shape:
  a top run that grows by eating the word below it a bounded chunk a round.
- `---0LB_0LC1LB_0RD1LA_1RC0LD` R: `C:0010010` to itself, real: the run
  `(001)^k` on top grows over what is below.
- `---0LB_1LC0LC_1LA0RD_1RD1RC` L: `C:1011011` to itself is real with the
  word unchanged, `C:10110111 -> C:10110111`: a glider on an exact word
  of 8 cells, which the K-prefix node also holds halting words for. The
  other cycles there (`C:1010101`, `C:1101010`) no real walk takes.

Real walk lengths (`wlen2.py`: 150 walks a length from random words of 8,
16, 32 and 64 cells, half of them with a periodic run planted on top):
117 of the 248 sides look bounded (96 of them with walks that run on, the
glider), 131 grow with the word (49 roughly linearly). Sampling
underestimates this: the first machine above samples as bounded at 5 to 9
steps, yet `(1001)^k (101)^j` takes `j` steps. So the shape the blocks
lane found in the ranked walk is the common one here too: a periodic run
on top that grows by eating the word below, and what has to fall is the
part below the run.

### 2. The first pass: run classes and a window measure [ran]

The extent family already has the carrier: abstract words `(p, l)` with
`l` the class of the rest under any reverse DFA, and a ranked walk whose
measure is `sum of wt[class below][cell]` over the rest. Two pieces make
it fit the shape above:

- **Run classes.** A top-down classifier of the rest: strip the copies of
  a block `b` from its top, then record the next `K2` cells (`rdfa.py`
  `periodic_window`). Any top-down classifier turns into a reverse DFA by
  the function construction (the class of `u` is the map from classifier
  states `s` to the class `u` ends in from `s`, plus a nonblank flag; then
  Moore-minimized), since reversal keeps a language regular. The fixpoint
  of the table then does the work of shift rules: a visit down the run is
  the recursion through keys `(q, ([], l))` with `l` a run class.
- **A window measure.** A cell weighs 1 if, with the `|b| - 1` cells below
  it, it is not a window of `b`'s period, else 0 (a product with
  `topwin(|b| - 1)` makes the class below know those cells). The run
  weighs nothing inside, and what lies below it weighs about one per cell
  that breaks the period, so eating it lowers the measure. The 1s, 0s and
  extent measures all rise or stay level on the first machine (`101` out,
  `1001` in).

`---0LB_0LC0RC_1RD1LD_1RB1LA` R passes `extcert.py`'s whole check (V'
with strata, W, ranked A) at K = 4 with `b = 1001`, `K2 = 3` (43 classes),
and at K = 5 with `K2 = 2` (22 classes), in 0.2 s.

`docket4x2/runcert.py` carries this: the reverse-DFA construction, run
classes, the two weights, the candidate blocks (the periods of the
prefixes on the walk family's failing cycle, `cycle_blocks`), the search
(each rotation of each block, `K2` 2 and 3, both weights, K 3 to 5, every
class a tail, strata on) and an emitter to `Generated/ExtentRun/`. Rows of
its pass list are extcert.py's, so `extcert.lean_entry` writes them as they
are, and `Extent.decided` needs no new Lean. [lean] The first two sides
(`---0LB_0LC0RC_1RD1LD_1RB1LA` R at K = 5, 22 classes;
`---0LB_0LC0RD_1LA1RC_1RB1RD` L at K = 3, 9 classes) pass `lake env lean`
on a scratch module in 45 s, and `#print axioms` of both `_decided`
theorems gives `propext` and `Quot.sound`.

On a sample of 42 of the 248 (every sixth), the search takes 8: blocks
`01`, `0011`, `001`, `0001`, `10` and `1`. What the misses look like:
27 of the 34 fail A (the walk has a ranked cycle that does not lose
weight, or a step on one with no bound), 7 fail V' (a call cycle without
descent; all on sides whose walk-family tails are not just the blank word,
so that every class being a tail asks V' for more than the walk family's
finite list did).

### 3. The sweep and the first batch: 35 sides [ran, kernel]

`runcert.py`'s search over all 248 sides (10 processes on the Mac, about
45 CPU-minutes; two sides, `1LA0RB_1LC1RA_0LD---_?LA0LC` L, were still
running at the end and are left for later): **35 pass**. Blocks `01` (12),
`001` (8), `0001` (4), `1` (3), `0`, `10` (2 each), `0011`, `011`,
`1011`, `1001`; weights `win` 30, `per` 5; K = 3 for 29 of them, 4 and 5
for three each; 5 to 49 classes. The misses, by the verdict most of their
tries met: 113 an unbounded step on a ranked cycle, 52 a ranked cycle that
does not lose weight, 36 V' (24 call cycles without descent, 12 a
sub-visit after unbounded growth), 3 with no periodic prefix on the
walk family's cycle to take a block from.

`../data/4x2-run-pass.tsv` holds the 35 rows. `python3
decidability/docket4x2/runcert.py --emit decidability/data/4x2-run-pass.tsv
lean` writes 15 parts (4 MB, at most 300 KB of certificates a part), and
`cd lean && lake build ExtentRunBatch` checks them: **all 35 pass**, 56 s
wall, 280 CPU-s, the costliest part 55 s (the 22-class certificate at
K = 5). `#print axioms` on all 35 `_decided` theorems: `propext` and
`Quot.sound`.

### 4. What the misses rest on: the bounds, not the measure [ran]

Probes on the misses (scratch: `rankdiag.py`, `emp2.py`, `dnone.py`,
`exact1.py`, `bptrace.py`):

- **Real steps rank.** `emp2.py` maps sampled real walks (3,000 a side,
  half with a planted run) to the extent family's full nodes under a run
  class and takes each edge's largest exact change of the window weight:
  on `---0LB_0LC1LB_0RD1LA_1RC0LD` R (block `001`, K = 4) and
  `---0LB_0LC1LC_1RD0LA_1RC0RD` R the real graph has no cycle that fails
  to lose weight, while the abstract walk fails with an unbounded step.
- **The table's bounds diverge where the real ones do not.** On the first
  of these, the key `C:([], 10)` has 20 of its 36 outcomes with no bound;
  every word of class 10 up to 16 cells, simulated, changes the weight by
  at most 0. So the failure is in the bound inference, not in the measure
  or in what the real walk does.
- **Why.** The bounds follow the cell process, and C on 0 makes two
  sub-visits, the second on the word the first leaves, which the table
  knows only by its class. Down a run the recursion runs through the same
  keys (`C:|10 -> D:|13 -> C:|10`), and the largest gain is taken level by
  level over outcomes no single word combines. A potential on the classes
  cannot fix that: it shifts every derivation between the same two classes
  by the same amount (`wt'[l][x] = wt[l][x] + phi(dfa[l][x]) - phi(l)`
  telescopes along any path of the cell process), so a positive cycle of
  derivations stays positive.
- **Measures tried on top, none takes more.** On 40 misses: a cell weighs
  1 if it breaks every period up to 2, 3 or 4 (`var2.py`): 0. Grids of
  `a * win + b * 1s + c * 0s + d * per`, coefficients 0 to 2, on the first
  side above: 0. Phase-free run classes (any rotation of the block) and
  chains of two blocks, counts mod 1 or 2 (`var.py`, 19 sides): 1
  (`0LA0LB_0RC1RD_0RD---_1LA1RB` L, block `1` mod 2). Run classes times
  classes learnt from the words of real walks, labelled by visit outcomes
  (`prodx.py`, 22 sides): the same 1.

