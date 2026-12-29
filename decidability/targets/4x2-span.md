# (4, 2): deciding by bounding space (2026-12-28)

The span lane. Every (4, 2) family so far bounds time (a rank that falls at
each step outside a closed set, or a measure on visits). For a counter that
halts, such a rank has to count the remaining time, exponential in the
digits. This lane bounds space instead: certify that the head stays within a
constant distance of the cells the input was given on, then decide by
simulating with cycle detection, under fuel computed from the input's length
(as `Utmost/Margin.lean` does, and as Yokoyama's reversible (4, 2) does with a
potential that never rises).

Targets: the two N counters the counters lane left,
`---1LB_0LC0RA_0RD1LA_1LC1RD` and `---1LB_1LC0RA_0RD0LA_1LA1RD`
(`4x2-counters.md` section 3), then a survey of the 136 holes for bounded
span.

Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/span/`.

Marks: [ran] measured, [hand] by inspection or argument, [read] read in a
source, [lean] in Lean, [open], [dead].

## Collatz watch

(none met yet)

## Log

### 1. The span is not constant: it grows by half the input [ran]

`exspan.c` (scratch): every word of length L <= 13, every head cell, every
start state, 20,000,000 steps. Every run halts, on both machines. The head
never goes more than 2 cells right of the input, but on the left it goes
`L/2 + 2` cells beyond (first machine; `(L + 3)/2` on the second):

| L | 3 | 5 | 7 | 9 | 11 | 13 |
|---|---|---|---|---|---|---|
| `---1LB_0LC0RA_0RD1LA_1LC1RD` left | 4 | 5 | 6 | 7 | 8 | 9 |
| `---1LB_1LC0RA_0RD0LA_1LA1RD` left | 3 | 4 | 5 | 6 | 7 | 8 |
| longest run (first machine) | 62 | 139 | 296 | 613 | 1250 | 2527 |

The worst inputs are `A:[1](01)^k`: a counter whose digits grow to the left
by one cell at each overflow while one `10` of fuel on the right is used up
(`tr.py ... ext`: the left end moves at t = 11, 28, 65, 142, 299, 616, the
right reach by 2 at t = 7, 19, 51, 123, 275, 587). The random words of
`cntspan.py` (300 each) never met these, hence "4 left, 2 right" in
`4x2-counters.md`. So no family that bounds the margins by a constant
(`Margin`, `Typed`, a regular closed set on a tape marked inside/outside) can
take these two: the left margin holds unboundedly many words. What is
bounded is the tape's length, linearly in the input: a potential, not a
margin.

How the first machine counts [hand]: D sweeps right over 1s and turns the
first 0 into 1 (`D0 -> 1LC`); C then goes left in strides of 3 cells (`C1
1LA, A1 1LB, B1 0RA, A1 1LB, B0 0LC`): on a 1 with a 1 to its left it sets
the cell two to the left to 0 and lands three to the left; on a 0 it turns
(`C0 -> 0RD`) into the next sweep; with a 0 (blank) to its left, A halts.
Digits are 3-cell blocks aligned to the cell D converted, so an overflow
into the fuel shifts the alignment by 2 and the leftmost block reaches one
cell further; whether it halts is the run of 1s left of C, mod 3.

### 2. An additive potential exists, non-increasing from every configuration [ran]

The shape of Yokoyama's, without his ghost automata: side automata reading
each half-tape from its far end toward the head; a weight `w(a, x) >= 1` for
a cell `x` whose far side is in state `a`, `0` only for a blank with
nothing beyond it; a term `g` of the class (left state, machine state, head
symbol, right state); `Phi = sum of left weights + sum of right weights +
g`. Then `Phi >= ` (length of the tape between its outermost nonblank cells
and the head) `- max |g|`, and if `Phi` never rises, the run lives in
finitely many configurations up to translation, a number computable from
`Phi` at the start.

`spanlp.py`, `spanlp2.py` (scratch): an LP over the weights and `g`, one
inequality per class transition (every one is realised by real
configurations, so the LP is exact for the shape), slack minimised.
- Far-end windows of the last K cells, K = 1 to 6: infeasible on both. The
  slack sits on the steps into the blank beyond either end (`D1 -> 1RD` onto
  the right blank, `B0 -> 0LC` onto the left blank).
- Windows with the run of 1s mod 3 (`w1 r3`: the last cell read and the
  current run of 1s mod 3; 5 states a side): **feasible on both**, as are
  `w2 r3`, `w3 r3`, `w2 r3 c2`. `r3` alone, `w1 r2`, `w2 r2`, `w2 c3`, or
  `r3` on one side and `w1` on the other: infeasible.

The mod 3 is the stride of C: the run of 1s left of C, mod 3, says whether
the stride ends in a halt, a turn or one more cell of tape.

### 3. The family in Lean: `Utmost/Span.lean`, and `SpanBatch` [lean]

`lean/Utmost/Span.lean` (additive, beside `Margin.lean`; imports `Mitm`,
`Blanks`, `Pigeonhole`): a `Mitm` for the side automata and a closed set
`N` (empty in practice so far), a `Pot` (`wL`, `wR`, `g`), and `check`:
`Mitm.check`, `shapeB` (a blank in state 0 weighs 0, every other cell at
least 1, and state 0 is the blank half-tape exactly), and `checkRight`,
`checkLeft` (no rise at a step between unmarked classes). `step_le` is one
step; `length_trim_le_phiL/R` that the weight bounds a half-tape with its
far blanks cut (`trim`); `code`, `code_lt`, `code_inj` count tapes up to
those blanks; `not_halts_of_repeat` is that a run meeting two tapes the
machine cannot tell apart never halts. `decide` runs the machine for
`fuel m n E = m · n · (n+1)^(2E)` steps, `E` the value at the start, and
`machineDecidedBy : check A P M = true → MachineDecidedBy M (decide A P M)`.
The decider is computable; the bound is astronomical and never run.

`decidability/docket4x2/spancert.py` (`--search`, `--emit`, `--check`): the
MILP search (scipy's HiGHS), the exact check in Python, a simulation check
(2,000 random configurations, the value never rises and bounds the trimmed
halves), and the emitter. Certificates `../data/4x2-span-certs.txt`, TSV
`../data/4x2-span-proved.tsv`, Lake target `SpanBatch`. On the two counters:
both `w1,r3` (5 states a side, weights 1 to 3, class numbers 0 to 7), 17
jobs, 2.9 s wall, 660 MB peak, `#print axioms` on each `decided`:
`[propext, Quot.sound]`.

The coordinator's news at this point: the defects lane ranked both counters
(`DefectBatch`, refinement patterns that see whether the last two zeros on a
side are aligned mod 3). So `SpanBatch` closes nothing new; the two stay as
the family's test cases. Both routes found the same fact, the alignment of
the 3-cell strides, one as a time rank and one as a space bound.

### 4. The survey: almost no hole has bounded span [ran]

`../data/4x2-span-survey.tsv` (all 136 of `4x2-holes-left.tsv` at
`f8330fe`; `spansurvey.c` in the scratchpad: for L = 4, 6, 8, 10 every
word, head cell and start state, 100,000 steps; then `spanmax.c` and
`openex.py` on the few left, to 2,000,000 steps). A potential with an empty
`N` needs every run of the machine to stay in space linear in its input, so
the first question is which holes have no run that grows for ever.

| kind | holes | what their runs do |
|---|---|---|
| esc | 126 | some run from a word of at most 10 cells goes 200 cells past it (translated cyclers, bouncers, growers) |
| grows | 1 | `1LB---_0RC0LD_0RD1RC_1LA0LB`: from the blank tape a binary counter that grows for ever, a cell per doubling of time |
| bounce | 1 | `0LB---_1RC0LC_0RD0RA_1LA1RB`: from the blank tape a two-sided bouncer (325 cells at 300,000 steps) |
| sup | 2 | every run halts, but the farthest goes past the word superlinearly (`---0LB_1LC1RB_0LD1RD_1LA0RB` 5, 9, 9, 17; `---1LB_1LA0LC_1LA0RD_1RC1RD` 6, 10, 16, 30, and it escapes at L = 12) |
| lin | 4 | every run halts within linear space |
| span | 2 | the two counters, `SpanBatch` |

A potential's start value is linear in the input (`phiL` at most the
largest weight times the length), so `sup` is out of this family's reach
by its shape, and `esc`, `grows`, `bounce` need a closed set `N` holding
every configuration that grows for ever. So the family with an empty `N`
has six candidates in all, and the four `lin`:

- `---0LB_1LC1LB_1RD0RA_1LB0RC` (N): span about `L + 1`, longest halt 425
  steps at L = 10.
- `---1LB_0LC0LB_1LA0RD_1RC1RD` (AT): the docket's CounterC, span `L/2 + 3`,
  halts in 186 at L = 10. It builds a structure to the right of its input
  (`x 0 1^k 1 [0] -> [x] 0^(k+1) 1 1` at the frontier lengthens the tape),
  not a counter on fuel, so no conserved charge shows by eye.
- `---1LB_1RC0LD_1LD0RB_0LA0LC` (N): span `L + 1`, halts in 179; the slack
  sits on `B0 -> 1RC` onto the right blank, then `C0 -> 1LD`, which grow
  the tape by 2.
- `0LB---_1LC1LB_1RD0RD_1LA1RC` (N): span 14 whatever L, halts within 663.
  From `D:[1]1` it builds about 20 cells (`1111...`, `10101...`) before
  halting at step 297: a transient of fixed size that the class's number
  would have to count down.

On these four the LP is infeasible over every shape tried, 25 in all:
windows `w1` to `w6`, runs of 1s or 0s mod 2, 3, 4, 6 or capped at 3 to
16, counts mod 2 to 6, and products of them (least total slack 2 to 6).
None of the four is an exponential halter: their halting times are a few
hundred steps at L = 10, so the reason a rank does not take them is not a
count of the remaining time, and nor is it here. Halters that are slow and
use little space are what this family is for, and among the 136 only the
two counters have that profile: of the 126 `esc` holes, the halting runs
whose time grows fast grow in space about as fast (`---0LB_1LC0LC_1RD0LA_1RB0RB`
t 115, 329, 3,236, 30,173 with x 8, 17, 60, 193).

Two more tries on the four, both dead [ran, dead]:
- Larger far-end automata (`w6`, `w4,r3`, `w4,r2,z2`, `w3,b5,y3`,
  `w3,r6,c2`; up to 65 states a side, LP only): `---0LB_1LC1LB_1RD0RA_1LB0RC`
  least slack 6 (116 s for the five); the run on the other three was
  stopped after several minutes on the second.
- A ghost of position mod P (`spanlp3.py`): a cell's weight also depends on
  its absolute position mod P and a class's number on the head's, which is
  Yokoyama's ghost for a cyclic group. P = 2 and 3 over `w2`, `w1,r2`,
  `w2,r2,z2`, on the four and on the first counter: every slack is exactly P
  times the slack without the ghost, so it adds nothing. On the counter that
  fits: the mod 3 it needs is the run of 1s on the tape, not where the cells
  are.

### 5. Where the lane stops, and what a wider family would need [hand]

Closed here: `Utmost/Span.lean` and `SpanBatch` (the two counters, which the
defects lane's `DefectBatch` also ranks). Open: the four `lin` holes, with
no potential over any automaton shape tried. A family that bounds space is
not the tool for most holes as they stand: 128 of 136 have a run that grows
for ever, which an empty `N` cannot hold.

What a wider family would take, cheapest first:

1. **A closed set `N`.** Already in the module (`Span.check` skips steps
   into or out of a marked class, and `machineDecidedBy` uses
   `Mitm.not_halts_of_check`); only the search is missing. It would start
   from a closed set the rank tool learns (`utmost rank` does not write one
   out when the rank fails) and solve the LP over its automata, refined by
   the features above. Where it would beat a rank: halting runs slow and
   narrow, and bounded cyclers outside `N`, which a rank cannot have. The
   survey finds no `esc` hole whose halting runs are slow and narrow (their
   time and space grow together), so I don't expect much from it.
2. **A matrix potential.** A weak level of `Utmost/Rank.lean` (`weak` at
   every transition, `strict` nowhere) with a domination check: coordinate
   1 of the half-tape vectors counts the cells off the blank state (entries
   `aL a x 0 1 >= 1` and `aL a x 1 1 >= 1` off `(0, 0)`, the same on the
   right) and the class matrices have `w 1 0 >= 1`, `w 0 1 >= 1`; then the
   value is at least the trimmed length and the rest of `Span.lean` goes
   through unchanged. A vector can carry head-side context (the run of 1s
   next to the head), which an additive potential cannot, and its value can
   be exponential in the input, so it could also take the two `sup` holes.
   The search is bilinear in general; with the automaton matrices fixed it
   is an LP in the class matrices, or a SAT search beside the rank's.
3. **Yokoyama's ghosts in full** (`Ghost.lean`, `Annot.lean` in
   `yokoyama-lab/small-machine-zoo`): a head-side automaton whose start
   state is guessed and carried along the run, with dead and immortal node
   sets. The permutation case is the position ghost above, which added
   nothing; the general case needs the dead set in Lean, and its use here is
   untested.
