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
