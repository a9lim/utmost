# (4, 2): an Extent family whose induction is on the word's value (2026-12-28)

One of about ten parallel lanes. The slice: the counter-like T/AT sides where
`Extent`'s `ext * B + pot` is the wrong measure (`4x2-twoseg.md` §6–7,
`4x2-content.md` §4–6, `4x2-bounce.md` §7). A counter's visits grow the word
but move its value toward the carry that ends them, so the idea is a measure
on the word's value (a weighted automaton's value of the touched region, a
value in the side's numeration, or (value, extent) lexicographic), checked
along abstract call edges as Extent checks its measure now.

Targets: the two-segment lane's ten sides (`docket4x2/twoseg/ten.txt`), the
content lane's M2 to M7 (M1 is the nested lane's), and the binary-counter
bouncer `1LB---_0RC0LD_0RD1RC_1LA0LB`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead]. Probes in `../docket4x2/value/`.

## Where it stands

No side closed, no Lean module, no batch. Value can't lead a measure (it
reads extent first); weights can lead one on the real calls of six sides
with per-state offsets, but the table's per-key bounds pump, and an integer
program over ExtentLex's whole V' check (`value/lpv.py`) shows that no
weights, even with a free potential per key, pass on any of the 18 targets
at K <= 5 on the tail DFA or its product with the near cell (section 6).
What's missing is a joint bound on consecutive sub-visits (section 7).

## Collatz watch

Nothing Collatz-like on any of the 18 sides: each is a counter, a counter
loop or a translated cycler in the probes here.

## Log

### 1. Binary value is extent first [hand]

Read near end least significant, `val(x :: v) = x + 2 val(v)`, a trimmed word
of extent `e` has value in `[2^(e-1), 2^e)`. So comparing values is comparing
extents and then the words from the far end: a value measure *is* an extent
measure with a far-end lexicographic tie-break. The same goes for the rank in
any numeration ordered by value (the rank in `S`, the no-`00` words, is an
order-preserving map of the binary value), so "a value in the side's own
numeration" orders words exactly as binary value does. A child that is longer
than its parent can't be paid by any of these orders.

What value changes is the *bounds*: a carry `1^k -> 0^k 1` grows the extent
by 1 but the value by 1. With outcomes carrying additive value bounds
(`val(out) <= val(in) + d`), a later sub-visit of a visit on `x :: v` is on a
word of value at most `val(v) + D` (`D` the sum of the earlier sub-visits'
`d`), against the parent's `x + 2 val(v)`. So the check is `D < x + val(v)`,
and since `val(v) >= 2^(K-1)` for any key with a nonblank class past `K - 1`
cells, it passes for any bounded `D` once `K` is big enough: growth by carries
costs nothing. The outcome's own bound composes as `d = x' - x + 2D` (the
successor's `B(1v) = 0 B(v)`: `-1 + 2*1 = 1`, consistent). What it can't pay
is growth that isn't a carry: fresh nonzero cells written past the far end
multiply the value.

### 2. The probe [ran]

`value/cg.py`: the real call graph by memoized recursion on the cell process
(the visit on the blank word simulated, a call cycle or more than 64
sub-visits in one cell process unresolved). `value/meas.py SPEC SIDE N MEAS`:
the fewest edges a measure misses over every assignment of strata to the
left-entered states. About 0.1 s for a side at 14 cells.

At 13 cells, with the side's tail DFA (`catd/dfas.tsv`, every word where it
has none), the fewest edges on which the value does not fall, best strata:

| side | edges | value misses | example (far end first) |
|---|---|---|---|
| `0LA0LB_1RB0RC_0RD---_1LA1RA` R | 19,614 | 50 | `B:100 #1 -> C:1000` |
| `---0LB_0LC1LC_1RD0LA_1RC0RD` L | 923 | 1 | `B:110111110111 #1 -> A:1111111011111` |
| `---1LB_1RC1LD_1RD0RB_0LA0LB` L | 2,183 | 24 | |
| `---1LB_0RC1RD_1RB1RC_1LA0LD` R | 16,520 | 25 | |
| `---0LB_1LB0LC_1LA0RD_1RD1RC` R | 5,280 | 7 | |
| `---1LB_1RC0LB_0RB0LD_1LA1LD` L | 3,366 | 35 | |
| `1LA0RB_1LC1RA_0LD---_0LA0LC` R | 9,894 | 25 | |
| `1LA0LB_0LC---_0RA1RD_1LD0RC` R | 14,309 | 10 | |
| `1LA0RB_1LC1RA_0LD---_0RA0LC` R | 10,277 | 38 | |
| `1LA0RB_1LC1RA_0LD---_1LA0LC` R | 9,362 | 46 | |
| M2 `---1LB_0RC1RD_1RB0LC_1LA0LD` R | 13,977 | 4 | `B:100100000000 #1 -> C:100100100011` |
| M3 `---1LB_1RC0LD_0RB1RC_1LA0LB` L | 2,389 | 21 | |
| M4 `0LA1LB_1RC0LA_1RB0RD_0RB---` L | 4,733 | 32 | |
| M5 `---0LB_1RC0LD_1RB0RB_0LA1LB` L | 2,315 | 8 | |
| M6 `---1LB_1LA0LC_1RD0LC_0RC0LA` L | 3,080 | 26 | |
| M7 `---1LB_1LA1RC_1RD0LC_0RC0LA` L | 2,452 | 11 | |
| bouncer `1LB---_0RC0LD_0RD1RC_1LA0LB` L | 19,081 | 68 | `A:10 #1 -> B:110` |
| bouncer R | 7,168 | 0 | |

On side 1 every miss is a child on a word longer than its parent, after a
first sub-visit that grew the tail by 2 (`B` on `0^k 1`, near end first,
rewrites it to an alternating fill one cell past the parent), onto a word
whose near end is `000` or `01000`, where the child's visit is two or three
steps. So there the measure that works on the real calls is Extent's own
(`ext * B + pot` of the K-key, growth-induction §2 finds one); the value has
nothing to add, and the failure is the table's, as the two-segment lane
found.

The bouncer's R side is different in kind: cell processes make up to 33
sub-visits at 13 cells (a top cell calling `C`, the increment of a counter in
two-cell digits `00`/`11`, until it overflows). Every child is shorter than
its parent, so the measure is fine; what Extent can't do there is end the
cell process read through the table (`procOK`), since its sub-visits repeat
keys. That loop ends because the value of the word below rises at every
round while its extent stays put.

### 3. Value bounds don't stay bounded [ran]

`value/dval.py`: the range of `val(out) - val(in)` over visits that come back,
by state and word length. On every target the top of the range doubles with
each cell (side 2's `A`: 50, 402, 3218, 25746 at 4, 7, 10, 13 cells; the
bouncer's `C`: 3 .. 20477 at 13). The only bounded states are the one-step
toggles (`D` on M2 and the bouncer, -1..1). What blows it up is the visit that
reaches the far end and writes fresh cells past it, which multiplies the
value; a carry is the exception, not the rule. So outcomes with additive value
bounds can't close a table on any of these sides, and since the outcome bound
composes as `x' - x + 2D` it would pump faster than growth does.

### 4. Survey of the 103 holes [ran]

`value/survey.py 11` (every word a tail, 2.6 s for all 206 sides,
`value/survey11.tsv`): per side the most sub-visits one cell process makes and
the fewest real edges on which the value, or the extent alone, does not fall
with the best strata. Two kinds of signal:

- **Counter loops** (sub-visits per cell process growing like `2^(n/2)`): only
  the bouncer's R side (3, 5, 9, 17, 33, 63 at 4 to 14 cells) and
  `0LA1LB_0RC1RB_1LA0RD_0RB---` R (group A; 2, 2, 4, 10, 8, 16). On the
  bouncer this is a top cell calling the two-cell-digit increment `C` until
  it carries into a lone `1` sentinel at the far end. The run from blank
  never comes back left past the start ("0 (1)^(2k) [0] growing right"), so
  the visit-side certificate for the whole bouncer has to be its L side,
  which has 68 value misses; the loops are on the wrong side to matter.
- **Value falls where the extent doesn't**, at 11 cells: side 2 (0 against
  2), `---0LB_1RB0RC_1LD1RC_0LB0LA` L and R (0 against 9 and 18),
  `---0LB_1RC1LC_0RD0LD_1LA1RD` R (0 / 8), M2 (0 / 4),
  `0LB---_1LC0RD_1RB0LD_1RB0RA` L (0 / 8), `1LB---_0RC0LD_1RB1RA_0LB0LC` R
  (0 / 3). All of these miss by 13 to 16 cells (side 2: 1 at 13; M2: 4).

### 5. Weight-first measures on the real calls: six sides fit [ran]

If value can't pay for a longer child, a measure that isn't extent first has
to. The family Extent already has is a weight first (`wv`, `ExtentLex`):
`mu(w) = sum of per-cell weights`, then `ext * B + pot`. `value/lpw.py` asks an
LP for k-gram weights (a cell's weight from it and the next k-1 cells deeper,
the far end padded with blanks; per-state constants allowed) such that every
real edge has `mu(child) <= mu(parent)`, strictly unless the child's word is
shorter, with every assignment of strata tried.

| side | fits on the real calls |
|---|---|
| side 1 `0LA0LB_1RB0RC_0RD---_1LA1RA` R | 3-grams at 13 cells (not 2-grams at 12) |
| side 2 `---0LB_0LC1LC_1RD0LA_1RC0RD` L | 2-grams to 14, not 16; 3-grams at 13 |
| side 3 `---1LB_1RC1LD_1RD0RB_0LA0LB` L | `ones` (1-grams) to 16 cells, all states in one stratum |
| side 4 `---1LB_0RC1RD_1RB1RC_1LA0LD` R | 2-grams to 16 (`00:3 01:5 11:4` at 16) |
| side 8 `1LA0LB_0LC---_0RA1RD_1LD0RC` R | 2-grams to 14, not 16; 3-grams at 13 |
| M2 `---1LB_0RC1RD_1RB0LC_1LA0LD` R | 2-grams to 16 (`00:2 01:2 11:3`, about `#0 + 1.5 #11`) |

No k <= 3 weight fits sides 5, 6, 7, 9, 10, M3 to M7 or the bouncer's L side
at 12 to 13 cells.

Side 3 is the cleanest: `(ones, ext)` falls on all 9,621 real edges to 16
cells, and the real change in the number of 1s by state, top cell and return
state is bounded above by +1 and stable from 8 to 16 cells (`A1>B 0`,
`A1>D 0`, `B0>C +1`, `B1>B 0`, `B1>C +1`, `B1>D 0`, `D0>C +1`, `D1>C 0`,
`D1>D +1`). Its visits restart: a sub-visit that comes back in `B` or `D`
continues as a fresh visit from that state on the same cell
(`c_y(B, w) = B(y w)`, `c_y(D, w) = D(y w)`), and `B` on exactly `11` is a
translated cycler going deeper.

But `lexcert` (ExtentLex) with these weights over the tail DFA, or the tail
DFA times the nearest one or two cells of the rest (`value/gramw.py`), fails
on all three of side 3, side 4 and M2 at K = 3 and 5, sim 0 and K: "the
weight may rise on a cycle". The table's weight bounds pump exactly as
growth bounds do (`value/lexpump.py`: with the clip lifted, 20 outcomes of
side 3 rise without end, `A:11|1 -> B:010|1` among them, though `A`'s real
change is at most 0). The cause is the same one: a later sub-visit's bound is
the worst case over its abstract word. On side 3, `B(1u)` reads `D(u)`
coming back `D` with +1 and then `B` on what `D` left coming back `C` with
+1, which sums to +2 against a real bound of 0 for `B1>D`; over every tail to
15 cells, when `D` comes back `D` with +1, `B` on its output never comes back
`C` with more than -2 (`value/` scratch, the joint table). Bounds by state
pair (no table) are coarser than per-key ones and fail on the same sum.

### 6. Weights by integer program over the table (`value/lpv.py`) [ran]

With K and the classes fixed, the table's outcomes do not depend on the
weights; the bounds, the edges' signs and the second stratum do, and all of
it is linear once the choices (an edge's weight falls, or it is kept and
the second stratum or `ext * B + pot` pays) are binaries. `value/lpv.py`
writes ExtentLex's whole V' check as a MILP: integer weights `0..6` per
(class, symbol); a bound per table outcome at least every derivation
(`hw + sum of sub-visit bounds + cut`, blank keys exact); per node of each
key's cell process the weight of the word below against the key's; per
same-component call edge a binary for "falls" and one for "second stratum
falls", with big-M rows for `ext * B + pot`. A feasible point is a
post-fixpoint, so lexcert's least fixpoint is no larger and passes; an
infeasible one means no weights on those classes pass V' at that K (the
walk is not in the program, lexcert rechecks it). On the 14 DFA3 rows of
`4x2-lex-pass.tsv` it finds weights on every one and lexcert passes them
(a first version had self-loop rows collapse, `{psi_k: 1, psi_k: -1}`).

Run over the 18 target sides (`value/lpv-run1.tsv`): DFA3 and the side's
tail DFA, K = 3 and 5, sim 0 and K, integer weights 0..6. Every run is
infeasible, except where the table itself fails first (side 3 at K = 3 on
its tail DFA, and the bouncer's R side everywhere: "visit cell graph has a
cycle", the counter loop of section 4). So no weight on those classes passes
ExtentLex's V' at K = 3 or 5 on any target.

Two relaxations, to see what blocks it:

- **A per-state offset is what the real-edge fits of section 5 lean on.**
  `lpw.py` with the offsets `c_q` pinned to 0 (`NOC=1`): side 3 (1-grams,
  14 cells), side 4 (2-grams, 14), side 1 and side 2 (3-grams, 12) have no
  fit at all; only M2 (`00:1 01:1 11:1`, which is the length, with strata
  `B1 C1 D0`) and side 8 still fit. ExtentLex has strata but no offset inside
  a stratum, so four of the six real-edge fits are out of its reach before
  any pumping.
- **Offsets per key and real weights don't rescue the table.** `lpv.py`
  with `OFF=k` (an arbitrary constant per full key added to the weight, a
  potential at the weight level) and `WCONT=1` (real weights, any scale):
  still infeasible on side 3 (K = 5, tail DFA) and M2 (K = 3 and 5). With
  the edges' rows given slack, M2's least-slack point puts all the weight on
  the far end's `1` and misses one edge by 1 (`B` on `010|1` through `C`
  coming back `C` with no growth into `B` on `000|1`), so the program is
  short of a whole unit, not an epsilon. The weight bounds alone (no measure
  rows) are finite for some nonzero weights on both, so it is the call
  cycles, not the bounds by themselves, that no weight pays for.

The relaxed program over all 18 targets (`value/lpv-run2.tsv`: `OFF=k`,
`WCONT=1`, the tail DFA and the tail DFA times the near cell of the rest,
K = 3 and 5, sim K): all 72 runs infeasible or stopped by the table. So on
these classes no weight-first measure passes V', even one with a free
potential per key at the weight level. [dead] for weight-first ExtentLex on
these sides at K <= 5.

### 7. Where this leaves the value idea [hand]

- **Value can't be the first component.** Any numeration whose order is by
  value reads extent first (section 1), and every target has edges into a
  longer child.
- **Weights can be first on real calls, with per-state offsets**, for six
  sides (section 5); on the other twelve, no k <= 3 weight fits even the
  real calls.
- **The abstraction loses the fit.** The table's per-key bounds are worst
  cases over a class, a later sub-visit's bound doesn't see what the earlier
  one left, and the sum pumps (section 5, side 3's joint table). Section 6
  shows this is not a matter of finding the weights: on the tail DFA and
  its product with the near cell, at K = 3 and 5, no weights and no per-key
  potential pass.
- **What would be needed** is a bound on consecutive sub-visits jointly: a
  table entry for the pair "first sub-visit's outcome, then the second
  one's", or classes refined by a sub-visit's outcome so that its output's
  class already bounds the next. Side 3 is the test case: when `D` comes back
  `D` with one more 1, `B` on its output comes back `C` with at least one 1
  fewer on every tail to 15 cells (section 5), and that is exactly the
  correlation a refined class would have to carry. Not built.
- **The bouncer** stays as section 4 has it: its R side is the counter loop
  (the table fails on a visit cell-graph cycle at every K and class tried),
  and the whole machine needs the L side, where value misses 68 edges at 13
  cells.
