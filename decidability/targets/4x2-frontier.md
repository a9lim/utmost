# (4, 2): a potential that pays for each frontier visit (2026-12-28)

The frontier lane. Six holes on which `utmost rank SPEC --sweep --exempt
'<frontier patterns>'` ranks at once, so only the steps that lengthen the tape
block a rank (the halters lane, `4x2-halters.md` §1-3; the movers lane,
`4x2-movers.md` §4-5):

| name | machine | group | exemption that ranks |
|---|---|---|---|
| M3' | `---0LB_1RC1LD_1LA0RB_1RC1LC` | N | `B:.*10[0]`, `B:.*0[0]`, `C:.*1[0]` |
| M4' | `0LA1LB_1RC1LA_1RD0RB_1LB---` | N | `B:.*[0]` with `B:[0].*` |
| M5' | `0LA1LB_1RC1LA_1RD0RB_1RA---` | N | `B:.*[0]` with `B:[0].*` |
| H2 | `---1LB_0LC0LB_1LA0RD_1RC1RD` | AT | right (CounterC) |
| H5 | `---0LB_1LC1RB_0LD1RD_1LA0RB` | A | right |
| H6 | `---1LB_1LA0LC_1LA0RD_1RC1RD` | A | right |

A potential that never rises and falls at each exempt visit, put above the
exempt rank, is an ordinary rank; so the route tried first is `--refine`
patterns that let the side automata see that potential.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/frontier/`.

## Collatz watch

(none met yet)

## Log

(Coordinator, mid-lane: the A-sides lane's `--sweep` ranks 43 of the 55 A/AT
holes with a frontier exempt (`4x2-aside2.md` §6, `../data/4x2-aside-exempt.tsv`),
most with counter-like visit growth, so a `hE` method for counters is worth up to
~35 holes. Steering this lane toward the counters, H5 first.)

### 1. Blind refinement does nothing; what the six look like [ran]

Scratch tools: `sim.py`, `tr.py` (trace; `R`/`L` modes print the tape at frontier
visits), `rl.py` (run lengths at visits), `turns.py`, `bat.py` (a battery of
`--refine` patterns, 4 in parallel), `sides.py`/`autos.py` (side automata for
`UTMOST_RANK_SIDES`), `absg3.py`/`obsg.py` (positive-cycle checks of a candidate
potential over abstract or observed class graphs), `rise.c`.

- Plain `--sweep` over the learnt closed set: M3' 38 transitions left (5x3 sides,
  17 marked), M4' 11 (4x1), M5' 11 (3x1), H2 5, H5 8, H6 5 (all three 1x1, closed
  set empty: they halt from every configuration).
- Digit patterns on H5 (`(1.)*`, `(.1)*`, `(10|1)*`, `(01|1)*`, `(0|1)*`,
  `(1|01)*`, either side; 20 s): no rank. Regular-part patterns on M4'
  (`(011)*`, `(110)*`, `(101)*`, `(011)*1*`, `.*110110`, `.*011011`, products): no
  rank. [dead as blind tries]

**H5 is a binary counter with fuel** [ran, hand]. Run lengths at the right
frontier from `C:(110)^8 111[1]`, odd visits (visits come in pairs 3 steps apart,
the tape one cell longer each time):
`...1.1.3.4.6.11.17`, `...6.10.1.18`, `...5.1.12.19`, `...5.1.11.1.20`,
`...3.3.1.7.13.21`, ... A digit is a run; a `.1.` after it marks the digit set.
The counter counts up, one increment per pair of visits, the last run growing by
one each time; at overflow a new digit is made from one `110` of the fuel
`(110)*` on the left, which is used up from the right; with no fuel left the run
halts at the left end. Digit runs grow (`1,1,3,4,6,10,18,34`: `2 + 2^k`).

**M4' (`0LA1LB_..._1LB---`) is a defect carrier** [ran, hand]. The left scan
(`A0 0LA`, `A1 1LB`, `B1 1LA`) changes nothing and keeps the parity of the 1s
passed; it turns at the first 0 with an odd count (`B0`), i.e. left of the first
odd run from the right end. An odd run of 3 or more gives one cell to its left
neighbour and the scan goes on (a cascade); a lone 1 is carried by the right
sweep (`B0 1RC`, `C1 0RB`, the zigzag `B1 A0 A1`) through the even runs, which
shift one cell left, to the right end, where `B` on the blank writes `111` and
absorbs it. A sweep that meets `00` with a `1` after it halts (`D1`).
The number of odd runs strictly falls from each `B:.*[0]` visit to the next,
after the first (1,084 consecutive pairs from 3,000 random starts of up to 20
cells, no exception; on M5' 62 of 1,343 pairs fail). Its rise along a run is
bounded (at most 4 over 200,000 random starts, up to 60 cells; 6 on M5').
But "odd runs plus a class correction" has positive cycles in the class graph
over run-parity side automata (`par`, parity of the last two runs, last k runs,
with windows of 1-2 cells), abstract and observed from real runs alike: the
right sweep through a long run of 1s oscillates with a period the classes don't
resolve. utmost with those sides (`UTMOST_RANK_SIDES`): 14-53 left. [dead in that
form]

### 2. H5: the remaining-visit count is a rational function of rank 10 [ran, hand]

`vtab.c` (scratch): for every word `u` up to 20 cells, the number `V(u)` of
`B:.*[0]` visits from `B:u[0]` to the halt (all halt). Its Hankel matrix (rows
prefixes, columns suffixes, up to 10 + 10 cells) has rank 8 at 12 cells, 10 at
16 and 20 cells, 10 at every split tried: `V` is a rational series of dimension
10 over the raw tape, no side automata needed (`hankel.py`, `eig.py`). The
minimal representation is almost a DFA on the basis words `'', 1, 11, 110,
1100, 1101, 11000, 11010, 11011, 110110` with three rows that are linear
combinations (negative and half-integer coefficients); `M(01)` has eigenvalues
`±sqrt 2` (alternating words count at half speed), `M(110)` has 2. The cone of
the rows is not finitely generated by rows (every one of 33, then 59 directions
is extreme), so a nonnegative realization would need limit generators. [ran]

**The counter, exactly** [hand, checked against `V`]. Macro rules (B moving
right passes every cell but a `0` with a `0` on its left; there `x 0 [B0] ->
[D x] 0 1`; `D` moving left with a `0` on its right moves that `0` through a run
of 1s, and on a `0` writes 1 and becomes `A`; `A` on `1` writes 0 and steps left
as `B`, `A` on `0` halts). On a tape of runs with single 0s between them, the
last run is an accumulator; reading the other runs from the right, a run of
length 1 is a *marker* for the run on its left (a set digit), any other run an
unset digit. A frontier visit increments the accumulator and starts a carry left:
a set digit absorbs its marker (the run grows by 2) and the carry goes on; an
unset digit of length `a >= 2` becomes `(a-1).1` (set) and `B` runs back to the
frontier; past the leftmost digit the run halts. The fuel `(110)*` is unset
digits of length 2. For every word of up to 16 cells without `00`, ending in 1
and without a lone marker at the left end, `V(u) = 2 rem(u) + 2`, `rem` the sum
of `2^i` over unset digits `i` (LSB next to the accumulator): 32 values, all
consistent (`h5parse.py`).

**A potential that stays level through the carry** [hand, unchecked]. The
complement `rem` rises by `2^j` each time the carry clears digit `j`, so the
level has to read the mode: `Phi = sum over digits left of the head of
(1 - b_i) 2^i + [B passing right] * (same sum over digits right of the head)`.
In the carry the digits right of the head count 0 (they are set, or cleared but
counted as set); `Phi` falls by exactly 1 at the split `(a) -> (a-1).1`, where
the cleared digits start to count (`2^c - 1`) and digit `c` stops (`-2^c`).
It is level at the frontier itself, which is enough: every cycle of the class
graph through a frontier step passes through a split, so once `Phi` removes the
splits the frontier steps are on no cycle and a free level takes them. What it
needs from the side automata is the token parse (a 1-run is a marker for the run
on its left, decided from the right, so a left reader carries two hypotheses
through a block of 1-runs) and the junk cases (`00`, runs split mid-wave).

### 3. The exact potential on all configurations, and why the search does not find it [ran]

Prepending a level `Phi` to the exempt rank (weak on every class transition,
strict on the exempt ones) turns it into an ordinary rank; the exact choice is
`Phi` = frontier visits left until the halt, which is weak everywhere by
construction. `phitab.c`, `phitab2.c` (scratch) tabulate it on every
`(u, q, s, v)` with `u` up to 11 and `v` up to 6 cells or the reverse (all halt).

- H5: left Hankel rank (rows `u`, columns `(q, s, v)`) 8, 13, 17, 21, 26, 28, 28,
  29 for `u` up to 4 .. 11 cells; right rank 9, 13, 17, 19, 23, 24, 24, 24 for
  `v` up to 4 .. 11. So `Phi` looks rational of dimension about 30 a side: a
  level of that size exists over the reals, as a signed weighted automaton,
  with every inequality an equality but at the frontier.
- H2: right rank 24 from 5 cells on, but the left rank grows without a sign of
  stopping (10, 15, 20, 25, 29, 35, 43, 51): the exact count is not rational in
  the left half, so for H2 any level is a strict overestimate somewhere.

What blocks the rank format is sign: `Rank.lean` levels are natural-number
matrices, and the minimal representations have negative and fractional entries
(for the frontier-only `V` of H5, three of ten rows are signed combinations). A
nonnegative realization has to come from a cone the matrices keep that is not
spanned by reachable rows (`cone.py`: every row direction is extreme).

The SAT search over side automata built for H5's parse (`h5sides.py`: 12 left
states carrying the parity of a block of 1-runs, 7 right states reading tokens
from the right), plain and `--sweep`, shapes up to `4:2`/`3:3`, 90 s: no rank,
12 to 15 levels before it stops, 216 to 279 class transitions left. Run-length
automata (`runs2.2.1` to `runs3.2.2`, up to 52 states) the same.

**What a nonnegative `Phi` has to read, for H5** [hand]. The digit parse goes
right to left (a 1-run is the marker of the run on its left), so a reader from
the far left carries two hypotheses through a block of 1-runs: the value of the
digits so far if the block turns out even and if odd, as two coordinates; that
is an unambiguous automaton guessing the parse, with affine weights `v -> 2v +
(1 - b)` on its tokens, and nonnegative. The configurations that are not clean
counters cost more: a `00` right of the head is a one-shot frontier (B
increments there, then the run on its right merges with the accumulator and
the junk beyond becomes low digits), and the marker case of the carry makes a
transient `00`. Each of these needs its own hypothesis coordinates, so the
level grows with the junk it has to dominate.

### 4. H5: a counter level by linear programming over parse features [ran]

`lplevels.py` (the guess lane's) fixes the side weighted automata as features
and finds each level's `W` by an LP; the counter value is a feature like any
other. Scratch `h5lp5.py`: side automata that parse H5's tape into digit tokens
(left: 16 states, run of 1s in progress / separator / the parity class `0`, odd,
even `>= 2` of the 1-runs since the last longer run, a `00` at the near end, a
deep `00`; right: 12 states, accumulator, separators after the accumulator or
after a token, a pending marker, an empty run after the accumulator or a token,
the run merged into a token across an empty run, a deep `00`), and features
`Rv, E, O` on the left (the value of the digits so far, most significant first,
`v -> 2v + (1 - b)`, under the two hypotheses for the pending block of 1-runs),
`p = 2^tokens, rr` (unset tokens' weight, least significant first) on the
right, and one count `J` a side of `00`s not at the near end. Every feature is
canonical: on no side state is a coordinate an affine function of another (the
`j = 0` states carry `Rv` only, the accumulator states nothing), which mattered:
`Rank.check` compares coefficients, so two representations of the same value
are two different levels to it.

`slack.py` (scratch): weak on every live class transition up to a slack per
transition, strict on the frontier ones, slack minimised; its dual support,
cut down by deletion (`h5iis.py`), is an irreducible infeasible set.

- Plain LP sweep over these automata: the first level is strict on 1,953 of 2,688
  class transitions, then nothing; 734 left.
- With the SAT sweep's 23 levels first (`utmost rank --sweep` with
  `UTMOST_RANK_SIDES` = the parse automata, 15 x 15 states after a window of two
  cells, which the parse already implies), then the LP: one more level, 243 left,
  three of them frontier steps. The slack LP is infeasible by `1/3`, and the
  irreducible infeasible set is 24 class transitions forming one increment
  cycle: first frontier visit with a two-cell accumulator, second visit, the
  shift of the accumulator (whose clean form passes through `R0 0 0 [B0] 1^k`,
  so a `00` at the near end is not junk), the split of a three-cell digit
  after an even block of 1-runs, the B pass back. Each step is realised by
  clean configurations, but the class merges contexts (the run lengths near the
  head) whose coefficient bookkeeping differs.

So the counter level is close but not there over these automata; the next
refinement was run lengths up to 3 near the head.

### 5. H5 decided: an ordinary rank with the counter as a level [ran, lean]

With a window of three cells on the right (the parse times the last three
cells read, 21 states; two on the left, 15), the same pipeline finishes:

- `utmost rank --sweep` over the 15 x 21 product (2,520 classes, 4,410 class
  transitions): 31 levels in 8 s, 152 transitions left.
- LP level 32 over the counter features alone (`Rv, E, O, J` left, `p, rr, J`
  right; `d = 5`, largest entry 164): strict on 94, among them the two
  increments the sweep could not do (the first and second frontier visits of
  one increment); 58 left.
- Levels 33 and 34 over the counter features and then `ones, states`
  (`d = 4`): 10 and 48, none left. `Rank.check` passes on all 4,410.

Right window 3, left 2 is the smallest that works: left 3 and right 2 leaves
286 after the sweep with the LP stuck (the window has to be on the side the
accumulator is read from), 3 x 3 works too (409 KB). Two on each side is the
slack `1/3` of section 4. Reading the three cells next to the head lets the
right reader tell `R0 0 [C0] 1 1 1` (a fresh accumulator) from the
configurations that share its class at two cells, which is what the
infeasible cycle merged.

The certificate (34 levels, 279 KB) is `../data/4x2-frontier-certs.txt`;
`../docket4x2/h5counter.py OUT` rebuilds it bit for bit in 15 s (parse
automata, product, sweep, LP levels, check). `utmost rank 4 2 --from <H5>
--certs ... --no-search` checks it in Rust. In Lean, Lake target
`FrontierBatch` (`lean/FrontierBatch.lean`, `lean/lakefile.toml`):

    utmost rank 4 2 --certs decidability/data/4x2-frontier-certs.txt \
      --split-out decidability/data/4x2-frontier-proved.tsv \
      --lean Generated.M4N2Frontier --lean-root lean
    cd lean && lake build FrontierBatch

19 jobs from an empty `.lake` (the `Utmost` modules it needs included), 44 s
wall, 58 CPU-s, peak 1.66 GB resident, on the Mac;
`Generated.M4N2Frontier.Split65087294.decided` depends on
`[propext, Quot.sound]`. It is an ordinary `machineDecidedBy_of_rank`
theorem, no exempt hypothesis, so `---0LB_1LC1RB_0LD1RD_1LA0RB` leaves the
holes.

**What carries over to the other counters.** The rank format already
expresses a counter potential: a level whose side automata parse the tape
into digits and whose weights are affine counters (`2v + b`, `2^tokens`) is
an ordinary `Utmost/Rank.lean` level, and the LP finds its `W` once the
features are right. What does not carry over is the parse, which here was
written by hand from the macro rules (section 2), and the two lessons that
cost the most: canonical features (section 4), and a window large enough
that the class does not merge the increment's clean configurations with junk
sharing its coefficients. A short trace of H6 (`---1LB_1LA0LC_1LA0RD_1RC1RD`,
start `D:111011110[0]`, 21 visits) shows the same shape with other tokens:
visits come in pairs (D then C one step apart), the tape right of the
counter grows by one `011` block per increment, and the left part reads in
two-cell digits (`10` and `11`), e.g. `1011111111110 11 011` to
`10101011010101 011 011 011 011` [ran, read]. Its parse would read `10`/`11`
pairs on the left and count `011` blocks on the right; the LP and Rust/Lean
path would be unchanged.
