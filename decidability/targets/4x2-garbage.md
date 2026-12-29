# (4, 2): bouncers that eat garbage, ranked through a parse of processed vs garbage (2026-12-28)

The garbage lane. The noclosed lane (`4x2-noclosed.md`,
`../data/4x2-noclosed-exempt.tsv`) gave closed sets and frontier-exempt ranks
for 10 N holes, all bouncers plus translated cyclers, whose frontier visits
grow with the input: a bouncer chewing through garbage, one frontier visit a
bounce. `hE` there wants a measure of the garbage left that falls each
bounce. This lane reads the bounces by hand and tries side automata that tell
the processed part from the garbage, weighted by garbage, through `--sweep`
and `lplevels.py`'s LP (the frontier lane's H5 method, `4x2-frontier.md` §5).

The ten:

```
---0LB_1LC0LC_1RD0LA_1RB0RB   learnt set, learnt sides, left exempt
---0LB_1RC1LD_1LA0RB_1RC0LC   learnt, learnt, right
0LA1LB_1RC0LC_0LA0RD_1RB---   learnt, learnt, left
0LB---_1LC0RD_1RB0LD_1RB0RA   learnt, b1.1.3.f, right
0LB---_1LC0RD_1RB0LD_1RB1LA   learnt, b1.1.3.f, right
1LB---_0RC0LD_1RB1RA_0LB0LC   learnt, b1.1.3.f, both
0LB---_1LC0RD_1LD0LD_1RB1LA   learnt, b10100.1.2.f, right
0LA1LB_1RC0LA_0LA0RD_1RB---   learnt (third candidate), plain, left
---1LB_1RC1LC_0LA1RD_1RB0RB   hand set (docket4x2/noclosed/), right
0LB---_1LC1LB_1RD1LA_1RB0RD   orbit set (docket4x2/noclosed/), right
```

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/garbage/`.

## Collatz watch

None seen. Every long run from random garbage on the ten was a bouncer or translated cycler that halts or settles into the closed set; the four mark-in-a-sea machines (§3) are counters, not Collatz-like.

## Log

### 1. What `hE` asks for here, and the shape of a garbage level [hand]

An exempt rank (levels `R`) falls on every class transition outside the
closed set except those touching the exempt frontier `E`. An ordinary rank
is `[Phi, h, R]` (or `Phi` placed after some sweep levels) if:

- `Phi` is weak on every live transition (not rising, coefficientwise as
  `Rank.check` compares), and
- every cycle of `Phi`-weak class transitions avoids the transitions into
  and out of `E`.

Then `h(class)` = the most `E`-touching transitions on a `Phi`-weak path
from the class is a class-constant level (`d = 1`) that is weak on every
`Phi`-weak transition and strict on each `E`-touching one (the condensation
of the `Phi`-weak graph is a DAG). The SAT search's free `d = 1` levels and
an LP over the constant feature both find such an `h`, so the work is all
in `Phi`. (This is `4x2-bounce.md` §2 in other words.)

For a bouncer eating garbage, `Phi` is a garbage count: weak on every step,
strict where the bounce eats, and a bounce that returns to the frontier
without eating has to be impossible in the class graph. The garbage is what
lies beyond the processed region, and the side automata have to see where
that begins. On the bouncers here the processed region is a periodic
stretch (a factor of `u u u ...` for the bouncer's block `u`), with short
defects near the head (the hole a zigzag carries, the turn's wall), so the
reader is bdom's stretch automaton: the half-tape cut greedily, from its far
end, into stretches that are factors of `u^∞`, keeping the last `K`.

**Weighted stretch features** (scratch `gstretch.py`, to move to
`../docket4x2/` if it pays): per side `G` = support cells before the `K`
tracked stretches, and `m_i` = whole periods of tracked stretch `i` beyond
its exact class (`len_i = E + 1 + r_i + |u|·m_i`, `r_i` in the state; `m_i =
0` while the length is exact). These are canonical (no coordinate affine in
another on a side state), and "cells before the last `k` stretches", any
`k <= K`, is affine in them with the state's constants. The LP
(`lplevels.py`'s, restricted to additive levels `W[i][0]`, `W[0][j]`, one
side's feature at a time, which is all a count of garbage needs) picks per
class which count to use, so a class in a turn can count from a different
stretch than a class in a sweep. Pipeline: `utmost rank --sweep` over the
stretch automaton (`UTMOST_RANK_SIDES`, product with the closed set's
sides) for the partial levels, the projection from the product back to the
stretch states (BFS over pairs), then LP levels over `(G, m)`, then over
`ones, states`.


### 2. The bounces, read by hand [hand]

Four of the ten traced from random garbage (`fv.py`: the configurations at
the frontier visits; `tm.py turns`):

- **`0LB---_1LC0RD_1RB0LD_1RB0RA`** (right exempt). The left sweep is `D`
  moving left 3 cells in 7 steps over `011` blocks, leaving them as they
  were; a mismatch either halts (`A` reads 1), turns right (`C` reads 0,
  turning one garbage 0 into 1) or shifts phase and goes on left (`D` reads
  1). The right sweep carries a hole right through the blocks,
  `00[0]11 011 -> 101 00[0]11`. The right frontier is visited in groups of
  four (`A, B, D, B`) per bounce, the tape at the `A` visit being
  `g (110)^k 100`, and the garbage shrinks 2 cells every 2 bounces, with a
  `1010` defect in between.
- **`0LA1LB_1RC0LC_0LA0RD_1RB---`** (left). The right sweep `B, C, D` reads
  `0, 1, 0` and writes `1, 0, 1`; a `B` mismatch slips the phase, a `C`
  mismatch turns, a `D` mismatch halts. The left sweep `A, B, C` reads
  `1, 1, 0` and writes `1, 0, 0`, `A` skipping 0s. Long runs come only with
  a gap of zeros, `0^j 11`, on the right; in the gap the right cap
  alternates `0001` / `01` and the gap shrinks by one cell every two
  bounces, so the measure is about `2·gap + [cap = 0001]`.
- **`---0LB_1LC0LC_1RD0LA_1RB0RB`** (left). The left sweep `A, B, C` erases
  1s; the right zigzag carries a lone 1 rightward through zeros, writing
  1s. The target 1 moves one cell per bounce toward the far garbage, so the
  garbage is the distance from the target to the far garbage plus the far
  garbage itself; two left-frontier visits a bounce.
- **`---1LB_1RC1LC_0LA1RD_1RB0RB`** (right). Garbage `(10)^k` on the left is
  eaten one cell a bounce; the left wall alternates `1111111` /
  `1111 0111`. The left sweep turns the wall into `1101010` and goes 1 to 3
  cells into the garbage, so a measure keyed to the nearest wall pattern
  misses: the wall is rewritten every bounce.

And the fifth, **`0LA1LB_1RC0LA_0LA0RD_1RB---`** (left; `0LA1LB_1RC0LC_...`'s
sibling, `B1` going to `A` in place of `C`), has two regimes. From
`B:[0]0^10 11` the right sweep turns `001` blocks into `101`/`011` blocks,
the left sweep turns them back, and each bounce the left end moves one
cell left while the zero gap before the far `11` shrinks by 2
(`B:[0]1 0^10 11`, `B:[0]1001 0^8 11`, `B:[0]1001001 0^6 11`, ...). Once
the gap is gone the far garbage is a wall, and the processed region itself
becomes the fuel: each bounce converts one `001` block at the junction into
`01`, `(001)^a (01)^b -> (001)^(a-1) (01)^(b+1)`, until the `(001)` part is
used up, after which `A` walks off left on blanks (in the closed set). So
"garbage" is not only what lies beyond the processed region: in the wall
regime a count of `001` cells has to fall while the `01` cells grow. A
linear measure over (garbage cells, current stretch, previous stretch)
with weights `w0, w1, w2` needs `-2 w0 + 3 w1 < 0` for the gap regime and
`-3 w1 + 2 w2 < 0` for the wall regime (feasible, e.g. `3, 1, 1`), but
over (garbage cells, current stretch) alone the two regimes contradict
(`w1 < 2 w0 / 3` and `w1 > 2 w0 / 3`), so a parse with one tracked stretch
cannot rank it.

### 3. Reading the processed language off traces [ran]

`plang.py SPEC SIDE N L STEPS` (scratch): random starts of span `L`; at
each frontier visit where the machine bounces (the head on a blank past the
support, its action moving back in), the half-tape from the head to the
farthest cell the run has visited, with repetitions of a block of length at
most 4 folded to `(block)*`; shapes counted after the first two visits.
2,000 starts of span 16, 5,000 steps, about a second each. The commonest
shapes, read from the head outward:

| machine | side | processed shapes |
|---|---|---|
| `---0LB_1LC0LC_1RD0LA_1RB0RB` | L | `1 0*`, `1 0* 1 0*`: lone 1s in zeros |
| `---0LB_1RC1LD_1LA0RB_1RC0LC` | R | period 5, `(10110)*`, then `(10)* 1` |
| `0LA1LB_1RC0LC_0LA0RD_1RB---` | L | `(100)* 1`, `(100)* (10)*`, `(100)* 1010...` |
| `0LB---_1LC0RD_1RB0LD_1RB0RA` | R | `(101)* 1`, `A:00 (101)*` |
| `0LB---_1LC0RD_1RB0LD_1RB1LA` | R | period 5, `(10100)*`, then `0*` gaps |
| `1LB---_0RC0LD_1RB1RA_0LB0LC` | L | `0* 1 0* 1`: zeros with lone 1s |
| `0LB---_1LC0RD_1LD0LD_1RB1LA` | R | period 5, `(10100)*`, `0*` gaps |
| `0LA1LB_1RC0LA_0LA0RD_1RB---` | L | `(100)* 1`, `1010 (01)* 0` |
| `---1LB_1RC1LC_0LA1RD_1RB0RB` | R | `1* 0 1* 0 1*`: runs of 1s split by lone 0s |
| `0LB---_1LC1LB_1RD1LA_1RB0RD` | R | `1 0*`, `1 0* 1*` |

So the ten split three ways: periodic processed regions (`(100)`, `(101)`,
period 5 `(10100)` / `(10110)`) on five, the two `0LA1LB_1RC0L?` siblings
with a second `(01)` regime, and four whose processed region is a sea of
one symbol with lone marks (`1 0*`, `1* 0 1*`), where what the bounce moves
is a mark, more counter than bouncer. The per-side forms differ: on
`0LA1LB_1RC0LA_...` the half-tape left of the head is always in the right
sweep's form (`011` blocks) and the half right of it in the left sweep's
(`001`), in both sweeps, since each sweep converts one form into the other.

### 4. Pipelines and what they left [ran]

Three, all in the scratch directory:

- **`garbage.py`**: an exempt rank over (the closed set's sides) x (a lean
  stretch reader: phase set x long flag x a window of `W` cells, 8 x 8
  states for `011` at `W = 2`), found by `utmost rank --sweep --exempt` with
  `UTMOST_RANK_SIDES`; the Rust side gained `UTMOST_RANK_EXEMPT_OUT`
  (`src/rank_cmd.rs`), which writes the exempt rank's line and its exempted
  classes as hex, so Python can rebuild `E`. Then `Phi` levels by LP over
  the reader's states alone (features `S` = support cells before the `K`
  tracked stretches, `X1` = the current stretch beyond its exact class,
  `L2..LK`), weak on the projection of every live transition and weighted
  toward the components that hold frontier transitions, until no frontier
  transition is on a `Phi`-weak cycle; then `h` and the exact check of
  `[Phi..., h, exempt levels]`.
- **`gl.py`**: the same reader made exact, a longest-valid-suffix parse
  (the state keeps the phases of the longest suffix that is a factor of
  `u^∞`, several blocks allowed as `u1,u2`, its length up to `E`, and on a
  break restarts at the longest factor suffix; the features agree with a
  direct parse on 2,000 random words for `001`, `011`, `001,011`, `0`,
  `10100`), with no exemption: `--sweep` partial levels over the product,
  then LP over the parse's counts, then over `ones, states`.
- **`gwin.py`**: no reader at all; `Phi` over counts of length-`k` factors
  on each side (`k <= 4`), the weighted automaton's own memory as
  `lplevels.py`'s `pairs` and `triples` do, over the exempt rank's own
  sides. See §5 for why.

Results, all [ran], all without a closure:

- `garbage.py` over the ten at `W = 2`, `K = 4`, `u` in `0, 1, 01, 011`
  (same block both sides): the fewest frontier transitions left on
  `Phi`-weak cycles were 4 (`0LA1LB_1RC0LC_0LA0RD_1RB---`, `u = 011`),
  6 (`0LA1LB_1RC0LA_0LA0RD_1RB---`, `u = 01`; with zero-gap features
  `Z, Zc` at threshold 3 in place of stretches, 11 to 12) and 8
  (`0LB---_1LC0RD_1LD0LD_1RB1LA`, every `u`); the others 21 to 51. On
  `1LB---_0RC0LD_1RB1RA_0LB0LC` (`u = 01, 011`),
  `---0LB_1LC0LC_1RD0LA_1RB0RB` (`u = 011`) and
  `0LA1LB_1RC0LA_0LA0RD_1RB---` (`u = 011`, sweep mode) the exempt rank
  over the product was not found in 60 s. The two machines with closed-set
  files were not run (`--closed` takes the patterns, not a path; `gwin.py`
  reads the file). `0LA1LB_1RC0LC_...` with `u` in `001, 011`, `001,011`
  and `001,011,100`, `W = 2, 3, 4`: 4 to 19 left, never 0.
  `0LB---_1LC0RD_1RB0LD_1RB0RA` with `u` in `011, 1`, `K = 3, 5`,
  `W = 3, 4`: 15 to 23.
- `gl.py` on `0LA1LB_1RC0LA_0LA0RD_1RB---`: after the sweep's partial
  levels 109 to 160 transitions left, all on cycles, and the LP over the
  parse's counts finds no level strict on any of them, whatever the blocks
  (`001` right; `011` left and `001` right; `011,01` / `001,01` with
  `K = 2`, `E = 4`), `E` (3 to 6) or window (0 to 4).

The leftover cycles look alike. On `0LB---_1LC0RD_1RB0LD_1RB0RA` the
shortest (18 transitions) is local to the right end: a right turn, a short
left sweep, a `C` mismatch (`C:1000[0]101 -> B:10001[1]011`) and a right
zigzag back to the frontier. On `0LA1LB_1RC0LC_...` (9 transitions) it is
the frontier, a right sweep of three cells, a turn at `C` reading 0, and a
left sweep back, through `D:10[0]0011 -> B:101[0]0011 -> C:1011[0]011`,
where the real run from `B:[0]10011` goes `C:1011[1]1 -> D:10110[1]` and
halts: the class of the right half lumps `0011` with `011`. Each is a
bounce that turns early and returns to the frontier, which a run does only
over a defect near the head, and a defect is what the classes cannot pin
down once the processed stretch is longer than they track.

### 5. Why a parse from the far end cannot give a weak `Phi` [hand]

Every reader above cuts each half-tape from its far end, so which cells
count as processed depends on where the head is. Take a half-tape
`... P2 x P1 [head]` with `P1`, `P2` long processed stretches and `x` a
defect. With the head left of `x` (`x` on the right half), the right
reader's current stretch is short and `P2` is garbage to it; one step right,
`x` is gone from the right half and `P2` is the current stretch, a drop of
`(1 - α)|P2|` if processed cells weigh `α < 1`. On the left half `x` now
breaks `P1`, which becomes garbage there: a rise of `(1 - α)|P1|`. The step
changes `Phi` by `(1 - α)(|P1| - |P2|)`, of either sign and unbounded.
Tracking `K` stretches only moves the problem to the `K`-th: on a break
`L_K` joins `S` on one side while a stretch leaves `S` on the other. Every
input with more than `K` long stretches split by defects has such steps,
and the rank has to be weak on all inputs, not only those a bounce leaves.

The way out is a classification of cells that does not depend on the head:
a local one, a cell's class read off the window of radius `r` around it.
"In a run of length >= `E` of `u^∞` factors" is such a class once
`r >= E`. A sum over cells of a function of the window changes, at a step,
only within distance `r` of the head, and the per-class constants of a
level can absorb a bounded change. That is what `gwin.py` asks of the LP:
counts of length-`k` factors per side (an `(01)` region and a gap of zeros
are told from `(001)` blocks by their 4-factors, `0101` and `0000` against
`0010`, `0100`, `1001`) with one global weight per count and a constant
per class (`--tied`; untied, the LP over the 35 x 13 exempt sides of
`0LA1LB_1RC0LA_0LA0RD_1RB---` has 321,165 variables and did not finish in
five minutes).

The argument is about one kind of level, a linear count of processed against
garbage cells over a far-end parse. It is no bar to ranks over far-end
readers in general: the movers2 lane (`4x2-movers2.md` on main, §2-3,
`docket4x2/tokens.py`) ranked the three period-2 defect movers outright,
with no exemption, over side automata that keep the last few tokens (runs
and gaps by length class, older ones by parity), with the SAT sweep's
levels rather than a garbage count. That lane is sweeping its token sides
over every `hE`-reduced hole, these ten included, so they are not repeated
here.

### 6. Window counts over the exempt sides: `gwin.py` [ran, dead so far]

`gwin.py [--tied] [--k K] [--W W | --bdom VARIANT] [--closedfile F] [--plain] -- SPEC FRONTIER`:
the exempt rank over the closed set's own sides (or a bdom variant, or a
window product, through `UTMOST_RANK_SIDES`), then `Phi` over `ones`,
`states` and the `k`-factor counts, `[Phi..., h, exempt levels]` as in §1.
Taking each LP's largest strict set is complete for lexicographic levels of
one feature family (two levels strict on `S1`, `S2` and weak on the rest
sum to one strict on `S1 ∪ S2`), so "no level strict inside the
components" is definitive for the family and the sides, not a search
artifact.

| machine | sides | frontier transitions on cycles, before -> after `Phi` |
|---|---|---|
| `0LA1LB_1RC0LC_0LA0RD_1RB---` | learnt | 11 -> 11 (259 left) |
| | x window 1 / 2 / 3 | 11 -> 11, 16 -> 6, 20 -> 4 (337 left) |
| | x window 3, `k = 3`, cross terms `W[i][j]` | 20 -> 4 |
| `0LA1LB_1RC0LA_0LA0RD_1RB---` | learnt (plain) | 9 -> 9 (691 left) |
| `0LB---_1LC1LB_1RD1LA_1RB0RD` | orbit set's file, learnt | 24 -> 24 (2,021 left) |
| `---0LB_1LC0LC_1RD0LA_1RB0RB` | learnt (81 x 27) | 49, LP past 120 s |
| `---0LB_1RC1LD_1LA0RB_1RC0LC` | learnt (39 x 32) | 41, LP past 120 s |
| `0LB---_1LC0RD_1RB0LD_1RB0RA` | `b1.1.3.f` (46 x 18) | 37, LP past 150 s |
| `0LB---_1LC0RD_1RB0LD_1RB1LA` | `b1.1.3.f` (68 x 20) | 29, LP past 150 s |
| `1LB---_0RC0LD_1RB1RA_0LB0LC` | `b1.1.3.f` (23 x 24) | 33, LP past 150 s |
| `0LB---_1LC0RD_1LD0LD_1RB1LA` | `b10100.1.2.f` (101 x 45) | 63, LP past 150 s |
| `---1LB_1RC1LC_0LA1RD_1RB0RB` | hand set's file, `b1.1.3.f` (37 x 23) | 79, LP past 150 s |

(Without the bdom sides the exempt rank of the `b1.1.3.f` machines is
incomplete, as `4x2-noclosed.md` found.) On the nearest,
`0LA1LB_1RC0LC_...` at window 3, the 9-transition cycle left is a real
short bounce: from `B:[0]100011` the run turns at `C` reading the gap's
zero and comes back as `B:[0]1001011`, a gap zero filled. Alone, the
cycle's 9 transitions are all strict under a level of `ones, states` (any
of the four LP shapes); with the other 336 transitions it shares classes
with, nothing is strict. The window class at the frontier holds the first
3 cells, and the zero that gets filled is the fourth, so the same class
transitions also run through configurations where no garbage is eaten.

### Where the lane stands

No closure, so no batch. Open, in the order I'd try them:

- `0LA1LB_1RC0LC_0LA0RD_1RB---` is the nearest (4 frontier transitions on
  `Phi`-weak cycles with windows of 3 and 4-factor counts). What is missing
  is a class at the frontier that sees how far the `(100)` stretch reaches
  before the gap, which is the length of the current stretch, exact. A
  reader with the current stretch exact to `E` (gl.py's
  `lss_sides(u, E)` with `E` around 6 to 9) times the learnt sides,
  feeding `gwin.py`'s factor counts, is untried.
- The two `0LA1LB_1RC0L?` siblings need two regimes in one level (§2): a
  gap filled while the `(001)` stretch grows, then the `(001)` stretch
  spent into `(01)`.
- The four mark-in-a-sea machines (§3: `1 0*`, `1* 0 1*`) move a lone mark
  one cell a bounce, and no count of local windows falls: on
  `---0LB_1LC0LC_1RD0LA_1RB0RB` a bounce takes `C:[0]1 0^a 1 0^b X` to
  `C:[0]1 0^(a+3) 1 0^(b-1) X` (traced to 4,793 steps from
  `C:1[1]0111110101`), which has every factor count the same or larger,
  until the mark reaches `X` and a 1 of it is spent. Their garbage is
  a distance, and a distance measured from the far ends moves with the head
  (each step changes it by about the length of a side), so a weighted
  automaton reading from the far ends does not see it. These are counters
  more than bouncers.
- The A/AT holes with small visits and `1LB---_1LC0RC_0RD0LA_0RC1RB` were
  not reached.

The tools in `../docket4x2/garbage/` (docstrings at the top of each):
`plang.py` (the processed language off traces), `fv.py` (frontier
visits), `gstretch.py` and `garbage.py` (stretch readers, the
`[Phi, h, R]` assembly), `gl.py` (the exact longest-suffix parse),
`gwin.py` (window counts over the exempt sides). They need
`UTMOST_RANK_EXEMPT_OUT` from this branch's `src/rank_cmd.rs`.
