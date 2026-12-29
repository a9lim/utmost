# (4, 2): the counters (2026-12-28)

The counters among the 210 holes left (`../data/4x2-holes-left.tsv`), from
three sources: the 41 sides of category d in `../data/4x2-toprun-open.tsv`
(a tail DFA, Extent and ExtentLex fail; `4x2-toprun.md` section 10), the 12
A/AT sides with superlinear walks (`4x2-macro.md` section 7), and the N
counters the old rank search left (`4x2-neither.md` section 6). The aim is
one counting component for the extent family's measure, and a Collatz watch
on every round map met.

Probes: `../docket4x2/cntprobe.py` (a visit as its tree of sub-visits,
sampled tails, the later sub-visits against their parent's word, `--survey`).
Scratch in the session scratchpad, `cnt/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Collatz watch

One line per round map looked at. None Collatz-like: every map met is a
counter (a fixed digit code, incremented or decremented, one more digit per
overflow) or a sweep whose growth is bounded.

- `---1LB_1LC0LC_0RD1LB_0RA1RD`: binary, two-cell digits `10`/`11`, low
  digit at the head; `v -> v + 1` a round. Counter.
- `---1LB_0LC0RA_0RD1LA_1LC1RD`: binary, digits `110`/`111`, low digit at
  the head, fuel `(10)^m 1` past the top; `v -> v + 1`, and `(j, m) -> (j +
  1, m - 1)` at overflow. Counter.
- `---1LB_1LC0RA_0RD0LA_1LA1RD`: the same with digits `101`/`111` and fuel
  `(01)^m`. Counter.
- `1LA0LB_1LC---_0RD1RD_0LA0RC`: binary countdown, digits `01`/`00` between
  a `11` wall and the head; `v -> v - 1`. Counter.
- `0LB---_0LC0RD_1RD1LC_1LA1RB`: binary, two-cell digits `10`/`11`, high
  digit far from the head, the low digits worked next to a `1^k 001` tail.
  Counter.
- `1LA0LB_0LC0RD_1LA---_0RB1RD` R (the 41, by hand): `D:1^k -> D:1^(k-1)`
  then `D` on `0 R(k-2)`; the call graph on (state, word) is a DAG and the
  visit time is quadratic. Monotone.
- `---1LB_0RC1RD_1RB1RC_1LA0LD` R (the 41): a carry over a run, growth at
  most a few cells. Monotone.
- Against the BBB(4) champion `1RB1LD_1RC1RB_1LC1LA_0RC0RD` (Ligocki;
  `D(3k+1) -> D(5k+6)`, `D(3k+2) -> D(5k+7)`, `D(3k)` runs off): none of
  the counters above has branches on residues of its count or rates other
  than one per round, in the traces above (tens of rounds a machine).
- The 41 of category d in general: visit times linear in the word on every
  side (BFS tails, deep random descent, random words to 32 cells); none is
  a counter, and no round map with residue branches showed up.

## Log

### 1. A first survey of the 41 [ran]

`cntprobe.py --survey` (300 tails a side, breadth first from the blank
word, every left-entered state): the later sub-visits (not the first of
their cell) and those on a word no shorter than the parent's. On most sides
under a third of the later sub-visits grow; the most growth before one is 1
to 8 cells. A sub-visit after growth is rarely on a word with a shorter top
run *and* rarely on a smaller word read as a number from the far end:
"value from the far end" is ext refined by lex from the far end, so it
fails exactly where ext fails (a word that grew has a higher top digit).

A cruder test (`cnt/meas.py`): real call edges on keys `(q, 3 cells, rest
blank or not)`, the edges inside a component of that key graph, and for a
measure `h` the edges where `h` rises inside a component (which no
stratification can take). At K = 3 no one of top run of 1s, top run of 0s,
count of 1s or count of 0s has no rises on every side; the counts do best
(0 rises on 8 sides for 1s, 6 for 0s).

### 2. The 41 are mostly not exponential, and fail on growth precision [ran]

Visit times, on tails breadth first (600, up to 120 cells), on a random
descent through visits from the blank word, and on random words of 8 to 32
cells: on every one of the 41 sides the longest visit that comes back is
linear in the word (a few hundred steps at 32 cells; `cnt/rnd.py`,
`cnt/vtime.py`). So these are not counters in the sense of the N group's
(halting time doubling per digit): a cell does visit `X`, which grows, and
then visits what that left, but the number of rounds is small.

Real call edges on random words (`cnt/rndmeas.py`, keys of 6 cells and
"rest blank or not", the measure (stratum, h, stratum2, ext)): with `h`
nothing (plain Extent with a perfect table), 30 of the 41 sides have no
edge after growth inside a component at all; with `h` the count of 1s or
of 0s most of the rest are clean too. Top run of 1s and "first run of 1s
after leading 0s" are worse, not better: a sub-visit on the tail of
`1 0 1111` lands on `0 1111` (first run 1 to 4), and those tail edges sit
in the same components as the counting edges.

Exhaustively on every word of 6, 9 and 12 cells (`cnt/allw.py`): on 16
sides the most growth before a later sub-visit is at most 3 or 4 and every
visit resolves within 20,000 steps; on 9 the growth rises with the length
(`1LA0LB_0LC0RD_1LA---_0RB1RD` R 4, 5, 15; `0LA1LB_1LA0RC_0RD1RC_0RB---`
R 9, 9, 18; `0LB---_1LC1RD_1LA0RD_1RB0RC` R 7, 8, 10); on about 15 some
visits on short words do not resolve (translated cyclers the probe does not
recognise, or bouncers).

Where the table's growth goes to the cap, on the sides whose real growth is
small: the outcomes of a key deeper than K cells below a full key are read
at the precision of the class alone (each level of the cell process drops a
cell of the prefix), and with the tail DFAs of 3 to 5 classes (all words,
near enough) the growth of two sweeps in one cell process adds, 2 + 2 or
3 + 1, to the cap of 4. Example `---0LB_1RC1RD_0RC1RB_1LA0LD` L at K = 3:
`D:110|+` has table growth 4, real growth at most 3 on random words.

On a side where real growth is large, the large growth is on words that
are no tails: `0LB---_0LC1LA_1RD0LA_0RC0RD` L, `B` on `10010101001` grows
27 cells (and `B` on `10101001` is a bouncer, depth as the square root of
time), neither in the 3,000 sampled tails, both inside the classes the
certificate has (DFA2, and the learnt tail DFA is not closed). So the
measure is not what fails there either; the tail language is.

Dead ends, each on Python prototypes over extcert (`cnt/`):
- **Far-end classes** (`farend.py`): a reverse DFA remembering the last
  j = 2, 3, 4 cells, K = 3 and 5, sim 0 and 3, on 5 sides: every try "a
  sub-visit after unbounded growth".
- **Sliding window** (`slide.py`): a key shorter than K takes its
  outcomes from its refinements to full keys (sound, as they cover it),
  so every sub-visit is read at precision K however deep: 0 of 41 at K = 3
  to 6, DFA2, sim 0 and K; with far-end classes, 0 of the 3 sides tried.
  Most verdicts stay "a sub-visit after unbounded growth".

### 3. The N counters: 8 found, and the rank takes them once its automata see the digits [ran]

`cnt/wall2.c`: for each of the 110 N holes, every state and side, a start
on `P^k` (P one of `0`, `1`, `01`, `10`, `11`, `00`, `011`, `001`, `110`,
`100`), with or without a `1` past it, the halting time for k = 2 to 16.
Eight machines halt in time growing by a constant factor per block (x4 per
two-cell block):

| machine | start | k = 4 .. 16 by 2 |
|---|---|---|
| `---1LB_0LC0RA_0RD1LA_1LC1RD` | `B:[0](10)^k` R | 295 ... 1,310,659 |
| `---1LB_1LC0LC_0RD1LB_0RA1RD` | `B:[0](10)^k` R | 111 ... 524,247 |
| `---1LB_1LC0RA_0RD0LA_1LA1RD` | `B:[0](10)^k` R | 234 ... 1,048,518 |
| `0LA1RB_1RC0RA_0LD---_1RA1LD` | `B:[0]0^k 1` R | 38 ... 229,298 |
| `0LB---_0LC0RD_1RD1LC_1LA1RB` | `A:(01)^k[0]` L | 103 ... 393,259 |
| `0LB---_1RC1LB_0LD1RD_1RA0RC` | `A:[0]0^k 1` R | 86 ... 393,170 |
| `1LA0LB_1LC---_0RD1RD_0LA0RC` | `A:(01)^k 1[.]` L | 130 ... 655,306 |
| `1LB---_0RC0RA_1RB1LD_1RC0LD` | `A:[0]0^k 1` R | 96 ... 393,228 |

`---1LB_1LC0LC_0RD1LB_0RA1RD` from `B:[0]1010101010` is a binary counter
with two-cell digits, `10` for 0 and `11` for 1, the low digit at the head,
counting up until it carries into the blank past the last digit and halts.

`utmost rank` (today's search, 60 s, 250,000 conflicts) over the learnt
closed set finds no rank on any of the 8 (1 to 9 levels, 10 to 41
transitions left). Refined by a pattern that spells the digits, it finds
one at once:

- `---1LB_1LC0LC_0RD1LB_0RA1RD --refine 'A:.*[.](1.)*'`: 12 levels, 0.87 s.
- `0LB---_1RC1LB_0LD1RD_1RA0RC --refine 'A:.*[.](1.)*'`: 9 levels, 0.88 s
  (also with `A:[.](1.)*`, `A:[.](10|11)*`, `A:(01)*[.]`, `A:(10)*[.]`).

So for the rank family the counting component is a side automaton that
reads the tape in digits: a weighted automaton over it can carry the value
of the counter, which the learnt automata (one state a side, or blocks of
the bouncer) cannot. `(1.)*` is "two-cell digits that start with a 1";
`(10)*` and `(01)*` are not enough on the first machine, since they lump a
`11` digit with the rest.

The sweep (`docket4x2/cntrank.py`: 17 digit blocks, each on the right of
the head with anything on the left and mirrored, first rank wins, 40 s and
250,000 conflicts a try) on the 8, then a grid of variable-length digits
(`11|0`, `1|00`, `111|0`, `1|000`, `0|10`, `0|01`, `1|01`, `1|10`, `1.`,
`.1`, `11.`, `1.1`, `.11`, on the right, on the left, on both): ranks for

| machine | pattern | levels | time |
|---|---|---|---|
| `---1LB_1LC0LC_0RD1LB_0RA1RD` | `A:.*[.](1.)*` | 12 | 0.4 s |
| `0LB---_1RC1LB_0LD1RD_1RA0RC` | `A:.*[.](1.)*` | 9 | 0.8 s |
| `1LB---_0RC0RA_1RB1LD_1RC0LD` | `A:.*[.](1.)*` | | 13.7 s |
| `0LA1RB_1RC0RA_0LD---_1RA1LD` | `A:(.1)*[.].*` | | 21 s |
| `0LB---_0LC0RD_1RD1LC_1LA1RB` | `A:(11\|0)*[.].*` | 15 | 0.4 s |

(the N lane's follow-up on jobe also ranks `0LA1RB_1RC0RA_0LD---_1RA1LD`,
with `A:.*1[0]0*1`). Four of the five have an empty closed set
(`marked=0`): the machine halts from every configuration, and the rank alone
says so.

**In Lean.** `cntrank.py --emit CERTS PROVED lean` runs `utmost rank 4 2
--certs CERTS --split-out PROVED --lean Generated.M4N2Counter` and writes
`lean/CounterBatch.lean`; Lake target `CounterBatch` (lakefile, beside
`RefineBatch`). All five built (47 jobs, a few seconds on the Mac), and
`#print axioms` on each `decided` gave `[propext, Quot.sound]`. By the time
they were done, main's hole list (138 left) had three of them closed by
other batches: `---1LB_1LC0LC_0RD1LB_0RA1RD` (ExtentEsc and
EverywhereTail), `0LB---_1RC1LB_0LD1RD_1RA0RC` and
`1LB---_0RC0RA_1RB1LD_1RC0LD` (the sweep lane, with the same certificates'
split codes, found by the ordinary search over a one- or two-cell window).
So the batch keeps the two still open there,
`0LA1RB_1RC0RA_0LD---_1RA1LD` and `0LB---_0LC0RD_1RD1LC_1LA1RB`
(`../data/4x2-counter-certs.txt`, `../data/4x2-counter-proved.tsv`; 26
jobs, axioms `[propext, Quot.sound]` on both). No new Lean: ordinary
`Utmost/Rank.lean` certificates. Of the three below, the countdown
`1LA0LB_1LC---_0RD1RD_0LA0RC` is closed in main by ExtentEsc and
EverywhereTail (its runs that never come back are what the escape family
exempts).

**The three left, and why the digit patterns miss them** [ran, hand]:

- `---1LB_0LC0RA_0RD1LA_1LC1RD`: from `B:[0](10)^k 1` a counter with
  three-cell digits `110` (0) and `111` (1), low digit at the head, then
  the fuel: the right half is `(11.)^j 111 (10)^m 1`, and an overflow makes
  one more digit from one `10` of fuel. Every sampled configuration halts
  (closed set empty). No rank with `(11.)*`, `(11.)*(10)*1` on the right,
  digits on both sides (5x11 side states, 202 transitions left), any of the
  grid, or shapes `2:2` to `4:2` with a million conflicts: 70 class
  transitions stay without a strict level in every try with the right
  digits alone.
- `---1LB_1LC0RA_0RD0LA_1LA1RD`: the same with digits `101`/`111`, right
  half `(1.1)^j (01)^m`. Same outcome.
- `1LA0LB_1LC---_0RD1RD_0LA0RC`: a countdown. Left half `11 (0.)^j`, digits
  `01` (1) and `00` (0), the high digit at the wall, low digits worked at
  the head with a workspace of 1s on the right; a nonempty closed set (12 of
  32 classes). With `11(0.)*`, `1*(0.)*`, `1*(.0)*` on the left 27 to 37
  transitions stay.

What the side automata of a pattern see is whether the whole half-tape,
up to its far end, lies in the language, and in which phase: one wrong cell
far away sends the half to the dead state and the digits by the head are
lost. The two-cell counters that pass have nothing past their digits, or
anything past them matches; these three have fuel, a wall or a workspace
next to the digits, and every configuration where that part is off is read
as dead. A side automaton that reads the digits from the head outward, up to
the first cell that breaks them, is what they seem to need; the closed set's
learnt automata and `--refine` give only far-end readers (`src/pattern.rs`,
`side`: the smallest automaton, reading from the far end). A weighted level
could carry the three phases itself (dimension 6 for a three-cell binary
digit); `--shapes 6:2`, `4:2,5:2,6:2` with no refinement stop at the first
level, the solver's 50,000 conflicts for a first level running out. Nor
do patterns that pin only a prefix by the head and take anything past it
(`.*[.](11.)*111(10)*1.*`, `.*[.](11.)*111.*`, `.*[.](11.)*0.*`, with and
without digits on the left: 21 to 83 transitions left), which give a
far-end reader the parses of the prefix. So the far-end reading is at best
part of the story (a guess, not checked): with the prefix pinned the parse
by the head is visible and the rank still fails. Which class transitions
stay, and why, is the next thing to look at; `utmost rank` prints only
their number.

**A space bound instead of a time bound** [ran, guess]. Yokoyama's
reversible (4, 2) (`yokoyama-lab/small-machine-zoo`, `a5f5344`;
`../../universality/prior-art-2026.md`) certifies each machine with a
potential read by automata on the two half-tapes that never rises and
bounds the tape, and then the run lives in finitely many configurations.
Our rank is the other kind: it has to fall at every step, so for a counter
it has to count the remaining time, exponential in the digits. The first
two of the three are cases where the space bound is the easy object:
`../docket4x2/cntspan.py` (random words of 8, 16, 24 cells, 300 each, a random state
and cell) finds every run halting, and none going more than 4 cells left
or 2 right of its input, on `---1LB_0LC0RA_0RD1LA_1LC1RD` and
`---1LB_1LC0RA_0RD0LA_1LA1RD`. The countdown `1LA0LB_1LC---_0RD1RD_0LA0RC`
has runs that leave to the left for ever (56 to 153 of 300 not halted in
3,000,000 steps), so it is not one of them. `Utmost/Margin.lean` is the
family nearest to that (margins that hold finitely many words), and its
raw test (`examples/margin_flags.rs`) rejects both sides of the first two
(`00`) and the right of the third (`01`): it asks the margin to close from
every state a move into it leads to, on every word it has listed, and a
counter's margin closes only for the states the input lets it reach. A
potential in the rank's own shape (one weighted level, weak on every class
transition, at least the length of the tape) together with the simulation
and pigeonhole of `Margin` would be a family that takes them; there is no
such module yet, and the guess that a small one exists for these two is
unchecked.

`---1LB_0LC0LB_1LA0RD_1RC1RD` (one of the 41, group AT) is the docket's
CounterC (`4x2-docket.md`, `lean/Decidability/M4N2/Docket/CounterC.lean`:
reduced in Lean to its frontier, the frontier open). Its rules work on
runs of 1s, so run-length digits were tried as well (`1*0`, `01*`, `1+0`,
`01+`, `0*1`, `10*`, `11|0`, `1|00`, `1.`, `.1`, all five placements; 46
tries, 15 s each): no rank.

**The other two sources, and the rest, on jobe** [ran]
(`~/scratch/counters`; jobe's `~/Work/utmost` at `e59f11b` has no
`--refine` in `utmost rank`, so the sweeps run this branch's `src/` built
under `~/scratch/counters/bin-src`):

- The 53 machines of the 41 d sides and the 12 fast walks, `(1.)*` and
  `(.1)*` on either side (four tries, 20 s each), four of them through all
  34 tries of the first list: **0 of 53**. That fits section 2: the d sides
  are not counters.
- The 12 fast walks with their own digit blocks (`100|001`, `101|011`,
  `101`, `011`, `001`, `100`, `110`, `01|1`, `10|1`, `11|0`, `1|00`, `1.`,
  `.1`, on the right, the left, both; 54 tries, 15 s each): 0 on the two
  that finished (`1LA0LB_1LC0RD_1LA---_0RB1RD`,
  `1LA0LB_0LC0RD_0RA---_0RB1RD`, 827 s each), stopped there. Their counters
  run over an arbitrary input `Y` under the digits (`4x2-macro.md`, Collatz
  watch), which is the far-end problem above in its strongest form.
- The other 153 holes of the old list of 210, `(1.)*` and `(.1)*` (four
  tries, 20 s): ranks for 4 of 153 (`---1LB_1LC0RB_1LD1LA_1LC1RD`,
  `---1LB_1LA0RC_1RB0LD_1RD1LC`, `---1LB_1RC1LD_1LD0RB_0LA0LC` with
  `A:.*[.](1.)*`, `---1LB_1LC0RD_1LA0LB_1RB1LD` with `A:(1.)*[.].*`), all
  four already closed in main by the bouncers lane's windows. Nothing new.

### 4. Where the lane stops

Against main's list of 138: two holes closed here (`CounterBatch`); of my
slice, 37 of the 41 d machines, all 12 fast walks and two N counters
(`---1LB_0LC0RA_0RD1LA_1LC1RD`, `---1LB_1LC0RA_0RD0LA_1LA1RD`) are open.
The d sides are not counters (section 2: their walks are linear, and what
fails is the growth precision of the classes). The fast walks are counters
over an arbitrary input, out of reach of a far-end pattern. The two N
counters halt from every start within a few cells of their input, so a
space bound with a finite simulation (section 3, the Yokoyama shape) is the
proof to try next; no module for it exists yet.
