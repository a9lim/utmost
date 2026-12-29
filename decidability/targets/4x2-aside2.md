# (4, 2): the A sides the walks lane left open (2026-12-28)

One of about ten parallel lanes. The slice: the three kinds of A side that
`4x2-walks.md` section 8 leaves open (counters under a prefix, AT sides
dominated by gliders, bounded walks whose step set is not regular), machines
of groups A and AT in `../data/4x2-holes-left.tsv` (111 at the start: N 43,
AT 41, A 16, T 11). The tool that has worked today is `utmost rank --refine
PATTERN`: a rank over side automata told a regular property of the tape.

Scratch: the session scratchpad `aside/` on the Mac.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[read], [open], [dead].

## Collatz watch

Nothing met the stop condition (end of lane): the counters here behave as
counters, and no round map was seen to expand on some classes and
contract on others.

## Log

### 1. Reading three machines: the closed set is often not the obstacle [ran, hand]

- **Kind 2, `---0LB_1LC0LC_1LA0RD_1RD1RC`.** The walk's "glider" family
  `C: (10110)^j 111 X` (nearest cell first) is, on the tape, a family of
  translated cyclers `111 (01101)^j C[0]` (tape order), period `7 + 18j`,
  shift 1 to the right, reading nothing left of the first `1` of `111` (scratch
  `famtc.py`). Each period sweeps left over all j blocks (`01101` becomes
  `01111`, 13 steps a block, the head entering at `C[0] 1 (01111)^b 0111`) and
  back (5 steps a block). So the family is regular, phase by phase, and
  `famtc2.py` writes its 122 phase patterns (`(01101)*` anchored after the
  `111`, `(01111)*` anchored before the trailing `0111`), with the left end
  free. With evtc's patterns (`D:.*[0]` and the j = 0 cycler) the union passes
  `utmost rank --closed`'s check (19 x 12 side states), and every one of 400
  random 16-cell runs halts or enters it (`inset.py`). The rank search over it
  stops at 1,535 transitions (30 s). So for this side, the closed set needed a
  family with unbounded period, which neither evtc (it takes one cycler a run)
  nor the learnt sets carry; the rank is the second obstacle.
- **Kind 3, `---0LB_1RC0LD_1RB0RB_0LA1LB`.** No closed set problem at all:
  the evtc set is the right glider only (`B:.*[0]`, `C:.*[0]`), and every one
  of 1,000 random 16-cell runs halts or enters it. B is the decision state (on
  0 write 1 and go right through C, which flips; on 1 write 0 and go left
  through D, then B or A; A on 0 halts). Long runs (220 steps from 14 cells)
  are bouncers that eat the word to their right one cell every two rounds,
  with a growing `1^k` behind the left turn and a window of about ten cells
  between the turns. So a rank is "cells right of the eater, then the phase".
  Over the glider set with `near` and `--sweep`, 6 transitions are left, all
  turns (`A:[1]01 -> B[0]`, `D:[1]01 -> B[0]`, `C:1[0]1 -> B[1]`).
- **Kind 1, `---1LB_1LA0LC_1LA0RD_1RC1RD`.** A counter on the left whose
  rounds each add one `011` block to a passive shift region on the right
  (left sweeps turn `011` into `101`, right sweeps back); halts from 2,000 of
  2,000 random 20-cell configurations (13,978 steps at most) but escapes from
  some 12-cell words (span survey), and evtc finds no cycler.

The survey that follows from this: over the 57 A and AT holes, evtc's closed
set (translated cyclers, free far ends) catches every non-halting run of 300
random 14-cell configurations at 3,000 steps on **46** machines (`inset2.py`;
the other 11 have runs still going, counters or families like the one above).
The A/AT lanes ranked over learnt closed sets; the everywhere lane tried
`evtc` sets only on group N. So a first probe: ranks over evtc closed sets on
the 46, plain and `--sweep`, with and without the nearest-cell window.

### 2. Generic refinements over the evtc closed sets: nothing [ran, dead]

`tcsweep.py` (scratch): the 46 machines, each over its evtc closed set
(`--closed`), with no refinement and with the nearest-cell window, plain and
`--sweep`, 15 s a try on the Mac. No rank. Left at the last try: 3 to 18
transitions on 30 of them (for example `---1LB_1LA0LC_1LA0RD_1RC1RD` 3,
`---0LB_1RC0LD_0RB1RB_1LB0LA` 5, `1LA0LB_0LC---_1LA0RD_0RD1RC` 5,
`1LA1LB_0LC---_1LA0RD_0RC1RC` 5, `---0LB_1RC0LD_1RB0RB_0LA1LB` 6), hundreds
on the rest. The evtc sets are tiny (1 x 2 to 5 x 5 side states), so they
give the levels nothing to read; what is close is the class graph, not the
rank. The counters lane's 15 digit blocks on both sides over the evtc set
(`digsweep.py`, 12 s a try) on the four kind-1 machines: no rank, 12 and 13
left at best on the two `---1LB_1L.0LC_1LA0RD_1RC1RD` (both with
`A:(011)*[.].*`, the shift region's block). Sweep languages as refinements
on `---0LB_1LB0LC_1LA0RD_1RD1RC` (the D sweep passes `(0|11)*`, the B sweep
`(0|101)*` leftward): 27 to 232 left.

### 3. What the kind-2 and kind-3 runs are [hand, ran]

- `---0LB_1LB0LC_1LA0RD_1RD1RC` (and its 1LC0LC sibling): at every left
  turn the head is `C[1]` on the first cell of `W = 1001 Y`, and each round
  (a D/C sweep right to the first `10` of its parse, a B/C/A sweep back)
  shortens `Y` by one cell from the left: the left end of the support moves
  right one cell a round (`rounds.py`, scratch). Rounds nest: a left sweep
  can turn early behind a `111 0` marker, run inner rounds there, and later
  sweep back to the left end. The right end grows only when a D/C sweep
  passes the whole word ending in C (`C0 -> 1LA` on the blank), which the
  walks lane counts as walk steps, at most 2 outside the glider. So the
  support length falls a round except on those rounds, and the rank wants
  "support length, then rounds of the inner bouncer, then the phase", with
  the exception paid for by something no side automaton has yet.
- `---0LB_1RC0LD_1RB0RB_0LA1LB` is a walker on B: on 0 it writes 1, flips
  the next cell (C) and moves 2 right; on 1 it writes 0 and moves 2 left if
  the cell before is 1 (D), 3 left if the cells before are 0 1 (D, A, which
  zeroes the third), and halts on 0 0. That is a rotor walk (each cell
  sends the walker right on 0 and left on 1, then toggles) with a parity
  shift on the 3-steps and a halt at the left end: arriving in B on the
  leftmost nonblank cell when it holds 1 halts, so the walk over blanks
  (left extensions, at most 5 seen) ends at the second return. Walk steps
  leave an alternating prefix (`(10)*` at the left end after two or three
  steps, `walkm3b.py`). A pure rotor walk extends its left end once a
  bounce, so the bound of 5 comes from the halt, not from the rotor order.

### 4. Space instead of time: Span with a closed set [ran, dead so far]

Every kind-2/3 side above stays within a few cells of its input unless it
glides (the span survey's x column: 2 for `---0LB_1LB0LC_...`, 6 for
`---0LB_1RC0LD_...`), and `Utmost/Span.lean` already takes a closed set N
(`A.inN`), though `spancert.py` only emits empty ones. `spanN2.py` (scratch)
is spancert's LP with N given as patterns of the evtc shape (`.*u` / exact
`v` on each side) over automata that know the W cells nearest the head and
the count of cells up to W: on `---0LB_1LB0LC_1LA0RD_1RD1RC` with its evtc
set, no potential at W = 3, 4, 5 (exact: the LP covers every class
transition). On `---0LB_1RC0LD_1RB0RB_0LA1LB` with the glider marks only,
none for spancert's feature sets either. A potential has to pay for each
left extension (a new cell weighs at least 1) in the same step, and the
extensions are bounded only by the halt two returns later, so an additive
weight cannot see the budget.

### 5. The kind-2 round map, exactly, and where a rank has to pay [hand, ran]

On `---0LB_1LB0LC_1LA0RD_1RD1RC` the left turns of the long runs traced are
`C[1] 0 0 1 Y` with the head on the leftmost cell of its stretch (others,
such as `C[1]0101` after an extension, occur too), and from there a round is:

- `C1 -> 0RD` and `D0, D0, D1` turn `1001` into `0111` and enter `Y` in C.
- The D/C sweep from C passes blocks `1 0^m 1` (writing `0 1^m 1`) and turns
  at the first C on 0 (writing 1, then A on the block's last cell).
- The B/C/A sweep back (B turns 0s into 1s, flips at a 1 into C, C needs 0,
  A needs 1) ends at the next left turn one cell to the right.

If `Y` starts with 0 the round is short and `Y -> Y[1:]` exactly; otherwise
it is longer, and a left sweep can stop early behind a `111 0`, run inner
rounds there and sweep back later (`rounds.py`). The right end moves only
when the D/C sweep passes the whole remaining word: `Y in (1 0* 1)*` ends
in C on the blank (`C0 -> 1LA`: the end grows by one), and
`(1 0* 1)* 1 0*` ends in D (the glider). Runs that halt grow the right end
0, 1 or 2 times (985, 70 and 1 of 1,056 halting runs from 24-cell words,
`ext.py`), early (round 0 to 2 mostly), and after an extension the next
left turns read `C[1]0101`, `C[1]0010011`, `C[1]001011`, ... (`ext2.py`).

So a rank is "|Y|, then the phase" except at the extension rounds, and
those need a level above `|Y|` that falls there and never rises: a class
constant `[the word is not yet processed]` for a regular set P of processed
words that an extension round lands in, that rounds keep, and on which only
the glider (in N) extends. The leftover sweep-rank transitions over the
evtc set (19 with the window) are exactly the two turns (`C[1]` left and
`D[1] -> C[0]` right), so it is the turns that have nothing to fall on.
Finding P is the open step [open]; a closed form for the processed words
would also say why the walk ends within 2 steps.

`decidability/docket4x2/famtc.py` (committed) writes the family closed set
of section 1 for the 1LC0LC sibling, where the same analysis applies with
the family's `(01101)^j` as the words that extend every round.


### 6. With a frontier exempt, 43 of the 55 A/AT holes rank [ran]

The halters lane (`4x2-halters.md` §1–3, in main since `0742a86`) found that
for its six halters the rank's only obstacle is the steps that lengthen the
tape: with `--exempt 'ABCD:.*[0]'` or `--exempt 'ABCD:[0].*'` a rank goes
through. The same holds across this lane's slice. Over each machine's evtc
closed set (section 1), `--sweep`, 20 s (jobe, `tcsweep.py` with
`EXTRA=--exempt ...`), of the 55 A/AT machines of main's
`4x2-holes-left.tsv` (108 holes at `b7efeea`):

- right frontier `ABCD:.*[0]` exempt: 25 rank;
- left frontier `ABCD:[0].*` exempt: 17 rank (none of them among the 25);
- both exempt: 39 rank, among them `---0LB_0LC1LC_1RD0LA_1RC0RD`, which
  ranks with neither side alone; four of the 42 one-sided ones do not rank
  with both in 20 s (the larger product of automata, not a real obstacle);
- 12 rank in none of the three: on `0LA1LB_0RC1RB_1LA0RD_0RB---` and
  `0LB---_1RC0LC_0RD0LA_1LA0RC` (two of section 1's eleven with runs
  outside the evtc set) the search stops at the closed set (`noclosed` in
  the TSV), as it does for `0LB---_0RC0LC_1LA0RD_0RB1RD` with the right
  frontier exempt (6 left with the left); the other nine leave 23 to 9,112
  transitions (`---0LB_1RC0LC_1LA0RD_1LB1RD` the most).

Per machine: `../data/4x2-aside-exempt.tsv` (committed). Not in the 55:
the 1LC0LC sibling `---0LB_1LC0LC_1LA0RD_1RD1RC` of section 1 and
`1LB---_0LC0LA_1LA0RD_1RC0RC`, both in the three that main's restored
e20d855 rank search ranked on jobe (header of `4x2-holes-left.tsv`).

So on 43 machines everything between two frontier visits is ranked by tiny
automata (5 x 5 side states for `---0LB_1LB0LC_1LA0RD_1RD1RC`, 5 levels,
0.7 s), and what is missing is exactly the hypothesis `hE` of
`machineDecidedBy_of_rank_exempt`: every exempt configuration outside the
closed set halts or enters it. `utmost rank ... --exempt ... --lean M` emits
the rest (`M_decided_of_exempt`).

How often runs visit the exempt frontier (halting runs only, the halters
lane's `fvp.c`; L = 6, 8, 10, 12 exhaustive, then 200,000 random starts at
L = 16, 24, 40, 64) splits them:

- grows with L, as a counter: most of the 43, e.g. `1LA0LB_1LC0RD_1LA---_0RB1RD`
  R 6, 14, 43, 171; `---1LB_1LA0LC_1LA0RD_1RC1RD` (H6) R 10, 16, 30, 54.
- small and flat so far: `0LA1LB_1RC0LA_1RB0RD_0RB---` L 3, 3, 4, 4 then
  5, 6, 6, 6; `1LA0LB_1RC0LA_0RD1RA_1RB---` L 4, 4, 4, 6 then 7, 6, 6, 6;
  `---0LB_1RC0LD_1RB0RB_0LA1LB` (kind 3's M3) L 5, 5, 6, 6 then 6, 7, 8, 8;
  `---0LB_1LB0LC_1LA0RD_1RD1RC` R 2, 2, 2, 3; `0LB---_1LC0RD_1LB0LA_1LC1RB`
  R 2, 3, 3, 3; `---0LB_0LC1LB_1LA0RD_1RD1RC` R 4, 6, 7, 7.

### 7. A Descent count over (closed set) x (windows): bad cycles everywhere [dead so far]

For bounded visits `Utmost/Descent.lean` is the tool (`ZigzagOne.lean`): a
count over side automata B of its own that never rises and falls at each
marked class. The halters lane's `fcount.c` marks every frontier
configuration, so a glider of the closed set on that frontier is a bad
cycle at once (kind 2: `D` on the right blank). `desc/fprod.c` in the
scratch takes B = (the closed set's automata, from the emitted Lean, via
`desc/lean2a.py`) x (windows: the far K and near J cells), marks E and not
N through the first component (so `hEB` would follow from a projection
lemma, `pL (B.classL l) = A.classL l`, rather than `bridge_spec`, whose
marking may only look at blankness), and checks for a cycle of the class
graph through a marked class.

Every one of the 42 machines whose exempt rank emits has such a cycle at
K/J 1/1, 2/2 and 3/3 on both sides; the six flat ones above also at 4/1
1/4, 6/1 1/6, 6/2 2/6 and 8/1 1/8 (up to 9.4M classes), and kind 2 at
0/0 6/6 and 2/2 6/6. As for the halters' H4, a window does not see what
bounds the visits. Since the count's graph ignores the rank, a window has
to see by itself that a frontier class cannot recur, and on the traced runs
the left frontier of M3 recurs with the word next to it rewritten each time
(`B[0]110110111`, `B[0]0000110111`, `B[0]10100000111`, `B[0]00010101001`,
then `D[0]`, `A[0]` and the halt), which a fixed window cannot follow.

Two more automata families, same result on the three most bounded right
walkers (`0LB---_1LC0RD_1LB0LA_1LC1RB` R at most 3 over 200,000 random
starts of span 16 to 64, kind 2 R at most 3, `0LB---_1LC1RD_1LA0RD_1RB0RC`
R at most 23): near cells on the left with far cells on the right (0/4 4/0
to 0/8 8/0, the walk zone kept on both sides of the head), and windows
times capped counts of the four 2-cell factors (`FC=1, 2`, a locally
threshold testable abstraction). The shortest bad cycle (`CYCLE=1 fprod`)
shows why: on `0LB---_1LC0RD_1LB0LA_1LC1RB` at 2/3 3/3 the left half
`11000` (exact) gets a 0 written onto it and becomes the long state `11~000`
(far 2, near 3), and the step back left out of `11~000` may land on the
exact `11100`, as `111000` also abstracts to `11~000`. The abstraction
writes a 1 that the run never wrote, and the walk then returns to the
frontier. Any family that forgets the middle of the walk zone does this
once the zone outgrows it, and the zone here is the input's garbage, of
any length. What would bound the visits is a regular invariant of the
whole half-tape the walk leaves behind (for this machine: the right sweep
reaches the end only over a solid run of `1`s, and leaves `0101...`
behind), so learned automata (the zigzag lane's `learn.py`, Myhill-Nerode
on observed frontier visits) or a hand invariant are the next try [open].

### 8. Learned automata and quick-halting exemptions: dead [ran]

**Myhill-Nerode on the count itself** (`docket4x2/aside/nerode.c`). If
g(config), the number of later visits to E outside N, were a regular
function, the automata of its Nerode classes (together with the closed
set's class) would pass Descent's check outright: every abstract class
transition is realized by real half-tapes, and g is exact on them. Over
every pair of half-tapes of at most W cells (W = 6 to 12, all four states
and both head symbols, 134M runs at W = 12, under a minute):

| | W | left states (new at W) | right states (new at W) | largest g |
|---|---|---|---|---|
| `0LB---_1LC0RD_1LB0LA_1LC1RB` | 8 | 139 (48) | 64 (19) | 3 |
| | 10 | 266 (59) | 170 (49) | 3 |
| | 12 | 864 (268) | 598 (225) | 4 (`111111100001C[0]`) |
| `---0LB_1LB0LC_1LA0RD_1RD1RC` | 8 | 36 (11) | 164 (64) | 3 |
| | 10 | 73 (20) | 543 (213) | 3 |
| | 12 | 136 (36) | 1689 (645) | 3 |

Neither table closes, and kind 2's right side grows by about 1.6 a cell,
the counter-like processing of section 5's word `Y`. So exact g is far from
regular at these lengths; a Descent count would have to be a coarser upper
bound, and the windows of section 7 are not one. The 1LC0RD walker's
largest g rose from 3 (every random start of span 16 to 64, `fvn.py`,
counting runs that enter N too) to 4 at W = 12, so its visits may not be
bounded at all.

**Quick-halting exemptions** (`docket4x2/aside/hsx.py`, the halters lane's
`haltsoon.py` over the evtc closed set): exempting every frontier pattern
`Q:[s]w.*` / `Q:.*w[s]` (|w| <= 6) whose configurations halt within 100
steps without reading the free half, on the left, the right, or both: no
rank on any of the 43 (3 to 433 transitions left, 20 s each), as for the
halters' five. On these machines the frontier configurations that matter
lead into long walks.

**Larger shapes** on eight of the nearest (`--shapes` with `3:3,4:2,5:1,2:4`
added, `--first-conflicts 400000`, 900 s a try, sweep with and without the
`near` refinement): the four that finished before I stopped the run left 5
to 7 transitions, as at 60 s.

### Where the slice stands

No closure. The judgment after reading the machines: kind 3 (bounded walks)
looked the most tractable and is not, because the walks are bounded only
statistically and over the input's garbage, which no automaton family
tried here can follow; kinds 1 and 2 are counters whose frontier visits
grow with the input (H6 is the halters lane's). The common fact is
section 6: on 43 of the 55 A/AT holes a small rank covers everything but
the steps that lengthen the tape, so what remains on each is one
hypothesis, `hE`, and a proof of it is an argument about how often the run
comes back to the end it grows, which is the measure the growth-induction
and two-segment lanes are after. A Collatz-like machine did not turn up.
