# (4, 2): the crawlers of triage family 5 (2026-12-29)

One lane of several. Targets, the seven of `4x2-triage.md` family 5, whose
leftover transitions (evtc set, both frontiers exempt) sit at one right-end
word:

| # | machine | group |
|---|---|---|
| T1 | `---0LB_1LC1RD_1LA1LD_1RB0RB` | N |
| T4 | `---0LB_1RC0LD_1LA0RB_1RD0LC` | N |
| T5 | `---0LB_1RC1RD_0RC1RB_1LA0LD` | T |
| T8 | `---1LB_1RC1LD_1RD0RB_0LA0LB` | AT |
| T17 | `1LA0LB_0LC---_0RA1RD_1LD0RC` | T |
| T18 | `1LA0LB_0LC---_0RD0RA_1RC0RC` | T |
| T27 | `1LB---_1RC1LD_0RD0RC_1LA0LB` | N |

Marks: [ran], [hand], [read], [lean], [open], [dead]. Tools in
`../docket4x2/crawlers/`.

## Collatz watch

None met. All seven are bouncers whose passes are crawls (sections 1 and 3); nothing in
their traces counts.

## Where it stands

No closures. Plain sweep ranks, refined sides of every kind tried, larger levels, Span
with the closed set marked, and the window test at larger windows all fail, and the failures
are proved rather than timed out. What a proof seems to need is a level that pays for the
outer turns of a bounce from the junk it eats there, so a reader that tells unprocessed tape
from tape a pass has rewritten (on T18, from the `10`/`100` and `0111`/`01111` forms) and
knows which pass the zigzag is in.

## Log

### 1. First pass: plain ranks, and T18 in macro form [ran, hand]

Plain sweep ranks over each machine's evtc set (`../docket4x2/triage/rkd.sh SPEC plain
--sweep --threads 1 --time-limit 60`, no exemption): T18 8 left (2x2 sides), T4 59 (10x8),
T5 59, T8 36 (13x11), T17 122, T1 1,607, T27 1,661. In a sweep rank only the steps before a
turn need a strict level (`rank::sweep_ok`), and that is where the leftovers sit: on T18
they are exactly the zigzag's two inner turns, `B0 -> 0LC` and `C1 -> 0RA`.

Refining T18's sides by windows, the far-end phase mod 2 or 3 or the run residue mod 2
(`../docket4x2/crawlers/sides.py`, `rk.sh`): 16 to 443 left, worse as the automata grow.

**T18 as two modes** [hand, checked by simulation]. `C(p)`: while `c_p = 0`, flip `c_{p+1}`
and `p += 2`; then erase `c_p` and go to `A(p+1)`. `A(p)`: while `c_p = 0`, write 1 and
`p -= 1`; then erase `c_p`, halt if `c_{p-1} = 1`, else `C(p-2)`. (`B` only checks a cell;
`D` is the flip.) The escapes are `C` past the right end and `A` past the left end. A right
pass turns dense stretches (`0111`, `01111`, runs of 1s eaten three cells a cycle,
`111 -> 100`) into sparse ones (`10`, `100`); a left pass turns sparse back into dense.
Both passes are crawls (net drift about 2 cells per 3 rounds right, 4 to 5 a round left),
so in both the sparse form is left of the zigzag and the dense form right of it.

- The exact remaining time (steps to halt or to enter N) has full Hankel rank on T18
  (4, 8, ..., 64 for words to 6 cells; `hankel.py` in the lane scratch): no level computes
  it.
- An LP for a potential over macro rounds of 1,700 sampled runs, with counts of windows of
  1 to 5 cells on each side and a window of up to 9 cells at the head: infeasible, and the
  lexicographic version stalls after one level. The Farkas certificate mixes forward
  rounds of a right pass with rounds of a left pass, whose window counts cancel. So the
  transient is a bouncer whose sweeps are crawls, and a rank needs a level that pays for
  the outer turns, as the triage said of T1.

Worst case over hill-climbed starts (`slowsearch.py`, scratch): T18 276, 538, 996, 1,080
steps at spans 20, 40, 60, 80; T4 311, 818, 1,855, 2,420; T8 216, 731, 975, 1,859.

### 2. Span with a closed set: infeasible over windows [ran, dead so far]

`Utmost/Span.lean` already takes a marked set `N` (its checks skip steps into or out of a
marked class), and a potential that never rises does not have to pay for a bounce, only
for the tape's growth. The span survey's `x` column (farthest a halting run goes past its
word, L = 4 to 10) is small on five of the seven: T18 1, 1, 2, 2; T17 2, 2, 2, 3; T8 3,
4, 5, 5; T4 4, 5, 5, 5; T5 2, 2, 4, 7. `../docket4x2/crawlers/spann.py` is the LP of
`spancert.py` over the product of the evtc set's automata with `sides.py` features, `N`
marked. Infeasible on T18 for `c`, `w1` to `w5`; on T4, T8 and T17 for `c`, `w1` to `w3`.
The slack sits on the steps that lengthen the tape: on T18 `C:..1[1]` stepping right onto
the blank (then `A0 -> 1LA` writes there) and `B:[0]1` stepping left onto it. Something
has to pay for that cell, and what does in the real runs is the junk the bounce eats at
its far turn, which far-end windows cannot tell from processed tape.


### 3. Phase, stretch and token readers; bigger levels; the window test [ran, dead]

**Readers, all worse than the plain sides.** Over the evtc sets, `--sweep`, 30 to 60 s:

| sides (both) | T18 (plain 8) | T4 (plain 59) | T8 (plain 36) |
|---|---|---|---|
| period 4 from the far end, `p4`, `w1.p4`, `w2.p4` | | 752, 752, 1,416 | 663, 663, 663 |
| run residue mod 4, `r4` | | 163 | 63 |
| `bdom.py` stretches `d1.3`, `d1.3.f`, `d2.3.f` | 130, 179, 4,041 | 135, 135, 7,982 | 89, 136, 8,767 |
| stretches of `0111` / `1011` / `100` | 264 / 264 / 474 | 2,061 / 2,061 / 135 | 156 / 156 / 101 |
| tokens (`tokens.py`) `t2.1.-`, `t2.2.-`, `t3.1.1`, `t3.2.-`, `t4.1.1` | 195, 318, 263, 1,259, 412 | | |

(`sides.py` now takes `tK.E.G` for a token automaton and `d<variant>` for a `bdom.py` one.)
Nearly all of these searches stopped before their time limit, the SAT search having shown
for each shape that no further level exists. Choosing levels greedily loses nothing (a level
that was weak on more live transitions stays valid on fewer), so these are facts about the
abstractions: over these sides there is no sweep rank of the default shapes.

**Bigger levels on T18.** Over its 2x2 sides with `--shapes` up to `8:2`, the search proves
in 20 to 60 s that no level is strict on any of the last 8 transitions (10 when the first
level is taken at a larger shape). So on T18 the obstruction is the abstraction, not the
dimension or the entries of the levels. Refined sides with shapes up to `6:1` (and `4:2`)
leave the same: `w1` 16, `p2` 24, `r2` 31, `w2` 39 (57 at the default shapes), each search
ending in a proof that no further level exists.

**The window test at larger windows** (`Utmost/Window.lean`, case C7; the class route tries
radius up to 3). A Python version in the lane scratch (`win.py`: the node graph with returns
from either side, the test failing when a crossing edge lies inside a strongly connected
component outside the in-window loops) fails on T18 at every size, mirrored or not, with 3,
5, 12, 34, 103 bad nodes at `(a, b) = (0, 0), (1, 0), (2, 1), (3, 2), (4, 3)`. As expected
of a bouncer: its passes rewrite a window dense to sparse and back, and a return in any state
with the window as left closes the cycle.

**Measurements** (random words, 20,000 per length, lane scratch `over.c`, `cross.c`,
`turns.c`). A halting run hardly leaves its word: the largest overshoot over lengths 10 to
300 is T18 2, T17 4, T4 5, T8 5, T5 7, flat in the length. The most crossings of one boundary
in a halting run, at lengths 10, 30, 100, 300: T18 6, 32, 40, 44; T8 11, 28, 42, 46; T5 41,
48, 50, 54; T27 28, 71, 75, 81; T4 16, 41, 66, 112; T17 9, 34, 74, 190; T1 42, 74, 122, 118.
T18's runs that enter the evtc set grow the tape by at most 7 cells first (length 40, 3,000
runs). In T18 both passes look alike from the tape (the sparse form left of the zigzag and
the dense form right of it in either direction), so a level that falls at every turn of the
zigzag has to know which pass it is in, which the far-end automata tried here do not see.

### 4. Span bounds on halting runs are not constants for T4, T5, T8, T27 either (lane crawlers5, 2026-12-29) [ran]

`Utmost/SpanBound.lean` takes any computable `W q t`, and T18 closed with `W = len + 3`. The
question for the others was whether their halting runs also stay within a constant of the
start. Random words say yes (overshoots flat in the length, §2 and `4x2-crawlers2.md` §1),
but on T17 they miss the long left parts that pay for growth (`4x2-t18.md` §15: 2, 4, 6 at
left parts of 0, 16, 35 cells). So the probe here is adversarial: `crawl5/lz.c SPEC q BL BR`
starts state `q` on cell 0 with the cells of `[-BL, BR-1]` chosen when first read (a DFS over
every word of the window, pruned by what the run reads) and reports the largest overshoot of a
halting run past each end. One side is kept at 3 cells, the other grows; the overshoot is
measured on the short side, the one the long side would have to pay for. Max over the four
start states:

| machine | left overshoot, right part 8 / 12 / 16 / 20 (22) | right overshoot, left part 8 / 12 / 16 / 20 (22) |
|---|---|---|
| T4 | 4 / 5 / 5 / 5 | 2 / 2 / 3 / 3 |
| T5 | 6 / 6 / 8 / 8 (8; 3, 6 at 6, 8) | 1 / 1 / 1 / 1 (1, also at 32) |
| T8 | 4 / 4 / 5 / 6 | 2 / 2 / 2 / 2 |
| T27 | 8 / 10 / 13 / 15 | 3 / 3 / 4 / 4 |
| T17 (for comparison) | 0 | 2 to `|S| = 15`, 4 at 16–34, 6 at 35–48 |

Every growing entry rises with the other side's length: T27's left about linearly (0.6 cells
of overshoot per cell), T5's in steps at 8 and 16 cells (log-like, as T17's), T4's and T8's
slowly. The two that stay flat over this range, T5's right (1) and T8's right (2), are the
kind T17's right looked like below 16 cells, so flat here is weak evidence. So none of the
five is known to have a constant span bound on halting runs, and the SpanBound route for
them needs a `W` that grows with the start, paid for by consuming the far side. T18 is the
exception, because its growth needs a last-run parity that passes preserve. [ran]
