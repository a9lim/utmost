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

(nothing yet)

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

