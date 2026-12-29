# (4, 2): gliders 2, T20 and T19 by hand (2026-12-29)

The gliders2 lane. Targets: T20 `1LA0RB_1LC1RA_0LD---_1LA0LC` (AT), then T19
`1LA0RB_1LC1RA_0LD---_0RA0LC` (AT), then T24 `1LB---_1LC0RD_0LB1LA_1RB0RB`. Both of the first
two rank over evtc's closed set with a wall exemption (`4x2-family2.md` §2-3), so each is a rank
plus `hE`. Output: modules under `lean/Decidability/M4N2/Gliders/`, a root
`lean/GlidersBatch.lean`, rows in `../data/4x2-gliders-proved.tsv`. Scratch scripts are in the
lane's scratchpad (`gl2/`).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing yet.

## Log

### 1. Passes, and what E is [hand] [ran]

T20: `A0 -> 1LA`, `A1 -> 0RB`, `B0 -> 1LC`, `B1 -> 1RA`, `C0 -> 0LD`, `C1` halts, `D0 -> 1LA`,
`D1 -> 0LC`. family2's ten phase rules compose into three passes (tape order, left to right):

- **Z pass** (right-moving, `B` at a chunk start): reads chunks `1 0^j 1` and writes each as
  `0^j 1 0` (`j = 0` is the unzip `11 -> 10`, `j >= 1` a launch and glide). At a chunk boundary
  that reads `0` it writes `1` and turns left. A chunk that never closes is the right glider.
- **W pass** (left-moving, `C`): reading leftward, `C` on `1` halts; `C` on `0` and `D` on `1`
  erase both and go on; `C` on `0` and `D` on `0` write `1 0` (`D`'s cell 1) and start F.
- **F pass** (`A` leftward): fills zeros with 1s; at a 1 it writes 0 and starts a Z pass on the
  cell to its right. On the blank left half it is the left cycler.

So a Z pass from `z` pairs the 1s `a_1 = z < b_1`, `a_2 = b_1 + 1 < b_2`, ... and leaves 1s at
each `b_i - 1` and at the turn cell `b_m + 1`. E (`B:.*[.]1`, the exemption that ranks) is a Z
pass reaching the wall: E1 when the last chunk ends on the wall (the wall moves one cell right),
E0 when the pass turns on the cell before it.

Fates from E [ran] (`gl2/survey.py`, all words to 20 cells): halt, the left cycler, the right
glider, or a **wall cycler** that is not the glider: `B:.*010000[1]1`, period 21, shift 1, the
block `1 0000 [B1] 1` moving right through blanks and visiting E every period (in evtc's set).
T19's is `1 000 [B1] 1`, period 19. Counting E visits before the run settles (the wall cycler's
own visits not counted): at most 3 at 12 cells, 4 at 16, 4 at 18, 5 at 20 for T20; 5 at 16
for T19; hill-climbing finds 5 at 30 and 60 cells. So the visit count is not a constant; it
grows slowly with the word.
