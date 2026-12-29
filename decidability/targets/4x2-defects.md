# (4, 2): the N machines that move a defect, and ranks that aren't linear (2026-12-28)

The slice: the 30 group-N machines the everywhere lane left
(`4x2-everywhere.md` §8): 6 halt from everywhere, 21 halt or end in a
translated cycler after bouncing, 3 slow halters. The question: a rank that is
lexicographic or piecewise, with a coordinate that resets at the turn while a
higher one falls, and whether `Rank.lean`'s format carries it.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[dead] tried and broke. Scripts: `../docket4x2/df*`. Scratch: the session
scratchpad, `def/`.

## Log

### 0. The 30, and two tools [ran]

`dfworst.c`: every tape of `L` cells, every head position and state, the
slowest halt (C, seconds for `L = 16`). `dfntr.py`: a trace with the tape
*normalized*, each cell XOR its position's parity, as `.`/`#` with the head a
letter (upper case on `.`), every step or only at turns; an alternating
stretch reads as a solid block, a defect as a block boundary.

Slowest halts over all tapes of `L` cells (the six that halt from everywhere):

| machine | L=6 | 10 | 14 | 16 |
|---|---|---|---|---|
| `---0LB_1LC1LB_1RD0RA_1LB0RC` | 254 | 425 | 842 | 1088 |
| `---1LB_1RC0LD_1LD0RB_0LA0LC` | 66 | 179 | 301 | 512 |
| `---1LB_1RC0LD_1LD0RB_1RB1LA` | 114 | 164 | 257 | 275 |
| `---1LB_0LC0RA_0RD1LA_1LC1RD` | 147 | 621 | 2535 | 5092 |
| `---1LB_1LC0RA_0RD0LA_1LA1RD` | 120 | 498 | 2028 | 4073 |
| `0LB---_1LC1LB_1RD0RD_1LA1RC` | 594 | 663 | 1079 | 1198 |

### 1. Machine 2, `---1LB_1RC0LD_1LD0RB_0LA0LC`, in normalized form [hand] [ran]

With `u = c XOR parity`, an alternating stretch is a run of constant `u` and a
defect is a *wall* (two equal raw neighbours = a `u` boundary). Relative to a
polarity `π` (the value being swept) the machine is a run sweeper:

- `B[π]`: `u=π` → write `1-π`, R, `C[π]`; `u=1-π` → write `π`, L, `D[π]`.
- `C[π]`: `u=π` → write `1-π`, R, `B[π]`; `u=1-π` → write `π`, L, `D[1-π]`.
- `D[π]`: `u=π` → write `1-π`, L, `C[1-π]`; `u=1-π` → write `1-π`, L, `A[π]`.
- `A[π]`: `u=1-π` → no change, L, `B[1-π]`; `u=π` → halt.

Every pass flips the run it sweeps, so the run behind the head merges with what
it swept; the turns are four local dances. At the left end of a run: the `C`
turn eats 1 cell of the run beyond, the `D` turn eats 3, consumes a run of
length 2 (and one cell of the next), or halts on a run of length 1. At the
right end: the `C` turn eats one cell of the next run (in the blank, whose
normalized form is `.#.#`, the block grows by 2 a round); the `B` turn absorbs
the next run and leaves a new wall 4 cells inside the swept block, which
becomes the next left turn point (the "turn point jumps right" of the slow
runs). The macro rank I had in mind, (right-junk runs, length of the next run,
position of the block's left wall, phase, distance to the turn), is not
monotone on all configurations: a 15-step right-moving glider
`11[0]01` → `011[0]01` (C reading 0, period 15, shift +1) turns a run of 1s
into 0s and keeps the wall count level, and it is real, not an artifact of the
abstraction (checked by hand). So the rank needs more regimes than the bounce.

### 2. `dflp.py`: LP over position features [ran] [dead for now]

`dflp.py` (here) is `evlp.py` with, for each event set `S` (walls, ones,
zeros), the count `c_S`, the reset counter `d_S`, a copy `p_S` (cells before
the last `S` cell, counted from the far end: where the nearest wall is) and
`y_S` (the gap between the last two `S` cells: the length of the next run),
all linear with 0/1 entries, so still `Rank.lean` levels. Side automata `nb`
times the nearest 1 to 6 cells (`n1`..`n6`, `n4`-`n6` added here). On
machine 2 every combination stops after 1 level. The obstruction, found by
Bellman-Ford on the live class graph with the level "walls on the right"
(and "walls on both sides"): positive cycles, and with `n4` the 15-step glider
above. A linear level with constant coefficients on a strongly connected live
graph is a potential plus fixed feature weights, so any class cycle that gains
walls kills it.

`utmost rank` with the nearest 4 cells refined (16 x 16 side states): 17
levels, 601 transitions left, 10 s.

### 3. Prior art from the coordinator [read]

Yokoyama's reversible (4, 2) (`yokoyama-lab/small-machine-zoo` a5f5344)
decides every reversible (4, 2) machine from every finite tape with "a
potential, defined through finite automata that read the two halves of the
tape, that does not increase until the machine halts or reaches a situation
from which it never halts. This bounds the tape." That is weaker than a rank
(non-increasing, not falling) and the decider is bounded simulation with cycle
detection; it needs the tape to stay bounded, which the defect machines
(growing by 2 a round) don't, but the counters (machines 4, 5) nearly do.
