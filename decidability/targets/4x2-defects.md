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
