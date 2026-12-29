# (4, 2): six holes where every sampled run halts (2026-12-28)

The halters lane. The span lane's survey (`4x2-span.md` §4,
`../data/4x2-span-survey.tsv`) found six holes on which every run from a word
of 4 to 10 cells halts within 100,000 steps, and quickly; the rank search,
the span lane's potentials and the counters lane's digit patterns find
nothing on them. The defects lane (`4x2-defects.md` §1, §7) has two of them
as its machines 1 and 2.

| name | machine | group | span kind |
|---|---|---|---|
| H1 | `---0LB_1LC1LB_1RD0RA_1LB0RC` | N | lin (defects' machine 1) |
| H2 | `---1LB_0LC0LB_1LA0RD_1RC1RD` | AT | lin (the docket's CounterC) |
| H3 | `---1LB_1RC0LD_1LD0RB_0LA0LC` | N | lin (defects' machine 2) |
| H4 | `0LB---_1LC1LB_1RD0RD_1LA1RC` | N | lin |
| H5 | `---0LB_1LC1RB_0LD1RD_1LA0RB` | A | sup |
| H6 | `---1LB_1LA0LC_1LA0RD_1RC1RD` | A | sup |

All six are still in main's `4x2-holes-left.tsv` (115, at `ba60f88`).

Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/halters/`
(`hw.c`: slowest halt over every word of L cells, every head cell and state;
`tr.py`: aligned traces).

Marks: [ran] measured, [hand] by inspection or argument, [read] read in a
source, [lean] in Lean, [open], [dead].

## Collatz watch

(none met yet)

## Log

### 0. Longer inputs: still no run that fails to halt [ran]

`hw.c`, every word of L cells, every head cell, every start state, cap
10^6 to 10^8 steps. Slowest halt, the farthest the head goes past the word,
and the start that reaches it:

| | L = 8 | 12 | 14 | 16 | 18 | 20 |
|---|---|---|---|---|---|---|
| H1 | 419 / 11 | 605 / 12 | 843 / 14 | | | |
| H2 | 88 / 6 | 207 / 8 | 226 / 8 | | | |
| H3 | 106 / 6 | 236 / 11 | 302 / 12 | | | |
| H4 | 595 / 12 | 849 / 13 | 1080 / 16 | | | |
| H5 | 159 / 8 | 1128 / 33 | 1207 / 32 | 3714 / 65 | 12798 / 129 | 13079 / 128 |
| H6 | 182 / 16 | 1380 / 54 | 3296 / 86 | 9607 / 150 | 25172 / 246 | 90168 / 470 |

No start of any of these spans fails to halt. H5's excursion doubles every
three cells, on `C:(110)^k 11[1]` (65 at k = 5, 129 at k = 6): exponential
space, so "sup" understates it. H6's grows by about 1.6 to 1.9 every two
cells, its worst starts `D:[1]1...` with runs of 1s split by single 0s.

On long random words (`hw.c` mode 1, 300 words of 32, 48 and 63 cells, cap
10^8) H1 to H4 stay small (slowest 1,520, 1,715, 3,105 and 1,883 steps) and
H5 and H6 do not: H5 takes 92,909,711 steps on a word of 63 cells and five
of its starts there outlast the cap; one of them,
`C:011110111011101101101100011000[1]01111010001011010100001100011101`,
halts after 170,635,530 steps with an extent of 16,048 cells (`one.c`). H6
takes 2,173,126 on a word of 32. So H5 and H6 are not quick halters at all:
they are exponential, and the span survey's L <= 10 hid it. On
`C:(110)^k 11[1]` H5's extent is 14, 25, 44, 79, 146, 277, 536, 1051, 2078,
4129 for k = 1 to 10 (differences `2^(k+2) + 3`) and its time about 0.66
times the extent squared.

The most the head goes past the word, over every start of L cells
(`hw2.c`), L = 4, 8, 12, 16, 20:

| | | | | | |
|---|---|---|---|---|---|
| H1 | 7 | 11 | 13 | 17 | 19 |
| H2 | 4 | 6 | 8 | 10 | 12 |
| H3 | 5 | 9 | 13 | 17 | 21 (`B:(10)^k[0]`) |
| H4 | 14 | 14 | 14 | 16 | 19 |

### 1. The obstruction is at the frontier [ran]

`utmost rank SPEC --exempt 'ABCD:.*[0]' --exempt 'ABCD:[0].*'` (the rank
need not fall at a step from a configuration with the head on a blank beyond
the support, on either side): ranks at once, with no refinement, for H1 (7
to 9 levels), H2 (3 to 6), H4 (4 to 7), not H3. One side at a time
(`--sweep`):

| | exempt right frontier `ABCD:.*[0]` | exempt left frontier `ABCD:[0].*` |
|---|---|---|
| H1 | 5 left | 5 left |
| H2 | **rank** (3 levels, 1x2 side states) | 3 left |
| H3 | 7 left | **rank** (4 levels, 2x1 side states) |
| H4 | 5 left | 5 left |

So on these four everything between frontier visits is ranked by tiny
automata; what no rank handles is the step that lengthens the tape. The
visits to each frontier per run, the most over every start of L cells
(`fv.c`, L = 4 to 14):

| | left | right |
|---|---|---|
| H1 | 7, 8, 11, 11, 13, 15 | 5 throughout |
| H2 | 3 throughout | 4, 4, 6, 6, 6, 8 |
| H3 | 4 throughout | 5, 7, 9, 11, 13, 15 |
| H4 | 14, 14, 14, 14, 14, 16 | 6, 6, 6, 7, 7, 7 |

H3 is then the shape of `Decidability/M2N3/ZigzagOne.lean`: a rank with the
left frontier exempt, and a count over side automata (`Utmost/Descent.lean`)
that never rises and falls at each left-frontier step, possible because the
left frontier is visited at most a bounded number of times.
