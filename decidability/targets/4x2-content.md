# (4, 2): the T/AT sides whose visits are counters, measured on content (2026-12-28)

One of about ten parallel lanes. The slice: the seven category-d T/AT sides
with no extent-type measure on their real visits at any K up to 7
(`4x2-growth-induction.md` §2): growth climbs with word length, so they need
a measure on content, not on length. All seven machines are still holes in
`../data/4x2-holes-left.tsv` (111 left at the start):

| # | side | group | tail language |
|---|---|---|---|
| M1 | `---1LB_1RC0LB_0RB0LD_1LA0LD` L | AT | no `00` |
| M2 | `---1LB_0RC1RD_1RB0LC_1LA0LD` R | T | every word |
| M3 | `---1LB_1RC0LD_0RB1RC_1LA0LB` L | AT | no `00` |
| M4 | `0LA1LB_1RC0LA_1RB0RD_0RB---` L | AT | no `000` |
| M5 | `---0LB_1RC0LD_1RB0RB_0LA1LB` L | AT | no `00` |
| M6 | `---1LB_1LA0LC_1RD0LC_0RC0LA` L | AT | no `00` |
| M7 | `---1LB_1LA1RC_1RD0LC_0RC0LA` L | AT | no `00` |

Questions: what numeration each side counts in; a whole-machine rank with that
system's digit pattern (`utmost rank --refine`); failing that, what a content
measure in the side form would need.

Scratch: the session scratchpad, `content/` (`sim.py`, `turns.py` traces,
`sweep.py` a parallel `utmost rank --refine` driver, `tmat.c` remaining time
over all small configurations, `vtime.py` visit times and their Hankel ranks).

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

(nothing yet)

## Log

### 1. Baseline: the plain rank search, and how slow the machines are [ran]

`utmost rank` with no pattern (30 s, 2 threads): no rank on any of the seven.
The closed sets are tiny on six of them (1 left side state, 4 to 6 right,
the right-moving sweeper over blanks): 29 to 36 class transitions left after
3 to 9 levels. M4's closed set is large (18 x 55 side states, 7,920
classes) and 3,154 transitions stay.

Slowest halt over every tape of N cells, every head position and state
(`maxt.c`, 20,000 steps):

| | N = 8 | 11 | 14 |
|---|---|---|---|
| M1 | 51 | 143 | 165 |
| M2 | 78 | 150 | 211 |
| M3 | 61 | 154 | 329 |
| M4 | 28 | 61 | 142 |
| M5 | 53 | 130 | 190 |
| M6 | 51 | 343 | 371 |
| M7 | 54 | 119 | 549 |

Polynomial, not exponential: no counter here runs long. Whatever a rank needs
is not a doubling level for time.

With `UTMOST_RANK_DUMP=1` the 32 transitions M1 leaves are every move of the
machine over the one left state and the four right states, so after four
levels the search finds no level weak on the whole dynamics and strict on any
of it.

### 2. The numerations, read off the tables [hand, ran]

`rec.py` prints each side's visit recursion straight from the table (visits
go left; the R side mirrored): `q(x w) = (q', x' w)` for a move away from the
tail, `q(x w) = r(x' w')` after `(r, w') = q'(w)` for a move into it, where
`r(x' w')` is the state `r` continuing on the cell. `numer.py` measures what
each visit does to the tail read as a number, binary with the near end least
significant, and to its place among the tails in that order. Notation:
`top(u)` is the near cell of `u` (blank 0), and `phi(u) = (1 - top u) u`,
which puts in front of `u` the complement of its near cell; in values
`u -> 2u + 1 - (u mod 2)`, a doubling that keeps the no-`00` language.

On M1, M3 and M6 every way a visit can come back (a move away from the tail)
writes a cell that names the state: `(B, 0)`, `(C, 1)` on M1 and M3, `(C, 0)`,
`(D, 1)` on M6. So on those three the return state is the near cell of the
word left, the visits are functions from words to words, and
`r(0 u) = phi(u)` for the two return states. That is what makes them
readable as arithmetic.

- **M1** `---1LB_1RC0LB_0RB0LD_1LA0LD` L. `B(0w) = 1w`, `B(1w) = phi(B w)`:
  `B` is the successor in `S`, the numbers whose binary has no `00`
  (1, 2, 3, 5, 6, 7, 10, 11, 13, ...); +1 in rank on all 609 tails up to 12
  cells. `D(1w) = phi(D w)`, `D(0w) = K(A w)`, `A(0w)` halts,
  `A(1w) = K(B w)`, where `K(u) = phi(D u)` if `top u = 1` and
  `phi(B u)` otherwise. In values, with `v = succ_S(y)`: `D(2x+1) = phi(D x)`,
  `D(4y)` halts, and `D(4y+2)` is `phi(phi(D(D v)))` (v odd, `D v` even),
  `phi(2 D(v) + 1)` (v odd, `D v` odd) or `phi(2v + 3)` (v even). The
  `D(D v)` is a nested recursion of McCarthy-91 shape: the outer call is on
  the inner call's output, about `n/4` deep in value but as long as the
  parent or longer in cells. `A` and `D` halt on 357 and 293 of the 609
  tails up to 12 cells; where they come back, their change in rank is not a
  constant (+2, +14, +21, +32, ... for `A`; +5, +8, +12, +19, +24, ... for `D`).
- **M6** `---1LB_1LA0LC_1RD0LC_0RC0LA` L. `C(0w) = 1w`, `C(1w) = phi(C w)`:
  `C` is the successor in `S` again (rank +1 on all 609). `B(1w) = C(1w)`;
  `B(0w) = K(A w)`, `A(0w)` halts, `A(1w) = K(B w)`, with `K(u) = phi(A u)`
  if `top u = 1`, `phi(C u)` otherwise. `A` and `B` are a mutual recursion
  over the successor.
- **M3** `---1LB_1RC0LD_0RB1RC_1LA0LB` L. `B(0w) = 1w`, `B(1w) = phi(D w)`,
  `D(1w) = phi(B w)`, `D(0w) = K(A w)`, `A(0w)` halts, `A(1w) = K(B w)`, with
  `K(u) = 1u` if `top u = 1`, `phi(D u)` otherwise. Down a run of 1s `B` and
  `D` alternate, so `B` is the successor in `S` when the run of 1s at the
  near end is even (377 of 609 tails, +1) and on an odd run calls `K(A w)` at
  the first 0.
- **M7** `---1LB_1LA1RC_1RD0LC_0RC0LA` L. `C(0w) = (D, 1w)`,
  `C(1w) = c0(C w)` with `c0(C, u) = (D, 1u)`, `c0(D, u) = (C, 0u)`: `C` is
  the successor in `S` (+1 on all 609). But `B(1w) = (C, 1w)` comes back in
  `C` over a 1, so the state carries a bit beyond the near cell: `B(0w) =
  c1(A w)`, `A(1w) = c1(B w)`, `D(1w) = c0(A w)`, `A(0w)` halts,
  `c1(C, u) = C(1u)`, `c1(D, u) = c0(A u)`. `B` leaves 376 of 609 tails as
  they are (rank +0).
- **M5** `---0LB_1RC0LD_1RB0RB_0LA1LB` L. `C` always comes back `B`, flipping
  its cell (`C(0w) = (B, 1w)`, `C(1w) = (B, 0w)`); `B(0w) = (C, 1w)`,
  `B(1w) = c0(D w)`, `D(0w) = c0(A w)`, `D(1w) = c1(B w)`, `A(1w) = c0(B w)`,
  `A(0w)` halts, with `c0(B, u) = (C, 1u)`, `c0(C, u) = (B, 1u)`,
  `c1(B, u) = B(1u)`, `c1(C, u) = (B, 0u)`. `B` is +1 on 377 of 609 (the
  words `0w`) and the rest goes through `D`.
- **M4** `0LA1LB_1RC0LA_1RB0RD_0RB---` L, tails with no `000`.
  `A(0w) = c0(A w)` (A goes down through 0s, and down the blank for ever:
  an escape), `A(1w) = c1(B w)`, `B(0w) = (C, 1w)`, `B(1w) = c0(A w)`, with
  four return states `(B, 0)`, `(B, 1)`, `(C, 1)`, `(D, 0)` and `D(1w)` the
  halt. `B` is +1 in rank on 504 + 149 of the 1,104 tails up to 11 cells;
  `A` +1 on 274.
- **M2** `---1LB_0RC1RD_1RB0LC_1LA0LD` R, every word a tail (mirrored:
  `---1RB_0LC1LD_1LB0RC_1RA0RD`). `D(0w) = (A, 1w)`, `D(1w) = (D, 0w)`: `D`
  toggles the near cell (+1 on even, -1 on odd, on all 4,096 words up to 12
  cells). `C(1w) = (C, 0w)`; `A(1w) = (B, 1w)`, `A(0w)` halts;
  `B(10v) = (B, 11v)` (+2), `B(11v) = (D, 00v)` (-3), and `B(0w)`,
  `C(0w)` go through each other on the cell below. Two-cell digits, near
  pair first: `10 -> 11` is +1 in a pair, `11 -> 00` a carry.

So: five of the seven (M1, M3, M5, M6, M7) count in `S`, binary with no `00`
read from the near end (the complement, digit by digit, of the Fibonacci
system's no-`11` words), with one visit the successor on all tails or on the
even-run ones; M4 counts in the no-`000` words, M2 in two-cell digits. In
every one, the other visits are not "add a constant": they are compositions
of the successor with themselves, and on M1 the composition nests.

### 3. Ranks with digit patterns: none [ran]

`sweep.py` (`utmost rank --refine`, 2 threads a try, 4 tries at once):

- 182 tries, 20 s each: on each of the seven, 13 digit blocks (`1|10` the
  no-`00` words, `1|10|100` no-`000`, `10`, `01`, `1.`, `.1`, `11|0`, `1|00`,
  `1|01`, `0|01`, `0|10`, `1|011`, `1|110`) as `(D)*` on the left and the
  reversed block on the right. No rank; the counts left only grow with the
  class count (M1: 32 plain, 34 to 115 refined).
- M1, 8 tries at 60 s: the no-`00` left automaton times windows of two or
  three cells on either side, or times parity patterns on the right
  (`(00)*1`, `(10)*1`, `0*1`). No rank: 32 to 96 left after 4 to 17 levels.
- M2, 9 tries at 30 s: two-cell digits `(1.)*`, `(.1)*`, `(11|10|01|00)*`
  on either side or both. No rank: 35 to 214 left.

Why I expect no pattern to do it on M1 [hand]: a rank restricted to the
configurations where a visit starts (the head on the top cell of the tail,
the right half fixed) is, for each right half, a lexicographic list of
N-rational functions of the tail (a weighted automaton over the side
automata), and it has to fall from every visit to each of its sub-visits,
which come later. So a rank gives a rational content measure on the real
call graph of the side, and section 4 finds none of the natural ones there.
That is a necessary condition, not a proof that none exists.
