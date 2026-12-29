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

Probes: `../docket4x2/content/` (listed at the end).

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

Nothing Collatz-like (section 6): every map met is a counter's successor composed with itself.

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
- M2, 20 more at 30 s (`jobs4.tsv`, `res4.tsv`, `res4s.tsv` with `--sweep`): period-3 digit blocks on the right (`(1..)*`, `(.1.)*`, `(..1)*`, `(100|110)*`, `(001|011)*`, `(...)*1.*`) and the counters' frame patterns (`A:.*[0]1*011(111)*0.*`, its mirror). No rank: 48 to 177 left. Stripping the near-end run of 0s as the alternating fill a `B`/`C` descent writes (`meas.py` modes `f0`, `f1`) misses 10 edges at 15 cells, against 6 for the plain value.

Why I don't expect a pattern to do it on M1 [hand]: a rank restricted to the
configurations where a visit starts (the head on the top cell of the tail)
is, for each right half, a lexicographic list of N-rational functions of the
tail (a weighted automaton over the side automata), and it has to fall from
every visit to each of its sub-visits, which come later; a sub-visit's right
half is the parent's with the top cell in front. So a rank gives a rational
content measure on the real call graph, one that may also read the stack of
open cells on the right. Section 4 finds none of the natural ones that ignore
the stack. That is a necessary condition, weakened by the stack, and not a
proof that no rank exists.

### 4. Content measures on the real call graph [ran]

The real call graph of a side: nodes (state, tail), an edge from a visit to
each sub-visit of its top cell's process, on the word below at that moment
(`edges.py`, `meas.py`; visits that escape or don't resolve left out, the
blank word left out as a simulated base case). A measure has to fall along
every edge, except into a lower stratum. `meas.py` tries every assignment of
strata to the visit states and, per state, one of: the value (binary, near
end least significant), the value after stripping the near-end run of 1s or
of 0s (the stripped run's length as a tie-break), or (ext, value). With base
`lambda` in place of 2 (1.5 to 6, `lam.py`) nothing changes on M1.

| | cells | edges | fewest edges the best measure misses | example (cells far end first) |
|---|---|---|---|---|
| M1 | 16 | 13,070 | 0 (A value, B value, D value past its run of 1s) | |
| M1 | 21 | | 8 | `D:110111101110101010 -> D:1110110101101010101` |
| M1 | 23 | | 22 | children grown by 2 cells past the parent's tail |
| M2 | 13 | 13,977 | 2 | `B:100100000000 -> B:100100100010` |
| M3 | 16 | 10,225 | 40 | `A:1011011011 -> D:11011101110` |
| M4 | 14 | 8,797 | 31 | `A:111110011 -> A:1001110011` |
| M5 | 16 | 9,871 | 26 | `D:1011 -> D:1111` |
| M6 | 16 | 13,185 | 72 | `A:1011101 -> A:10111101` |
| M7 | 16 | 10,525 | 18 | `A:110110101 -> A:111011101` |

So value is the right kind of measure on M1 as far as 16 cells (the parent
is about twice its tail, which pays for one cell of growth), and fails as
soon as a first sub-visit grows its word by 2 (from 18 cells on), as
growth-induction §1 measured. On M1 the failing edge is always
`D(0x) -> D(A x)` with `A x` grown past `x` by 2 at the far end; 21 of the 22
children at 23 cells then halt (the cascade reaches the far end again in
`A`). On the other no-`00` sides the value fails on short words already.

The call graph is a DAG and its height (the longest chain of calls below a
visit, `height.py`) is about `ext + 6` on M1 up to 18 cells, so a measure of
size `ext` exists; but `height - ext` is not regular (its Nerode classes from
either end grow like the Fibonacci numbers, `potreg.py`), and no K-cell key
or tail-DFA class determines it (growth-induction §2).

On M2 (the one group-T machine of the seven, so its R side is all that is open) the misses stay few: 2 of 13,977 edges at 13 cells, 6 of 57,443 at 15 (`FIX=B0C0D0:v,s1,s1 meas.py ... R 15 all`). All six are a third sub-visit of `B` on a word ending (near end) in a long run of 0s, which `B` and `C` descend alternately, `C` writing a 1 on every other cell (`B:100100000000 -> B:100100100010`, far end first), so the word comes back heavier than it went in. That is the side where a value-type measure is nearest to holding.

On M4 an edge `A:10011 -> A:10011` is a nested repeat: `A` on `10011` is a
translated cycler going left, period 11 (an escape, which Extent leaves out).

### 5. Why tables over classes can't follow these visits: the outcomes aren't regular [ran]

`outreg.py`: for each visit state, the outcome on every tail up to N cells
(halt, or the state it comes back in) as a function of the word, and the
number of distinct rows when the rows are the near-end prefixes of k cells
and the columns every far-end continuation. A regular outcome has a bounded
row count.

| side | the successor visit | the others, k = 1, 2, ... |
|---|---|---|
| M1 (N = 18) | `B`: 2 3 4 5 5 5 5 5 5 5 | `A`: 2 3 5 7 9 12 16 22 30 39; `D`: 2 3 5 8 13 19 28 38 50 64 |
| M3 (N = 16) | | `A` ... 20, `B` ... 20, `D` ... 24 at k = 9 |
| M5 (N = 16) | | `A` ... 17, `B` ... 18, `D` ... 24 |
| M6 (N = 16) | `C`: ... 5 5 5 5 5 | `A` ... 17, `B` ... 16 |
| M7 (N = 16) | `C`: ... 5 5 5 5 5 | `A` ... 19, `B` ... 19 |

The successor is regular with five classes; whether any other visit halts,
and in which state it comes back, still separates new classes at prefix
length 9 or 10 (and the counts are low bounds, since the longer prefixes have
fewer columns). The visit times of `A` and `D` on M1 have Hankel ranks 2, 4,
7, 12, 16, 22, 28 and 2, 4, 7, 12, 20, 26, 36 for prefixes of 1 to 7 cells
(`vtime.py`), against a constant 4 for `B`: they are not weighted-automaton
functions either. So a certificate that gives each class of a finite
automaton a set of outcomes (Extent's table, or any refinement of it by
windows, far-end cells or what a first sub-visit left) has to merge words
whose outcomes differ, and on these sides the merged outcomes compose into
growth that never happens: the pumping that catd §3 and growth-induction §3
found is this. A finer table postpones it; on M1 the recursion
`D(4y+2) = phi(phi(D(D(succ y))))` puts one visit's output in as the next
visit's input, which is the McCarthy-91 shape, and no finite abstraction of
`D` is exact.

### 6. Answers, and what a Lean family would need [open]

1. **Numerations.** Five of the seven count in `S`, binary with no `00`
   from the near end (M1 and M6 with a successor on every tail, M3 and M5 on
   the even-run or `0`-topped tails, M7 with a pass-through state on top);
   M4 in no-`000` words; M2 in two-cell digits (`10 -> 11`, `11 -> 00` and
   a carry). The successor is regular and easy; every other visit is a
   composition of the successor with the visits themselves, not a constant
   added (section 2).
2. **A rank with the digit pattern.** None: 219 tries over seven machines
   (section 3). The SAT search stops with the whole dynamics of the machine
   left on the classes, and the obstacle is the nested visits, not the
   digits: on the left the no-`00` automaton is what the rank already sees
   as weights. A whole-machine rank needs a rational measure on the call
   graph (section 3's argument), and the natural ones break (section 4).
3. **A family.** No module written. What one would need, from sections 4
   and 5:
   - a measure that is the value of the word, not its length (on M1,
     value with `D`'s near run of 1s stripped holds on every edge to 16
     cells, where every extent measure has already failed);
   - and a way through the edges where a first sub-visit grows the word by
     2 or more at the far end, which value cannot pay for. On M1 those
     children nearly all halt, so a stratum of visits proved to halt by
     another argument would take most of them, but "D halts on this word"
     is not regular (section 5; nor is it decided by the far-end cells:
     every 4- to 8-cell far-end prefix has `D` halting on 30 to 45 percent
     of its words, `farhalt.py`, `fargrow.py`).
   - Since the outcomes are not regular, the only exact description of the
     visits is arithmetic in `S`: a per-machine proof of the recursion of
     section 2 and its termination, with an output bound for `D` (on M1,
     `D(v) < 4v` would do for value induction; it fails at about 18 cells,
     `D(57067) = 243114`). That is a hand proof per machine, like the
     docket's `CounterC`, and its termination argument is the open part:
     I don't have one for M1's `D(D v)`.

Nothing Collatz-like: every map here is a counter's successor composed with
itself; no branch on a residue with a rate other than one a round, and no
expanding-and-contracting round map turned up.

Probe sources, in `../docket4x2/content/` (they read visits with `../ind/vis.py`; `sweep.py` runs this checkout's `target/release/utmost`, `$UTMOST` overrides; `res0.tsv` to `res4s.tsv` are section 3's sweeps; `maxt.c`, `tmat.c` build with `cc -O2`): `sim.py`,
`turns.py`, `ntr.py` (traces), `maxt.c` (slowest halts), `tmat.c`,
`hrank.py` (remaining time and its Hankel ranks), `sweep.py` (the rank
sweeps; `res1.tsv` to `res3.tsv`), `rec.py` (the recursions), `numer.py`,
`vtab.py`, `dtab.py` (the arithmetic), `edges.py`, `lam.py`, `meas.py`,
`height.py`, `potreg.py`, `fails.py` (measures), `outreg.py`, `vtime.py`
(regularity), `farhalt.py`, `fargrow.py`, `lpprobe.py` (a linear potential
over k-gram counts on sampled runs: none falls at every turn on M1).
