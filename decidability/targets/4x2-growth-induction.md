# (4, 2): an induction on word length that carries its own growth bound (2026-12-28)

One of about ten parallel lanes. The slice: the 17 T/AT sides of category d
(`4x2-catd.md` §4) whose real growth before a later sub-visit is at most 2 on
12 cells, where Extent's table pumps the growth bound around a cycle of keys
(catd §3). The route: an induction on the word's length whose hypothesis
holds the growth bound, so the growth of a first sub-visit comes from the
hypothesis on real words rather than a stored per-key cap.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

(nothing yet)

## Log

### 1. Real growth on longer words: it creeps on most of the 17 [ran]

catd §4 measured on tails of 8, 10 and 12 cells. Measured further (scratch
`ind/surv.py`, `ind/surv2.py`, all tails of each length by the side's tail
DFA, every left-entered state, 200,000 steps a visit, about 30 s a side),
with `g` the most a whole visit grows its word, `gl` the most a first
sub-visit grows it before a later sub-visit, and `gn` the same restricted to
later sub-visits that make a sub-visit of their own (not ones that read their
top cell and come back at once):

| side | g | gl | gn |
|---|---|---|---|
| `---1LB_1RC0LB_0RB0LD_1LA0LD` L | 1 to 11, 2 at 12, 3 at 17, 4 at 21 | 2 at 15, 3 at 20, 4 at 24 | 2 from 16 to 26 |
| `---0LB_1RC0LD_1RB0RB_0LA1LB` L | 3 at 16, 4 at 24 | 3 at 20 | 3 at 20 |
| `---1LB_1LA0LC_1RD0LC_0RC0LA` L | 4 at 18 | 4 at 22 | 4 at 25 |
| `---1LB_0RC1RD_1RB0LC_1LA0LD` R | 3 at 17 | 3 at 19 | 3 at 21 |
| `---1LB_0RC1RD_1RB1RC_1LA0LD` R | 4 at 20 | 4 at 22 | 4 at 22 |
| `---1LB_1RC0LD_0RB1RC_1LA0LB` L | 6 at 21 | 4 at 20 | 4 at 20 |
| `---1LB_1LA1RC_1RD0LC_0RC0LA` L | 8 at 25 | 7 at 21 | 7 at 23 |
| `0LA1LB_1RC0LA_1RB0RD_0RB---` L | 4 at 13 | 4 at 15 | 4 at 15 |
| `1LA0RB_1LC1RA_0LD---_0RA0LC` R | 3 at 12 | 3 at 14 | 2 to 14 |
| `---1LB_1RC0LB_0RB0LD_1LA1LD` L | 4 at 21 | 2 to 26 | 2 to 26 |
| `---0LB_0LC1LC_1RD0LA_1RC0RD` L | 3 at 22 | 2 to 24 (period 3 in n) | 2 |
| `0LA0LB_1RB0RC_0RD---_1LA1RA` R | 2 to 23 | 2 to 23 | 2 |
| `---0LB_1LB0LC_1LA0RD_1RD1RC` R | 2 to 17 | 2 to 17 | 2 |
| `---1LB_1RC1LD_1RD0RB_0LA0LB` L | 2 at 15 to 16 | 2 at 16 | 2 |
| `1LA0RB_1LC1RA_0LD---_0LA0LC` R | 2 to 14 | 2 to 14 | 2 |
| `1LA0RB_1LC1RA_0LD---_1LA0LC` R | 2 to 13 | 2 to 13 | 2 |
| `1LA0LB_0LC---_0RA1RD_1LD0RC` R | 2 to 13 | 2 to 13 | 2 |

(Sides measured only to 13 to 17 cells are the ones with many unresolved
visits, translated cyclers going deeper, which slow the sweep.)

So the premise "real growth at most 2" holds at 12 cells and not beyond on
at least 8 sides: `gl` reaches 3 to 7 by 14 to 24 cells, and on the first
eight of the table even `gn` climbs. Whole-visit growth `g` climbs on 11 of
the 17, `---1LB_1RC0LB_0RB0LD_1LA0LD` L (catd §3's side) among them, where it
goes 1, 2, 3, 4 at 11, 12, 17, 21 cells. A hypothesis "every visit on a tail
of length at most n grows it by at most g" with a constant g is false on
those 11. Where `gl` itself climbs, a later sub-visit runs on a word longer
than its parent's by `gl - 1`, without bound, so no measure of the shape
`ext * B + pot(key)` exists however the growth is bounded: those sides need
a measure on content, not length (catd §2 saw the same on
`1LA0LB_0LC---_0RA1RD_0RD0RC` R).

`---1LB_1RC0LB_0RB0LD_1LA0LD` L by hand [hand, ran]: its visits are
arithmetic in a numeration. Reading a tail (no `00`) as a binary number with
the near end least significant, the tails are the numbers whose binary has no
`00`, and `B` is the successor in that set (1, 2, 3, 5, 6, 7, 10, 11, 13, 14,
15, 21, ...), coming back `C` or `B` along a Sturmian pattern; growth is the
carry past the far end, so `B` grows by at most 1. `A` and `D` are sums of
`B`'s: `A(1v) = K(B(v))`, `D(0v) = K(A(v))`, `D(1v) = flip D(v)` with
`K(B-state, 0w) = (B, 01w)` at once and `K(C-state, 1w) = flip^2 D(w)`, so
`D` is a loop of `D` on the tail of what `A` left; `A` adds 2 in rank except
on some words, where it adds more (rank 14 to 28, 25 to 46, 61 to 125;
`ind/rank.py`). The growth that climbs is that of `A` when it comes back in
`B`, after which the later sub-visit `B(0w)` comes back at once, so on this
side the climbing `gl` is harmless for termination and `gn` stays 2.
