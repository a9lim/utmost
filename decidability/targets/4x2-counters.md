# (4, 2): the counters (2026-12-28)

The counters among the 210 holes left (`../data/4x2-holes-left.tsv`), from
three sources: the 41 sides of category d in `../data/4x2-toprun-open.tsv`
(a tail DFA, Extent and ExtentLex fail; `4x2-toprun.md` section 10), the 12
A/AT sides with superlinear walks (`4x2-macro.md` section 7), and the N
counters the old rank search left (`4x2-neither.md` section 6). The aim is
one counting component for the extent family's measure, and a Collatz watch
on every round map met.

Probes: `../docket4x2/cntprobe.py` (a visit as its tree of sub-visits,
sampled tails, the later sub-visits against their parent's word, `--survey`).
Scratch in the session scratchpad, `cnt/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Collatz watch

One line per round map looked at.

## Log

### 1. A first survey of the 41 [ran]

`cntprobe.py --survey` (300 tails a side, breadth first from the blank
word, every left-entered state): the later sub-visits (not the first of
their cell) and those on a word no shorter than the parent's. On most sides
under a third of the later sub-visits grow; the most growth before one is 1
to 8 cells. A sub-visit after growth is rarely on a word with a shorter top
run *and* rarely on a smaller word read as a number from the far end:
"value from the far end" is ext refined by lex from the far end, so it
fails exactly where ext fails (a word that grew has a higher top digit).

A cruder test (`cnt/meas.py`): real call edges on keys `(q, 3 cells, rest
blank or not)`, the edges inside a component of that key graph, and for a
measure `h` the edges where `h` rises inside a component (which no
stratification can take). At K = 3 no one of top run of 1s, top run of 0s,
count of 1s or count of 0s has no rises on every side; the counts do best
(0 rises on 8 sides for 1s, 6 for 0s).

### 2. The 41 are mostly not exponential, and fail on growth precision [ran]

Visit times, on tails breadth first (600, up to 120 cells), on a random
descent through visits from the blank word, and on random words of 8 to 32
cells: on every one of the 41 sides the longest visit that comes back is
linear in the word (a few hundred steps at 32 cells; `cnt/rnd.py`,
`cnt/vtime.py`). So these are not counters in the sense of the N group's
(halting time doubling per digit): a cell does visit `X`, which grows, and
then visits what that left, but the number of rounds is small.

Real call edges on random words (`cnt/rndmeas.py`, keys of 6 cells and
"rest blank or not", the measure (stratum, h, stratum2, ext)): with `h`
nothing (plain Extent with a perfect table), 30 of the 41 sides have no
edge after growth inside a component at all; with `h` the count of 1s or
of 0s most of the rest are clean too. Top run of 1s and "first run of 1s
after leading 0s" are worse, not better: a sub-visit on the tail of
`1 0 1111` lands on `0 1111` (first run 1 to 4), and those tail edges sit
in the same components as the counting edges.

Exhaustively on every word of 6, 9 and 12 cells (`cnt/allw.py`): on 16
sides the most growth before a later sub-visit is at most 3 or 4 and every
visit resolves within 20,000 steps; on 9 the growth rises with the length
(`1LA0LB_0LC0RD_1LA---_0RB1RD` R 4, 5, 15; `0LA1LB_1LA0RC_0RD1RC_0RB---`
R 9, 9, 18; `0LB---_1LC1RD_1LA0RD_1RB0RC` R 7, 8, 10); on about 15 some
visits on short words do not resolve (translated cyclers the probe does not
recognise, or bouncers).

Where the table's growth goes to the cap, on the sides whose real growth is
small: the outcomes of a key deeper than K cells below a full key are read
at the precision of the class alone (each level of the cell process drops a
cell of the prefix), and with the tail DFAs of 3 to 5 classes (all words,
near enough) the growth of two sweeps in one cell process adds, 2 + 2 or
3 + 1, to the cap of 4. Example `---0LB_1RC1RD_0RC1RB_1LA0LD` L at K = 3:
`D:110|+` has table growth 4, real growth at most 3 on random words.

On a side where real growth is large, the large growth is on words that
are no tails: `0LB---_0LC1LA_1RD0LA_0RC0RD` L, `B` on `10010101001` grows
27 cells (and `B` on `10101001` is a bouncer, depth as the square root of
time), neither in the 3,000 sampled tails, both inside the classes the
certificate has (DFA2, and the learnt tail DFA is not closed). So the
measure is not what fails there either; the tail language is.

Dead ends, each on Python prototypes over extcert (`cnt/`):
- **Far-end classes** (`farend.py`): a reverse DFA remembering the last
  j = 2, 3, 4 cells, K = 3 and 5, sim 0 and 3, on 5 sides: every try "a
  sub-visit after unbounded growth".
- **Sliding window** (`slide.py`): a key shorter than K takes its
  outcomes from its refinements to full keys (sound, as they cover it),
  so every sub-visit is read at precision K however deep: 0 of 41 at K = 3
  to 6, DFA2, sim 0 and K; with far-end classes, 0 of the 3 sides tried.
  Most verdicts stay "a sub-visit after unbounded growth".
