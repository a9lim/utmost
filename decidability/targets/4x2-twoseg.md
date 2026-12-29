# (4, 2): an Extent family with two-segment abstract words (2026-12-28)

One of about ten parallel lanes. The slice: the gap in `Extent`
(`lean/Utmost/Extent.lean`) that four lanes converged on for the category-d
T/AT sides (`4x2-catd.md`, `4x2-growth-induction.md`, `4x2-repeat.md` §3–5,
`4x2-tails.md`). When a word grows past K cells the cells beyond K fold into
the class, so the abstract word for a first sub-visit's output covers more
words than the visit leaves, and a second sub-visit on the extra words can do
what the real one never does. The design from the repeat lane (§5): an
abstract word of two segments, a prefix and a class for the region the first
visit touched, a cut, and the class of the untouched deep part.

Targets: the ten sides on which an extent-type measure fits the real visits
(growth-induction §2), cleanest `0LA0LB_1RB0RC_0RD---_1LA1RA` R and
`---0LB_0LC1LC_1RD0LA_1RC0RD` L.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

(nothing yet)

## Log

### 1. A two-segment word is a DFA class in disguise [hand]

Write the two-segment word as `(p, t, l)`: the words `p ++ m ++ d` (up to
blanks) with `m` of class `t` in a reverse automaton `T` for the touched
region (a class `t0` for the empty region alone) and `d` of class `l` in the
tail DFA `D`. Its language `p · T_t · D_l` is regular, and so is every
`T_t · D_l`. Let `X` be any reverse DFA each of whose classes lies inside or
outside each `T_t · D_l` (the subset construction of the NFA for `T · D`,
minimized, is one). Then Extent run with `X` in place of `D` is at least as
precise as the two-segment table, step for step:

- `headsA` on `([], c)` splits `X_c` exactly into `x · X_c'`; each `X_c'`
  meets, hence lies in, one of the pieces the two-segment `heads` gives
  (`x · m2 · d` with `δT(t2, x) = t`, or for `t = t0` a cell of `d`).
- `consA` pushes a cell into the class: `δX(c, w)` is the class of
  `w · X_c`, inside `T_{δT(t, w)} · D_l` because `w · m` is in that `T`
  class.
- Lookups: by induction on the fixpoint, each `X` key's outcomes refine
  the outcomes of the two-segment key that covers it, with growth no
  larger (`gadd`, `wgrow` and the blank cases are the same computation).

So if a two-segment table closes with growth 2, `Extent` closes with `X`,
and the Lean side is the existing `Extent` (or `ExtentRep`) family with a
generated DFA: no new module, nothing near the class run. This is the
repeat lane's §3 reading ("a search for a DFA") restored; §5's point that
no *far-end* class can keep the cut is right, but `X` is not a far-end
class: it knows, for every split of the word, which `(t, l)` pairs fit.
The catch is size: `X` can have exponentially many classes in `|T| · |D|`,
and the two-segment form is the compact way to write it. Which `T` is the
real question; the table is finite for any finite `T` (keys are a state, at
most `K` cells, a `T` class and a `D` class), so the question is only
whether it closes at growth 2.

### 2. `0LA0LB_1RB0RC_0RD---_1LA1RA` R: what the second sub-visit needs to see [ran, hand]

Scratch: the session scratchpad `twoseg/` (`seg.py` the two-segment table
probe, `wf.py`/`wf2.py`/`segwf.py` well-founded derivations: the table run
in rounds, each outcome with the cell-process path that first made it).

- **The real fact.** No cell process on any word up to 15 cells (every
  word is a tail on this side) has two sub-visits that both grow the word;
  the same on `---0LB_0LC1LC_1RD0LA_1RC0RD` L up to 16 cells (`t5.py`). So
  the relational hypothesis is exactly "at most one growing sub-visit per
  cell process".
- **Where the table adds two growths** (`wf.py`, DFA2, K = 3): `D:|1` on
  top cell 1 asks `A`, then `C:0|1 -> B:000|1 g2`, then
  `B:000|1 -> B:000|1 g2`. Real: `C(0101) = (B, 000101)` grows 2, and `B`
  on `000101` escapes; `B` grows 2 on `0001`, the same key. The two words
  differ only in where `C`'s write stopped.
- **Deep-end windows as the touched class** (`seg.py`, two-segment table,
  `T` = the last j cells above the cut, j = 1 to 4, K = 3 and 5): the table
  still reaches the cap. The middle of the touched region is unknown, and a
  `B` sub-visit rides zeros down it: `B:000<..01>$` peels `0`, `01` and
  ends `B` on `1$`, which grows.
- **Refining by hand, one pump at a time** (DFA2 → an "exactly `1`" class →
  zero-skipping windows j = 2 to 4 → alternating runs, with lengths capped
  at 3 to 6, K = 3 and 5): each refinement moves the pump to the next cell
  where a fresh output and a growing word part. `B` rides zero runs
  (`B(0u) = 1 . B(u)` with the loop above), so the cell that decides is at
  unbounded depth.
- **The separation is parity-like.** `C`'s growing outputs that come back
  `B` (`t8.py`) are, past `0001`, of the form `(01)^a 0^(odd) 1` (g = 1) and
  `... (01)^b` (g = 2); the words with the same K-prefix and far-end window
  on which `B` grows have an *even* last zero run (`0001010000001` against
  the fresh `00010101000001`). A run-parity class is regular, so this
  composition is separable; whether every composition is at once is the
  question.
- **The growth congruence** (`ner.c`: rows = growth and return of the visit
  from each state on `v . w` for every prefix `v` of at most J cells): over
  all words, the rows do not settle in J (`B` alone: 5, 46, 127 at J = 0, 2,
  4; `C` alone: 5, 32, 166) and, with all four states, new rows appear at
  every length up to 16 (J = 2 to 6). So no DFA is a congruence for growth;
  a table need not be exact, only exact enough on the compositions it meets.

### 3. Classes tried, as two-segment tables and as DFAs [ran]

All on `0LA0LB_1RB0RC_0RD---_1LA1RA` R first, with extcert (strata, sim K,
cap 4; `tryx.py`) unless marked. Every one reaches the cap; the verdict is
always "a sub-visit after unbounded growth".

| classes | as | K | keys |
|---|---|---|---|
| deep-end window of the touched region, j = 1 to 4 | two-segment table (`seg.py`, cap 8) | 3, 5 | 129 to 1117 |
| `X(T, D)` for `T` = deep-end window j = 1, 2 (subset construction, `subset.py`: 10 and 60 classes) | DFA | 3, 5 | 282 to 7608 |
| "exactly `1`" / longer | DFA | 3 | |
| no `11` (4 classes) | DFA | 3, 5, 7 | 106 to 1816 |
| alternating, by first cell and length capped at 3 to 6 | DFA | 3, 5 | 164 to 1086 |
| zero-skipping window (leading zeros capped at j, then the next j cells), j = 2 to 4 | DFA | 3 | 282 to 1772 |
| runs (symbol, length exact below c then parity): first rf and last rn runs, (rf, rn, c) = (1,1,2), (0,2,2), (0,2,3), (1,2,2) | DFA | 3 | 896 to 2770 |
| RPNI-learned from the growth signature of every word up to 9 or 11 cells (J = 0, 1) | DFA (64 to 122 classes, not converged) | 3 | 1878 to 3596 |

`X(win j)` is strictly stronger than the two-segment table with the same
`T` (§1), so it failing too says the window is the wrong `T`, not that the
two-segment form lost something. The learner's class count grows with the
sample (64 at 9 cells, 104 at 11), the same signal as `ner.c`.

