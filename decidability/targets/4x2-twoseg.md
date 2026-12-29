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

