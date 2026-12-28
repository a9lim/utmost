# (4, 2): the rounds bouncers, visits on tails that make sub-visits after growth (2026-12-28)

The 136 open sides of `../data/4x2-tailsfree-pass.tsv` (133 machines) pass
the walk family's W and A with the tails left free; what they lack is that
a visit on a tail ends. `4x2-sweeps.md` sections 2 and 11 describe them: on
104 sides the extent family's V' fails only with "a sub-visit after
unbounded growth". Scratch for this lane is in the session scratchpad,
`rounds/` (`vt.py` prints a visit as its tree of sub-visits, `find.py`
finds sub-visits that follow growth, `why2.py` prints the failing edges of
V' with the cell-process path that makes them, `classify.py` the survey
below).

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

### 1. Real growth before a later sub-visit is small on most sides [ran]

`classify.py`: the first 300 tails of each side (`tr2.closure`), every
left-entered state, the visit as a tree; for every cell process, the growth
of the word below made by the sub-visits before each later one. The most
of it on each side:

| most real growth before a later sub-visit | 0 | 1 | 2 | 3 | 4–9 | 10–24 |
|---|---|---|---|---|---|---|
| sides | 6 | 28 | 37 | 16 | 37 | 12 |

The table's cap is 4 (growth 4 or more is no bound). So on 87 sides no
visit on the first 300 tails makes a sub-visit after growth past the cap,
and V' fails there because the table, over the classes it has, cannot see
that. Example, `---0LB_0LC1LC_1RD0LA_1RC0RD` L, `DFA2`, K = 3: the
failing edge is `B:111|1 -> A:111|1` after `C` on `11|1` with growth 4 in
the table; on the tails, the C visit is a sweep to the end that adds at
most 2 (`B:111011111011`: C sweeps, +2, then A makes a short visit), and on
3,000 tails the most is 2. Short tails flatter this (counts are short in
them), so a small number here is not a bound.

The other 49 have real rounds or counters, growth in proportion to a count.

### 2. A nested counter: the weight falls around the cycle, not on the edge [ran, hand]

`---1LB_0LC1RC_1LA0RD_1LB1RD` R (mirrored: A `---1RB`, B `0RC1LC`, C
`1RA0LD`, D `1RB1LD`). Its tails are blocks of 1s split by single 0s, and
from D on `1 X` the visit makes sub-visits D on `X`, then C on what that
left, then D again (which reads a 0 and comes back at once, turning it into
a 1); C on `1 X` makes one, D on `X`. So the 1s at the top are a count, and
under each of them the rest of the word is swept, each sweep lengthening
every block below by one (growth up to 16 on the first 300 tails).
`recur.py`: after the edge with unbounded growth, D on
`110 1^a 0 1^b` to C on `110 1^(a+1) 0 1^(b+2)`, the chain comes back to a
D visit on `110 1^c`, one 0 fewer, a few levels down (`CDCDDDD`). The
number of 0s is kept by every visit except D on `0 ...`, which removes one.

So the weight "0s" does not fall on the edge itself (the extent family's
`wv` asks that: a sub-visit after unbounded growth in the same stratum has
to be on a lighter word), but it never rises inside the component, and it
falls on an edge of every cycle through that edge.

**The measure (stratum, weight, stratum2, ext * B + pot).** Strata as
now: the components of the call graph, with an edge where the weight may
rise (bound `none` or positive) going to a lower one. Inside a stratum the
weight is next: edges where it falls (bound negative) are free. On the
edges that keep it (bound 0), a second stratification: the components of
the graph of those edges alone, ranked, with an edge of unbounded growth
going to a lower stratum2, and inside a stratum2 the old
`pot f + g * B < pot k + B`. With `wv` the extent family is this with
stratum2 constant. `lex2.py` (scratch) is `extcert.Machine` with that
`potential`: `---1LB_0LC1RC_1LA0RD_1LB1RD` R passes at `DFA2`, K = 3,
weight 0s, no sim, where `extcert` fails at K = 3 and 5, with or without
sim, with "a sub-visit after unbounded growth".

### 3. DFA3 and pattern weights: 14 sides, 11 of them only with stratum2 [ran]

DFA3 has three classes, the blank word, a word starting with 0 and one
starting with 1 (`((0,2),(1,2),(1,2))`), so a weight on it counts the
patterns `1$`, `00`, `10`, `01`, `11` (a cell and the one below it). The
earlier sweeps never had it among their candidate classes.
`lexcert.py --search` (`try3.py` in scratch): every 0/1 pattern weight,
K = 3 then 5, sim 3 then 0, 6 s a candidate; all 136 sides in 46 s wall on
the Mac. **14 sides pass, 14 machines, all in the 357 holes left**; on 3 of
them (`---0LB_1LC0LD_1LA0RD_1RC1RD` R, `---1LB_0LC0LD_1RD0RC_1RC0LA` L,
`1LB---_1LC1RC_1LD0RD_0RB0LA` R) extcert's own V' with `vw` passes too, so
those are new for the extent family as it stands; the other 11 need the
second stratum (extcert: "a sub-visit after unbounded growth"). The second
stratum goes up to 2 on three of them.

With `DFA2` and the weights 1s, 0s, extent (`try2.py`) only 3 sides pass,
and every one of them is in the 14. The run classes of `tailruns.py` under
the new measure (`tailruns2.py`) pass none of the 122 others: nearly every
candidate stops at "the weight may rise on a cycle".

### 4. In Lean [lean, kernel]

`Utmost/ExtentLex.lean`: a certificate is an extent certificate (`base`)
and a tree `rk2` of second strata. `checkL2` is Extent's `checkL` with
`vOK2` (`keyT2`, `trefs2`, `edgeOK2`) in place of `vOK`; `edgeOK2` reads
the weight bound `wdl` as Extent's does and lets a sub-visit through to a
lower stratum, to the same or a lower one on a word at least one lighter,
or on a word no heavier to a lower second stratum, or to the same or a
lower one with Extent's `muOK`. The visit argument is four inductions
(`visitR2` on the stratum, `visitW2` on `muW`, `visitS2` on the second
stratum, `visit_in2` on `ext * B + pot`); in `visit_in2` a sub-visit on a
word no heavier goes to `ihw` if its weight is below the bound `ω`, else to
`ihs` or the recursion. The walk part is Extent's, copied with `cellAt2`.
Nothing in `Extent.lean` or its imports changed, so the class build's
chunk oleans stay valid. `#print axioms decided`: `propext`, `Quot.sound`.

`lexcert.py --emit decidability/data/4x2-lex-pass.tsv lean` writes one part
(385 KB); `lake build ExtentLexBatch` checks it in 23 s wall, 2.5 GB. `l1`,
`l6`, `l14` `_decided`: `propext`, `Quot.sound`. On `l6` (the nested
counter of section 2) the check with `rk2` empty is false in the kernel,
and so is `Extent.check` on its base certificate.
`../data/4x2-lex-proved.tsv` lists the 14 theorems for the next fold-in.

### 5. Run classes under the new measure: nothing [ran]

`tailruns2.py` is `tailruns.py` (run classes: a word as its runs, a run
long or short) with lexcert's `potential` in place of extcert's, every
weight on runs that `tailruns.py` tries. On the 122 sides left after
section 3: 0 pass, and the verdict is "the weight may rise on a cycle" on
nearly every candidate. Run classes forget where a run sits relative to the
others, and the weight bounds of the table come out unknown on the
outcomes after a sweep. A dead end at this size.

### 6. Product classes: a learnt or k-testable DFA times DFA3 [ran]

The DFA3 failures that are not "the weight may rise" are mostly a weight
bound lost on outcomes after a sweep: on
`0LB---_0RC0LC_1LA0RD_1RB1RD` R the table at DFA3 has every outcome of D on
`|1`, `|2`, `0|1` with weight change unknown, so a cycle through them may
gain weight. Classes that see more of the word give the bounds back:
`prod.py` (scratch) takes the product of a class automaton from sampled
tails (`learn_dfa` depth 1, 2; `ktest_dfa` k = 3, 4, 5; 300 tails of length
up to 30) with DFA3, R from the first factor, DFA3's pattern weights read
on the second (`prod2.py`: weights of at most two patterns, 15), K = 3,
sim 3, 5 to 6 s a candidate. On the Mac over 39 sides, 4 pass:

| side | classes | weight | strata, second strata |
|---|---|---|---|
| `1LB---_0LC0RC_1LA0RD_1LB1RD` R | learn2 x DFA3, 12 | 10 (a 1 on a word starting with 0) | 2, 2 |
| `0LB---_0RC0LC_1LA0RD_1RB1RD` R | k5 x DFA3, 24 | 01 | 2, 2 |
| `---0LB_1RC0LC_1LA0RD_1RB1RD` R | k5 x DFA3, 24 | 01 | 1, 1 |
| `---0LB_1RC1LD_1RC0RB_0LA1LB` L | k4 x DFA3, 10 | 01 | 1, 2 |

The third passes Extent's own check on its table (one second stratum);
nothing had tried that product before.
