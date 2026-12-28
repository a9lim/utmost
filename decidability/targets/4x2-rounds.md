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

The survey counts only visits that come back within 100,000 steps. On 72
of the 113 sides left after section 6 some visits on the first 300 tails
run longer (`longc.py`: up to 12 of them a side run on to 2^21 steps): on
69 sides every one is an escape, the deepest cell four times as far at
2^21 steps as at 2^19 (a run off to the left, which the extent family takes
as an escape), and on 3 (`0LB---_0RC0LD_1RB0LC_1LB1LA` L,
`0LB---_0LC1LA_1RD0LA_0RC0RD` L, `1LB---_1LC0RD_1RD0LA_1RB0RB` R, all in
`4x2-sweeps.md` section 3) some are bouncers, the deepest cell twice as far,
visits that do not end. So the counts above are not hiding long counters.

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

The other 83 on jobe (nice 19, 6 processes, about 25 minutes; a candidate
whose verdict does not depend on the weight, a timeout or "a visit on a
tail leaves a word", skips the other weights of its classes): 5 more pass.

| side | classes | weight | strata, second strata |
|---|---|---|---|
| `---1LB_1RC0LD_0RB1RC_1RD0LA` L | learn1 x DFA3, 22 | 01 | 1, 1 |
| `---1LB_1RC1LC_1RD0LA_0RB0RD` L | learn1 x DFA3, 21 | 01 | 1, 2 |
| `1LA0LB_1LC---_0LA1RD_0RC0RD` R | k4 x DFA3, 13 | 01 | 1, 2 |
| `1LA0LB_1RC0LB_1RD---_0RA0RB` L | k4 x DFA3, 9 | 01 | 2, 2 |
| `1LB---_0RC1LC_1RD0LA_0RB0RD` L | k5 x DFA3, 26 | 01 | 2, 2 |

So 23 sides in all, 23 machines, every one a hole; 113 sides left. On the
failures the verdicts are the same three as before, mixed: "the weight may
rise on a cycle" on nearly every candidate, "a sub-visit after unbounded
growth" on a few weights, "a visit on a tail leaves a word" (the sampled
classes are not closed) or a timeout on the learnt ones; on 7 sides the
cell process itself has a cycle ("visit cell graph has a cycle").
`lake build ExtentLexBatch`: 5 parts, 21 s wall, 3.9 GB; every
`_decided`: `propext`, `Quot.sound`.

**A larger cap does nothing** [ran]: on 12 of the 83 sides whose real
growth stays at most 3 (`capprobe.py`), DFA3, every pattern weight, K = 3,
sim 3, cap 4 and cap 8 give the same verdicts. The growth bounds there are
not sums that run past 4; they are cycles of the abstract cell process with
positive growth (a cell bouncing on a rest whose class does not change), so
the bound is none at any cap.

### 7. Why rounds resist a measure of this kind [hand, from 1 to 6]

The extent family ends a visit by a measure that falls at every sub-visit:
here (stratum, weight, stratum2, `ext * B + pot`). Extent and `pot` pay for
a sub-visit on the tail when the growth before it is bounded: the tail is a
cell shorter, and growth up to the cap fits in `pot`'s range `B`. Growth
with no bound has to be paid above extent. Strata (and stratum2) are
finitely many, read off the key (state, top window, class), so they pay
only for an edge that leaves a component; inside one, the weight is the
only unbounded thing that can pay.

A round is a visit that, at one cell, makes sub-visit after sub-visit, each
a sweep of the rest that grows it at the far end, the number of rounds a
count held near the top. The sub-visit that starts the next round comes
after the growth of the last, on a longer word than its parent's; the visit
ends because the count falls. So the count has to be the weight, and that
asks three things, each of which fails on some of the sides:

1. **The count is a sum of cell weights**, each read off a cell and the
   class of the word below it (an automaton reading from the far end). A
   count of a local pattern is one (the 0s, the `10` or `01` pairs): all 18
   passes are of this kind. A run at the top is not: "a 1 with only 1s
   above it" depends on the cells above, and classes read the word below.
   `1LA0LB_1LC0RD_0LA---_0RB1RD` R (mirrored) goes from D on
   `1^6 0101101…` to D on `1^4 0101101…` with the body a block `01101`
   longer, from `1^8 …` to `1^7 …` with two blocks more: the 1s, the 0s
   and every pair count rise on some round (`wpath.py`: no pair weight is
   non-increasing on its real paths), and the top run always falls.
2. **The table proves nothing raises it.** Every outcome in a component
   carries a bound on the weight change, composed along the cell process
   like growth. A sweep rewrites the body, which the table sees only as a
   class, so the bound on a sweep's outcome is often unknown and the cycle
   "may rise" (the verdict on most candidates in sections 3, 5 and 6). More
   classes give bounds back (section 6), at a price in table size that
   grows fast.
3. **It falls somewhere on every cycle through the edge**, with one size:
   the second stratum makes this size-change termination over the graph
   of edges that keep the weight. A count of rounds of rounds, where the
   inner count is reset when the outer one falls, needs two weights in
   lexicographic order; I have not seen one among these sides, so this is
   a guess at what comes next, not an observed failure.

And on 79 of the 113 sides left, the real growth before a later sub-visit
is at most 3 on the first 300 tails (section 1): no rounds at all on the
tails sampled. There the table's growth bounds compound to the cap (a sweep
bounded by 2 and a short visit after it, also bounded by 2 in the table,
make 4), and what is missing is precision of growth, not a better measure.
Of the 23 passes, 15 have real growth of 4 or more (8 of the 87 sides
with small growth pass, 15 of the 49 with real counters): the measure
handles real counters better than the table handles small growth.

In short: extent and weight are local by construction, sums over cells
certified by a finite table of top windows and classes, and a round count
is not local. Its value is spread over a run whose length no cell sees, or
it changes inside sweeps the table sees only through classes, and it falls
away from the edge where the growth is.

### 8. What is left, and what I would try next [hand]

111 sides after section 9, 108 machines, 103 of them among the 357 holes
(the other 5 are decided elsewhere). By section 1, most have small real
growth (at most 3) and about a third real counters; four of the holes are among the seven sides of
`4x2-sweeps.md` section 3 whose visits never end, which no measure of this
kind can decide.

- **More classes.** Products with DFA3 found 11 of the 25 (K = 5 in
  section 9). Learnt classes often fail as not closed ("leaves a
  word") on 300 tails of length up to 30, so a bigger sample may close
  them.
- **A top-run component.** For counters like
  `1LA0LB_1LC0RD_0LA---_0RB1RD` R, keys whose window is all 1s with the
  run going on below it, and a measure component, the length of the top
  run, between the weight and the second stratum, with run bounds in the
  table like weight bounds. On the sub-visit chain down the run it falls
  with extent; at the bottom of the run (a key whose window has a 0) it
  can rise, so those keys go to a lower stratum, which holds when the
  sweeps of the body never come back up to a run key. That is the real
  structure of these machines: an outer induction on the run, an inner one
  on extent for the sweeps.
- **Two weights in lexicographic order**, for counts of counts, if one
  turns up.
- **The 7 sides with a cycle in the cell process** are probably bouncers
  whose visits do not end on some tails; worth a look with `vt.py` before
  anything else.

### 9. Product classes at K = 5 [ran, lean]

The same search at K = 5 (8 s a candidate) on the 113 sides left, on jobe,
about 20 minutes: 2 pass, both with one second stratum.

| side | classes | weight | strata |
|---|---|---|---|
| `0LB---_1LC0RC_1LD0RD_1RB1LA` L | k4 x DFA3, 14 | 01 | 2 |
| `1LA0LB_1RB1RC_0RD---_0RA0LA` L | learn1 x DFA3, 11 | 01 | 2 |

The second had "a cycle in the cell process" at K = 3: the window was too
small to see that a cell stops bouncing. Over the 111 failures, candidate
verdicts: "the weight may rise on a cycle" 4446, "a sub-visit after
unbounded growth" 692, "a call cycle without net descent" 344, "visit cell
graph has a cycle" 210, timeout 107, not closed 68. Weight bounds are what
the table runs out of, at K = 5 as at 3.

**25 sides, 25 machines, all holes** (357 to 332). Extent's own check
(`extcert`, `vw`, strata) at the same classes, K and weights passes 7 of
them (the 3 of section 3, `---0LB_1RC0LC_1LA0RD_1RB1RD` R, two of the
learn1 sides and both of K = 5); the other 18 fail with "a sub-visit after
unbounded growth", so the second stratum is what decides those, and the
classes are what decide the 7.
`lake build ExtentLexBatch`: 6 parts, every one under 25 s and 4.4 GB on
the Mac; `_decided` of every part checked for axioms (`propext`,
`Quot.sound`).
