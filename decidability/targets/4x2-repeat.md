# (4, 2): Extent with non-strict calls and a stop at a nested repeat (2026-12-28)

One of about ten lanes started together. The slice: the two extensions of the
Extent family that the tails lane worked out and did not build
(`4x2-tails.md` sections 4 to 6):

1. non-strict call edges, with the decider stopping at a nested repeat
   (`---0LB_1LC0LC_1LA0RD_1RD1RC` R, category a, and
   `1LB---_0LC0LA_1LA0RD_1RC0RC` R, group A);
2. a table that follows the first sub-visit's actual output
   (`0LA0LB_1LA0RC_1RD---_1RB0RD` R, 47-class DFA, and
   `1LB---_1LC0RC_0RD0LA_0RB1RB` R, 21-class DFA).

Scratch: the session scratchpad `repeat/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Log

### 0. Reproduced [ran]

`tight2.py` (scratch; the tails lane's `tight.py` pointed at this worktree):
with the tail DFA (`tailcert.tail_dfa`) and every call edge asked only not to
raise the measure, both sides pass at K = 3, sim 3, strata on, no weights:

| side | classes | B | full keys | table keys | tight cycle |
|---|---|---|---|---|---|
| `---0LB_1LC0LC_1LA0RD_1RD1RC` R | 5 | 49 | 48 | 57 | `D:(0,0,1)\|1` self-loop |
| `1LB---_0LC0LA_1LA0RD_1RC0RC` R | 9 | 49 | 48 | 89 | `D:(0,1,0)\|5` self-loop |

### 1. Design of the Lean side [hand]

**Visits as runs of their own.** Extent's `Lands` says a visit comes back
when the run *reaches* a configuration with the head back on the right part;
nothing says it is the first time. The repeat argument needs to know where in
an open visit a sub-visit starts, so the new module runs a visit on its own:
`VCfg` (running with only the cells between the head and the visit's first
cell on the right, `out r L` once it steps off that cell, `halt`), `vstep`,
`vrun`. This is Walk's `bsim` without fuel or escapes. Three frame lemmas tie
it down: more cells on the right change nothing until the visit steps onto
them (`frame`, with left words equal up to blanks), and the real run is the
visit run with the real right part appended (`frameR`).

**Nested repeats.** `NRV q W`: the visit run from `(q, W)` reaches state `q`
with a left word equal to `W` up to blanks and at least one cell on its right
(so one cell or more deeper, the visit still open). Then it never ends: if it
first ended at step `T`, the inner copy (the same visit, by the frame lemmas)
would be running at step `k + T - 1 ≥ T`, after the outer one had already
ended. So the real run from such a configuration never halts.

**The decider** simulates and stops at a halt, an escape, the glider, or the
first step `j` at which some configuration `i ≤ j` of the run has
`nrvB q W k` (the bounded test, `k ≤ j`). That search is the only part that
looks at the run so far.

**The induction** for visits on tails is Extent's on (stratum, weight,
`ext * B + pot`) with each call edge asked only for `≤`, and one more level:
a list `C` of the (state, word up to blanks) pairs of the open visits above
at the same measure. A visit's conclusion is Extent's (escape, halt, come
back) or *bad*: its run reaches a configuration whose pair is a nested repeat
or is in `C`. At an equal-measure sub-visit whose pair is the visit's own or
in `C`, it is bad at once (the visit's own pair one cell deeper is a nested
repeat); otherwise the sub-visit is proved with `C` extended by the visit's
pair, and as all pairs at measure `μ` have extent at most `μ` (`B ≥ 1`), the
number of such pairs not in `C` falls. Bad with the visit's pair maps back to
a nested repeat of the visit; bad with `C` or a nested repeat maps up as it
is.

**Item (2) widened (coordinator, 2026-12-28).** The category-d lane
(`4x2-catd.md` §3–6 in main) found that on its 17 sides the real growth
before a later sub-visit is at most 2, but Extent's table hits the cap on
every one because a cycle of keys pumps the bound (for example, on
`---1LB_1RC0LB_0RB0LD_1LA0LD` L, D asks A and then B or D, and A asks B and
then B or D). Caps, budgets, additive weights and an LP over budgets keyed by
the top 2 to 4 cells all fail. One way through is keys for the second
sub-visit that remember what the first left, which is item (2) here, so those
17 sides are in scope (`docket4x2/catd/sides.tsv`). A separate lane takes
the induction-with-growth-bound route.

## 2. Item (1) built [lean] [ran]

`lean/Utmost/ExtentRep.lean` (about 1530 lines, additive: imports
`Utmost.Extent`, touches nothing else) proves `ExtentRep.decided`, axioms
`[propext, Quot.sound]`. What it does:

- **Check.** `checkL` is Extent's with `muOK` using `≤` in both routes (so
  `edgeOK`, `trefs`, `keyT`, `keyV`, `vOK` are re-declared over it) and
  `0 < B` added. Every Extent certificate passes it.
- **Visit runs.** `vrun` runs a visit on its own, with only the cells it
  wrote on its right (`out` when it steps off). `frameApp`, `frameEz` and
  `frameR` move such a run to more cells on the right, to an ez-equal left
  word, and onto the real tape.
- **Induction.** `visitR_cnt` is Extent's `visitR_in`, with an innermost
  induction on `cnt μ C`, the pairs of `U μ` (a state and a word of at most
  `μ` cells, `allW`) not in `C`. A visit either lands (`LandsV`: escapes,
  halts, comes back) or is *bad* for `C` (`Pc C`: a nested repeat or a pair
  of `C`). An equal-measure sub-visit is proved with the visit's pair
  `(q, canon L)` added to `C`; when it is bad on that pair, the visit's own
  run has a nested repeat (`lift_ctx`).
- **Decider.** `stopR` is `stopB` plus a test `nrvB M q (head :: left) k`
  for `k` up to the number of cells on the right. A nested repeat found in
  `k` steps replays every `k` steps one cell deeper (`nrv_replay`,
  `nrv_deep`), so after `k * k` steps the test sees it (`nrv_settles`).
  That puts the decider on `decideByStop` with no new search machinery.

The generator is `decidability/docket4x2/repcert.py`, which takes extcert's
`Machine` and drops the `+ 1` from the two edge weights of `potential`, the
same patch as `tailc/rep.py`. The certificate is Extent's `lean_cert` and is
checked by `ExtentRep.check`. `ExtentRepBatch` (2 sides,
`decidability/data/4x2-rep-pass.tsv`, `4x2-rep-proved.tsv`): Part0 takes 9.3 s
wall and 2.3 GB max RSS, and both `_decided` theorems have axioms
`[propext, Quot.sound]` [ran]. Both machines are still in main's
`4x2-holes-left.tsv` (now 111 holes; groups AT and A) and in no proved list.

The sweep over all 111 holes, both sides, runs on jobe
(`~/scratch/repeat`, 8 processes, budget 90 s a side; classes: tail DFA,
then extcert candidates; K 3, 5, 7; weights none, zeros, ones; windows 8, 20).

## 3. Item (2): the table that follows the first sub-visit's output [ran, hand, open]

Probe: `docket4x2/repeat/diag.py` on `1LB---_1LC0RC_0RD0LA_0RB1RB` R,
using the exhaustive 21-class tail DFA (`repeat/getdfa.py ... R 28`, d = 15,
3.5 min) at K = 5. 322 of the 1,284 table keys are on tails and have
non-tail outcomes [ran]. None of them is a *root*, meaning a dirty key whose
sub-keys are all clean tail keys (checked after the fixpoint). 209 of them
call a sub-visit on an abstract word that may be a non-tail. A typical one
is `D:010|3`: its first sub-visit `B:10|3` returns `B:10110|1` (a tail) with
every growth from 0 to 4, and also `B:10110|10` (not a tail), and the cell
process then exits right on top of either. So the spurious outcomes support
one another around cycles of keys, and the least fixpoint grows into them
from exits of the form `cons w (output of a later sub-visit)`.

Why [hand]: everything in the table is exact relative to the classes
(`heads` and `refine` split a class into the (cell, class) pairs the DFA
allows, and those are all realized). The one place where it is not exact is
composition. A cell process's second sub-visit is evaluated on every word of
the class the first one left, not on the words it actually left. Every word
of a tail class is a tail, so the second sub-visit's real outputs on such
words are tails too. But the cell written on top of one of those outputs,
`w :: L2`, is a tail only when `L2` came, through the second sub-visit, from
the first sub-visit's real output; for an arbitrary tail of the same class
it need not be. That is the tails lane's diagnosis, now located: the
non-closure is made at exits, out of decoupled compositions, and it is
self-sustaining on cycles. Category d's pumped growth (`4x2-catd.md` §3) is
the same decoupling seen through `g` instead of the class.

Where the decoupling comes from [hand]: without truncation the table would be
exact. By induction on the fixpoint's derivations, every word an outcome's
abstract word describes would be a real output of a real path, and then no
tail key could have a non-tail outcome. The loss is `cons`. When a prefix
passes K cells, the cells beyond K fold into the class, so the words an
output's abstract word describes become all words with that prefix and that
rest-class, not only the first visit's real outputs. Folding keeps tail
status, but a second sub-visit on one of the extra words, with the parent's
cell written on top, need not leave a tail. Real closure applies only to the
parent's whole visit.

Does it fit `ExtentRep`? No, and it does not need a new family either.
Keying the second sub-visit on "the first's outcome", meaning provenance of
depth D (`out(k, o)` nodes, cut at D and falling back to `(prefix, class)`),
is the same as letting outcome words keep D more exact cells. That is K by
another name, and the tails lane's K = 3 to 7 (K = 9 times out) bounds what
it buys. Unbounded provenance is a regular description of the images of
visits, which is a finer DFA. What a fix needs is classes that are a
congruence for what visits do on the words, not only for membership in the
tail language. Extent and ExtentRep accept any DFA, and the kernel checks
closure itself, so (2) is a search for a DFA, not a new Lean module. The
natural candidate is a Nerode table whose experiments are visit outcomes
(for a prepended `u` of at most j cells and a state `q`: the return state
or halt/escape, and whether the output is a tail), taken in product with
the tail DFA. The catd lane's learner was on images and came out
inconsistent; this one is on behaviour, which is a different table. [open]

**The behaviour table, tried (`docket4x2/repeat/behav.py`) [ran].** This is
the Nerode table above, on `1LB---_1LC0RC_0RD0LA_0RB1RB` R, over the
exhaustive tails up to L = 18 or 22. Each row records, for every prepended
`e` of at most d cells, whether `e u` is a tail and the outcome of the visit
from each left-entered state on `e u`. At d = 2, 3, 4 and 6 the rows do not
make a DFA. At d = 4 there are 212 rows and at d = 6 there are 226, and the
words that one row sends to two rows by one cell start at 4 or 5 cells and
grow in number with the length (d = 6: 1 at 5 cells, 4 at 8, 13 at 11, 82
at 15). Every added cell of experiment separates words that looked
alike. So the visits' behaviour on this side's tails is not visibly
finite-state: no DFA up to about 200 classes is a congruence for it, and if
none is, no Extent-shaped certificate (any DFA, any K) exists for this side.
That is a horizon reading, not a proof. [open: whether the index is
infinite, e.g. a counter's parity read by a visit's return state]

## 4. The sweep over the 111 holes [ran]

`repcert.py --search` on jobe (`docket4x2/repeat/sweep111.out`): 111
holes, both sides, 222 searches, 90 s each at most, 8 processes, 27 min.
Two pass, both from the tail DFA at K = 3: the two category-a / group-A
sides already in the batch. Nothing new. The last failure reason per side:
113 ran out of budget, 54 "a sub-visit after unbounded growth", 22 "visit
cell graph has a cycle", 15 the walk's unbounded step at K = 7, 9 a ranked
cycle, and 7 "a visit on a tail leaves a word that is not one". So the
non-strict measure takes exactly what the tails lane built it for. Everywhere
else the strict `+ 1` was never what blocked a side.

## 5. Item (2) after the growth-induction lane (coordinator, 2026-12-28) [read, hand]

Main's `4x2-growth-induction.md` §2–3 (probes `docket4x2/ind/`) fits a
measure to the real key graph (`realcyc.py`). Seven of category d's 17
low-growth sides have negative cycles at every K up to 7, with growth that
climbs with the length, so they need a measure on content and no table
precision helps. Ten fit, the cleanest being `0LA0LB_1RB0RC_0RD---_1LA1RA` R
and `---0LB_0LC1LC_1RD0LA_1RC0RD` L. With each key's true outcomes in place
of the table (`realclosed.py`), one cell process still overshoots: on
`0LA0LB_1RB0RC_0RD---_1LA1RA` R, `B` on `10…` calls `C` and then `B` on what
`C` left, and exactly one of the two grows, by up to 2. Which one depends on
where in the middle of the word `C` stopped. Far-end window classes fail
there just as Extent does.

That is the same loss §3 located, seen from the other side. A visit's output
is the region it touched, exact, on top of the deep part it never reached,
which has the input's class. Where the touched region ends is exactly what
`cons` folds away once the region is longer than K, and no class read from
the far end can recover it (§3's behaviour table did not stabilize either).
So item (2) wants a *two-segment* abstract word: a prefix, then a class for
the touched middle, a boundary, then the deep class. A second sub-visit
keyed on that word sees where the first one stopped. That is a new `ma`
(two classes and a cut), not a DFA, so it is a new family after all,
correcting the "search for a DFA" reading of §3. ExtentRep's induction and
decider would carry over unchanged; the table, `heads`/`refine`/`consA` and
their lemmas would not. Its targets are the ten sides `realcyc.py` fits, not
the seven, and not the two item-(2) sides of the brief unless their
behaviour is finite-state in that shape. [open]
