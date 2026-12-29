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

Does it fit `ExtentRep`? No. The check is not the problem, since ExtentRep's
non-strict measure would compose with whatever comes next. The table is. What
would follow the first sub-visit's output is a *provenance* abstract word: a
second sub-visit keyed on `(q3, out(k1, o1))`, "the words a visit on key
`k1` leaves in outcome `o1`", with outcomes recording how they were made (the
cell written on top, plus the provenance of the rest: the key's own tail at a
depth, or `out(k', o')` of the process's last sub-visit). The provenance
nodes form a finite graph if their depth is cut at some `D` and fall back to
`(prefix, class)` beyond it. Depth 1 is the brief's "key the second
sub-visit on the first's outcome". Soundness would need an invariant that is
semantic rather than syntactic ("`W` is described by `out(k, o)`" means `W`
is the real output of a visit on a word described by `k`), which the cell
process proves outcome by outcome. That makes it a new family with its own
`ma`, `heads`, `get` and closedness check. Its Lean cost is roughly Extent's
again, since `cell_gen`, `cover` and the induction carry over but every lemma
about `ma` changes. [open]

What is unknown is whether a small `D` closes anything. Cutting at depth `D`
moves the decoupling `D` levels down, where it can make the same non-tail
exits again. The deciding experiment is a provenance version of
`extcert.Machine.procd`/`evaluate` (abstract words `(prefix, class)` or
`('out', key, outcome)` with a depth), run on the two item-(2) sides and on
category d's 17 small-growth sides at `D` = 1, 2, 3. It is a few hundred
lines of Python and was not run here. [open]
