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
