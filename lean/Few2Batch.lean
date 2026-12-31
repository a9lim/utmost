import Decidability.M4N2.Few2.F15
import Decidability.M4N2.Few2.F16.Decided

/-!
Root of the Lake target `Few2Batch`: holes of `(4, 2)` from the few2 lanes
(`decidability/targets/4x2-few2.md`), the narrow survey's "few visits" tier.
- `---0LB_0LC1LC_1RD0LA_1RC0RD` (code 53,532,600, #15): a reduction, not a decision. A rank
  over run-class side automata with one exempt class, `C:[0]100.*`, decides the machine given
  that every configuration of that class halts or enters the closed set
  (`Decidability.M4N2.Few2.F15.decided_of_frontier`).
- `0LA0LB_1RB0RC_0RD---_1LA1RA` (code 479,115,926, #16) is decided by a rank
  with the two frontiers `C:.*0[0]` and `B:[0].*` exempt and a proof that a nested
  scan with unchanged even-gap count grows by at most two cells. The row is in
  `decidability/data/4x2-few2-proved.tsv`.
The modules are in the repository, under `Decidability/M4N2/Few2/`.
-/

#print axioms Decidability.M4N2.Few2.F15.decided_of_frontier
#print axioms Decidability.M4N2.Few2.F16.decider
#print axioms Decidability.M4N2.Few2.F16.decided
