import Decidability.M4N2.Few2.F13.Example
import Decidability.M4N2.Few2.F15.Decided
import Decidability.M4N2.Few2.F16.Decided

/-!
Root of the Lake target `Few2Batch`: holes of `(4, 2)` from the few2 lanes
(`decidability/targets/4x2-few2.md`), the narrow survey's "few visits" tier.
- `---1LB_1LC1RD_1LD0LB_1LA0RB` (code 258,390,146, #13) is reduced to
  termination of a five-rule recursion on the two blocks 0 and 10. A stack
  description of all finite restart chains and a seven-restart family
  are checked. The general termination question remains open.
- `---0LB_0LC1LC_1RD0LA_1RC0RD` (code 53,532,600, #15) is decided by a rank
  with one frontier exempt, and left scans which count retries and keep a trace of
  successive returns through the first retry.
- `0LA0LB_1RB0RC_0RD---_1LA1RA` (code 479,115,926, #16) is decided by a rank
  with the two frontiers `C:.*0[0]` and `B:[0].*` exempt and a proof that a nested
  scan with unchanged even-gap count grows by at most two cells. Both rows are in
  `decidability/data/4x2-few2-proved.tsv`.
The modules are in the repository, under `Decidability/M4N2/Few2/`.
-/

#print axioms Decidability.M4N2.Few2.F13.decider
#print axioms Decidability.M4N2.Few2.F13.code_decided_of_blocks
#print axioms Decidability.M4N2.Few2.F13.Requests.chain_iff
#print axioms Decidability.M4N2.Few2.F13.Requests.missing_iff
#print axioms Decidability.M4N2.Few2.F13.Requests.code_decided_of_escape
#print axioms Decidability.M4N2.Few2.F13.Requests.seven
#print axioms Decidability.M4N2.Few2.F13.Requests.seven_settle
#print axioms Decidability.M4N2.Few2.F15.decider
#print axioms Decidability.M4N2.Few2.F15.decided
#print axioms Decidability.M4N2.Few2.F16.decider
#print axioms Decidability.M4N2.Few2.F16.decided
