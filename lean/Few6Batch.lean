import Decidability.M4N2.Few6.F17.Decided
import Decidability.M4N2.Few6.F19.Growth
import Decidability.M4N2.Few6.F20.Decided

/-!
The few6 lane, documented in `decidability/targets/4x2-few6.md`.

* #17 `0LB---_1LC0RD_1RD0LD_1LA0RB` (837043864) by a nine-state cost
  on nested scans and a parity argument on the blank left half-tape.
* #19 `---1LB_1RC0LB_0RB0LD_1LA0LD` (262871378) reduced to a
  recursion on two letters, with a family of growing calls. Still open.
* #20 (M2) `---1LB_0RC1RD_1RB0LC_1LA0LD` (252720831) by the parity of
  the first run on the left, with separate costs at the wall and in scans.
-/

#print axioms Decidability.M4N2.Few6.F17.decider
#print axioms Decidability.M4N2.Few6.F17.decided

#print axioms Decidability.M4N2.Few6.F19.deciderOfTotal
#print axioms Decidability.M4N2.Few6.F19.decided_of_total
#print axioms Decidability.M4N2.Few6.F19.pass_plan
#print axioms Decidability.M4N2.Few6.F19.trains
#print axioms Decidability.M4N2.Few6.F19.starts_iff
#print axioms Decidability.M4N2.Few6.F19.decided_of_plans
#print axioms Decidability.M4N2.Few6.F19.longer
#print axioms Decidability.M4N2.Few6.F19.largerCall

#print axioms Decidability.M4N2.Few6.F20.decider
#print axioms Decidability.M4N2.Few6.F20.decided
