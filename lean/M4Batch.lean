import Decidability.M4N2.Counters.M4.Decided
import Decidability.M4N2.Counters.M4.DirectAcc

/-!
M4 (#10), `0LA1LB_1RC0LA_1RB0RD_0RB---`. The original rank reduces
the machine to the left frontier. A separate right-scan proof reduces
all starts to two iterations on words with a counter in {0,1}. The
direct iteration reduces further to Jump. Termination of Jump and
the extra iteration is open. See `decidability/targets/4x2-m4.md`.
-/

#print axioms Decidability.M4N2.Counters.M4.machine_decided_of_exempt
#print axioms Decidability.M4N2.Counters.M4.decideWith
#print axioms Decidability.M4N2.Counters.M4.decided_of_termination
#print axioms Decidability.M4N2.Counters.M4.direct_all
