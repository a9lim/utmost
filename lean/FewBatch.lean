import Decidability.M4N2.Few.F1.Decided
import Decidability.M4N2.Few.F9
import Decidability.M4N2.Few.F4
import Decidability.M4N2.Few.F5.Decided
import Decidability.M4N2.Few.F5.Frontier
import Decidability.M4N2.Few.F5.YPump

/-!
Root of the Lake target `FewBatch`: holes of `(4, 2)` from the few-visit lane
(`decidability/targets/4x2-few.md`). `F9` uses a potential that falls at every step and `F4`
a count that falls at every visit (the 1s on alternate cells left of the frontier).
`F1` uses two nested inductions on zeros and leading ones for scans from the other end.
All three are in `decidability/data/4x2-few-proved.tsv`.
The same directory `Decidability/M4N2/Few/` contains a conditional reduction of #5
to a recursion on two letters. That machine remains open.
-/

#print axioms Decidability.M4N2.Few.F1.decider
#print axioms Decidability.M4N2.Few.F1.decided
#print axioms Decidability.M4N2.Few.F9.decided
#print axioms Decidability.M4N2.Few.F4.decided
#print axioms Decidability.M4N2.Few.F5.decider
#print axioms Decidability.M4N2.Few.F5.code_decided_of_total
#print axioms Decidability.M4N2.Few.F5.total_iff
#print axioms Decidability.M4N2.Few.F5.YPump.five
#print axioms Decidability.M4N2.Few.F5.YPump.cycle
#print axioms Decidability.M4N2.Few.F5.YPump.no_cutoff
