import Decidability.M4N2.Few.F1.Decided
import Decidability.M4N2.Few.F9
import Decidability.M4N2.Few.F4
import Decidability.M4N2.Few.F5.Decided
import Decidability.M4N2.Few.F5.Frontier
import Decidability.M4N2.Few.F5.YPump
import Decidability.M4N2.Few.F5.EastExample
import Decidability.M4N2.Few.F11.Decided
import Decidability.M4N2.Few.F12.FloorExample
import Decidability.M4N2.Few.F12.Shortest
import Decidability.M4N2.Few.F12.Example

/-!
Root of the Lake target `FewBatch`: holes of `(4, 2)` from the few-visit lane
(`decidability/targets/4x2-few.md`). `F9` uses a potential that falls at every step and `F4`
a count that falls at every visit (the 1s on alternate cells left of the frontier).
`F1` uses two nested inductions on zeros and leading ones for scans from the other end.
All three are in `decidability/data/4x2-few-proved.tsv`.
F5 and F11 give conditional reductions of #5 and #11
to recursions on two letters. F5.East gives a second reduction using
blocks on the opposite side of the tape. F12 reduces #12 to iteration on
isolated ones. These three machines remain open.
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
#print axioms Decidability.M4N2.Few.F5.East.decider
#print axioms Decidability.M4N2.Few.F5.East.termination_iff
#print axioms Decidability.M4N2.Few.F5.East.code_decided_of_live
#print axioms Decidability.M4N2.Few.F5.East.Example.live
#print axioms Decidability.M4N2.Few.F5.East.Example.step
#print axioms Decidability.M4N2.Few.F5.East.Example.stop
#print axioms Decidability.M4N2.Few.F11.deciderOfDigits
#print axioms Decidability.M4N2.Few.F11.end_run
#print axioms Decidability.M4N2.Few.F11.nested_growth
#print axioms Decidability.M4N2.Few.F11.code_decided_of_tail
#print axioms Decidability.M4N2.Few.F12.deciderOfTermination
#print axioms Decidability.M4N2.Few.F12.code_decided_of_termination
#print axioms Decidability.M4N2.Few.F12.grow_iff
#print axioms Decidability.M4N2.Few.F12.Next.mass_eq
#print axioms Decidability.M4N2.Few.F12.Example.twice
#print axioms Decidability.M4N2.Few.F12.Next.shape
#print axioms Decidability.M4N2.Few.F12.odd_stop
#print axioms Decidability.M4N2.Few.F12.Example.nested_grow
#print axioms Decidability.M4N2.Few.F12.termination_iff
#print axioms Decidability.M4N2.Few.F12.code_decided_of_floor
#print axioms Decidability.M4N2.Few.F12.FloorExample.twice
#print axioms Decidability.M4N2.Few.F12.FloorExample.unused
#print axioms Decidability.M4N2.Few.F12.not_floor
#print axioms Decidability.M4N2.Few.F12.Next.minimal
#print axioms Decidability.M4N2.Few.F12.termination_iff_shortest
#print axioms Decidability.M4N2.Few.F12.code_decided_of_shortest
