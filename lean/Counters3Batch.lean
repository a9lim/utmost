import Decidability.M4N2.Counters.T21
import Decidability.M4N2.Counters.T10.Decided

/-!
Root of the Lake target `Counters3Batch` for binary counters of
`(4, 2)` outside the `hE` group. T21 uses a hand-written closed set
and an ordinary rank over side automata that parse runs. T10 uses
a scan from a single zero and a carry through any number of low
digits. See `decidability/targets/4x2-counters4.md` and
`decidability/data/4x2-counters3-proved.tsv`.
-/

#print axioms Decidability.M4N2.Counters.T21.decided
#print axioms Decidability.M4N2.Counters.T10.carry
#print axioms Decidability.M4N2.Counters.T10.perpetual_sound
#print axioms Decidability.M4N2.Counters.T10.wall
#print axioms Decidability.M4N2.Counters.T10.code_eq
#print axioms Decidability.M4N2.Counters.T10.decider
#print axioms Decidability.M4N2.Counters.T10.decided
