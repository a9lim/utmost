import Decidability.M4N2.Counters.NestedAT2O2

/-!
# `1LA0LB_1LC0RD_0LA---_0RB1RD`: AT2, decided

`NestedAT2.decided_of_stops` decides the machine given that every frontier orbit stops, and
`NestedAT2.stops_all` proves it (Gemini's proof, `decidability/targets/4x2-nested-counter.md`,
"AT2 lane" and "AT2 in Lean").
-/

namespace Decidability.M4N2.Counters.NestedAT2Decided

open Utmost

/-- The decider of `1LA0LB_1LC0RD_0LA---_0RB1RD`. -/
def decider : Fin 4 → Tape 2 → Bool := NestedAT2.decider NestedAT2.stops_all

/-- Halting of `1LA0LB_1LC0RD_0LA---_0RB1RD` (code 3,757,614,821) from every state and finite
    tape is decided by `decider`. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 3757614821) decider :=
  NestedAT2.decided_of_stops NestedAT2.stops_all

end Decidability.M4N2.Counters.NestedAT2Decided
