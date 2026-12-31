import Decidability.M4N2.Few2.F16.Total
import Decidability.M4N2.GapScan.Frontiers

/-!
# Discharging both frontiers of #16

Read the remaining left word one symbol at a time. At the left end
a return in A is in the closed set. A return in B produces at most
one more B return, on a word beginning with a unit gap.
-/

namespace Decidability.M4N2.Few2.F16

open Utmost

theorem total : GapScan.Total lastAction := by
  intro w
  cases scan w with
  | stop s => exact .stop s
  | back r p _ => exact .back r p

theorem right : RightSettles := GapScan.right total
theorem left : LeftSettles := GapScan.left total

def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check (exempt_settles right left))

theorem decided_table : MachineDecidedBy machine decider := decided_of_frontiers right left

/-- All starts of `0LA0LB_1RB0RC_0RD---_1LA1RA`. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 479115926) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Few2.F16
