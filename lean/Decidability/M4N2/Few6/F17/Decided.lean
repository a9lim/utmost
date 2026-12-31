import Decidability.M4N2.Few6.F17.Total
import Utmost.Cell

/-!
# All starts of #17

D can start a scan directly or reach a B return. The other
three states reduce to D, a scan or an immediate halt.
-/

namespace Decidability.M4N2.Few6.F17

open Utmost Phase

theorem stateD (t : Tape 2) : Settles (.running 3 t) := by
  obtain ⟨l, i, r⟩ := t
  rcases bit i with rfl | rfl
  · match l with
    | [] => exact Rank.reaches_of_reaches ⟨2, rfl⟩ (left [] b r)
    | j :: l =>
      rcases bit j with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨2, by cases l <;> rfl⟩ (left l b r)
      · exact ⟨2, rfl⟩
  · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (start_settles r l)

theorem stateB (t : Tape 2) : Settles (.running 1 t) := by
  obtain ⟨l, i, r⟩ := t
  rcases bit i with rfl | rfl
  · match l with
    | [] => exact Rank.reaches_of_reaches ⟨3, by cases r <;> rfl⟩ (start_settles r [I])
    | j :: l =>
      rcases bit j with rfl | rfl
      · exact start_settles (O :: r) l
      · exact Rank.reaches_of_reaches ⟨2, by cases l <;> rfl⟩ (stateD (Tape.atL l (O :: I :: r)))
  · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (stateD (Tape.atR (O :: l) r))

theorem settles (conf) : Settles conf := by
  match conf with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (stateB (Tape.atL l (O :: r)))
      · exact ⟨1, rfl⟩
    · exact stateB _
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (stateD (Tape.atR (I :: l) r))
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (stateD (Tape.atL l (O :: r)))
    · exact stateD _

def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine settles

theorem code_eq : machine.code = 837043864 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 837043864) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches machineClosed_check settles

end Decidability.M4N2.Few6.F17
