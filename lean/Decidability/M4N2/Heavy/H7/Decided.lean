import Decidability.M4N2.Heavy.H7
import Decidability.M4N2.Heavy.H7.Total

/-!
# The right frontier of #7 settles

Process the unscanned left word by induction. At a 1 in C the
right scan sees a word in the three letters. There is a zero
waiting at the left of the scan, so an A return halts. A B or C
return crosses that zero and leaves a word starting in X.
-/

namespace Decidability.M4N2.Heavy.H7

open Utmost Letter Phase Decidability.M4N2.Extend.Kind2

structure Left (l : Bits) : Prop where
  a : ∀ w, Settles (A (X :: w) l)
  bx : ∀ w, Settles (B (X :: w) l)
  by' : ∀ w, Settles (B (Y :: w) l)
  c : ∀ w, Settles (C w l)

theorem leftNil : Left [] :=
  ⟨fun _ => ⟨1, rfl⟩, fun _ => walkers sB _ (by decide),
    fun _ => walkers sB _ (by decide), fun _ => ⟨2, rfl⟩⟩

theorem Left.scan {l} (h : Left l) (w) : Settles (D w (O :: l)) := by
  rcases (total w).1 with d | ⟨z, a⟩ | ⟨z, a⟩ | ⟨z, a⟩
  · exact d.zero l
  · exact Rank.reaches_of_reaches (a.sound (O :: l))
      (Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.bx z))
  · exact Rank.reaches_of_reaches (a.sound (O :: l))
      (Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.a (Y :: z)))
  · exact Rank.reaches_of_reaches (a.sound (O :: l))
      (Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.a (Z :: z)))

theorem left (l) : Left l := by
  induction l with
  | nil => exact leftNil
  | cons i l h =>
    have bit : ∀ i : Fin 2, i = O ∨ i = I := by decide
    rcases bit i with rfl | rfl
    · exact ⟨fun _ => ⟨1, rfl⟩,
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.bx (X :: w)),
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.bx (Y :: w)),
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.a w)⟩
    · refine ⟨fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.by' w),
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.c (Y :: w)),
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.c (Z :: w)), ?_⟩
      intro w
      exact Rank.reaches_of_reaches ⟨1, by cases w with | nil => rfl | cons i _ => cases i <;> rfl⟩ (h.scan w)

theorem frontier : FrontierSettles := by
  intro l k
  apply (Rank.reaches_settled_congr hwf machine
    (c := .running sC ⟨l, O, zeros k⟩) (c' := .running sC ⟨l, O, []⟩)
    ⟨rfl, rfl, SameCells.refl _, sameCells_append_replicate [] k⟩).2
  exact (left (O :: l)).c []

def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check (exempt_settles frontier))

theorem decided_table : MachineDecidedBy machine decider := decided_of_frontier frontier

/-- All starts of `---0LB_1LB0LC_1LA0RD_1RD1RC`. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 62771087) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Heavy.H7
