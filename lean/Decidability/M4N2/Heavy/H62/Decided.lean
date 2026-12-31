import Decidability.M4N2.Heavy.H62.Orbit
import Decidability.M4N2.Heavy.H62.Tape

/-!
# Deciding #62 on arbitrary finite tapes

To go left over a 1 in B, write a 0 and run D on the right.
The excursion always returns, and the 0 just written is easy
to cross. A D reached by going left always has a 0 immediately
to its right. This last fact is needed at the blank frontier.
-/

namespace Decidability.M4N2.Heavy.H62

open Utmost

/-- B or C at a blank left end, or D there followed by a 0. -/
def closed : Mitm := Mitm.ofTables 4 2 2 2 [0, 1, 1, 1] [0, 1, 0, 1] 4912

theorem closed_check : closed.check machine = true := by decide +kernel

abbrev Settles (s) := Rank.Reaches machine (Rank.settled closed) s

structure Left (l : Word) : Prop where
  a : ∀ w, Settles (exit sA l w)
  b : ∀ w, Settles (exit sB l w)
  c : ∀ w, Settles (exit sC l w)
  d : ∀ w, Settles (exit sD l (O :: w))

theorem leftNil : Left [] := by
  have aux (w : Word) : Settles (exit sB [] w) ∧ Settles (exit sC [] w) ∧
      Settles (exit sD [] (O :: w)) := by
    obtain ⟨_, hr, _, h, _, _⟩ := closed.wellFormed_spec 2
      (Mitm.wellFormed_of_check closed_check)
    have le : closed.classR w < 2 := closed.classR_lt hr h w
    have t : ∀ j : Fin 2, closed.nonhalt 0 1 0 j.val = true ∧
        closed.nonhalt 0 2 0 j.val = true ∧
        closed.nonhalt 0 3 0 (closed.dR j.val 0) = true := by decide +kernel
    obtain ⟨u, v, z⟩ := t ⟨_, le⟩
    exact ⟨⟨0, u⟩, ⟨0, v⟩, ⟨0, z⟩⟩
  exact ⟨fun w => Rank.reaches_of_reaches ⟨1, rfl⟩ (aux (O :: w)).1,
    fun w => (aux w).1, fun w => (aux w).2.1, fun w => (aux w).2.2⟩

theorem Left.finish {l} (h : Left l) (w) : Settles (start l w) := by
  obtain ⟨q, x, f⟩ := scans w
  refine Rank.reaches_of_reaches (f.sound l) ?_
  cases q with
  | a => exact h.a _
  | c => exact h.c _
  | d => exact h.d _

theorem Left.zero {l} (h : Left l) : Left (O :: l) :=
  ⟨fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.b (O :: w)),
   fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.c (I :: w)),
   fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.d w),
   fun w => Rank.reaches_of_reaches ⟨3, by cases l <;> rfl⟩ (h.d (I :: w))⟩

theorem Left.one {l} (h : Left l) : Left (I :: l) :=
  ⟨fun _ => ⟨1, rfl⟩,
   fun w => Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ (h.zero.finish w),
   fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.a (I :: w)),
   fun w => Rank.reaches_of_reaches ⟨3, by cases l <;> rfl⟩ (h.a (I :: I :: w))⟩

theorem left (l) : Left l := by
  induction l with
  | nil => exact leftNil
  | cons i l h =>
    rcases bit i with rfl | rfl
    · exact h.zero
    · exact h.one

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (left (i :: l)).a r
    · exact (left (i :: l)).b r
    · exact (left (i :: l)).c r
    · exact (left l).finish (i :: r)

def decider : Fin 4 → Tape 2 → Bool := Rank.decideOfReaches closed machine settles

theorem decided : MachineDecidedBy (TM.ofCode 4 2 836986310) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches closed_check settles

end Decidability.M4N2.Heavy.H62
