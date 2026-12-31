import Decidability.M4N2.Few6.F20.Total
import Utmost.Cell

/-!
# Decidability of #20 (M2) for every state and finite tape

Process the right data one cell at a time. At each cell B moves
right and D is covered by the scan. C on a run of ones can first
move left, adding zeros on the right, which the same hypothesis handles.
-/

namespace Decidability.M4N2.Few6.F20

open Utmost Mode

structure Right (r : Word) : Prop where
  b : ∀ l, Settles (leave 1 l r)
  c : ∀ l, Settles (leave 2 l r)
  d : ∀ l, Settles (leave 3 l r)

theorem Right.call_d {r} (p : Right r) (l) : Settles (call f l r) := by
  rcases total f l r with g | ⟨q,v,g,_⟩
  · exact g
  apply Rank.reaches_of_reaches g
  cases q with
  | b => exact p.b _
  | c => exact p.c _
  | d => exact p.d _

theorem Right.zero {r} (p : Right r) : Right (O :: r) :=
  ⟨fun l => Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (p.c (O :: l)),
   fun l => Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (p.b (I :: l)),
   fun l => p.call_d (O :: l)⟩

theorem left_c {r} (p : Right r) (l) : Settles (enter 2 l r) := by
  induction l generalizing r with
  | nil => exact Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (p.b [I])
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (p.b (I :: l))
    exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih p.zero)

theorem right (r) : Right r := by
  induction r with
  | nil => exact ⟨fun _ => ⟨0,rfl⟩,fun _ => ⟨0,rfl⟩,fun l => end_call (O :: l)⟩
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · exact ih.zero
    exact ⟨fun l => Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (ih.d (I :: l)),
      fun l => left_c ih (I :: l), fun l => ih.call_d (I :: l)⟩

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact ⟨1,rfl⟩
      cases l with
      | nil => exact Rank.reaches_of_reaches ⟨1,rfl⟩ ((right (O :: I :: r)).b [])
      | cons s l => exact Rank.reaches_of_reaches ⟨1,rfl⟩ ((right (s :: I :: r)).b l)
    · exact (right (i :: r)).b l
    · exact (right (i :: r)).c l
    · exact (right (i :: r)).d l

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 252720831 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 252720831) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Few6.F20
