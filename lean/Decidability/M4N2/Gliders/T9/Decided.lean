import Utmost.Cell
import Decidability.M4N2.Gliders.T9.Total

/-!
# T9 for all starting states and finite tapes

From A, B and C, consume the left word one symbol at a time,
using the right scan when C meets a 1. D steps straight to C.
-/

namespace Decidability.M4N2.Gliders.T9

open Utmost

structure Left (l : Word) : Prop where
  a : ∀ w, Settles (exit 0 l w)
  b : ∀ w, Settles (exit 1 l w)
  c : ∀ w, Settles (exit 2 l w)

theorem leftNil : Left [] :=
  ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨2, rfl⟩, fun _ => ⟨1, rfl⟩⟩

theorem Left.scan {l} (h : Left l) (w) : Settles (enter 2 l w) := by
  rcases ready .c w with a | ⟨x, p, _⟩ | ⟨x, p, _⟩
  · exact a _
  · exact Rank.reaches_of_reaches (p l) (h.a _)
  · exact Rank.reaches_of_reaches (p l) (h.c _)

theorem Left.zero {l} (h : Left l) : Left (O :: l) :=
  ⟨fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.a (O :: w)),
   fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.c (O :: w)),
   fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.a (I :: w))⟩

theorem Left.one {l} (h : Left l) : Left (I :: l) :=
  ⟨fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.b (I :: w)),
   fun _ => ⟨1, rfl⟩, fun w => h.scan (I :: w)⟩

theorem left (l) : Left l := by
  induction l with
  | nil => exact leftNil
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ih.zero
    · exact ih.one

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (left (i :: l)).a r
    · exact (left (i :: l)).b r
    · exact (left (i :: l)).c r
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ ((left (I :: l)).scan r)
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ ((left (O :: l)).scan r)

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 656020725 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 656020725) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Gliders.T9
