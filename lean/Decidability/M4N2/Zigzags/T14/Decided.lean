import Utmost.Cell
import Decidability.M4N2.Zigzags.T14.Frontier

/-!
# T14 on all starting states and finite tapes

B on 1 and C on 0 invoke the two scans. Their return consumes
one cell of the unprocessed right half, as do the other steps
from B, C and D. Handle an arbitrary start in A last.
-/

namespace Decidability.M4N2.Zigzags.T14

open Utmost Phase

structure Right (r : Word) : Prop where
  b : ∀ l, Settles (enter 1 l r)
  c : ∀ l, Settles (enter 2 l r)
  d : ∀ l, Settles (enter 3 l r)

theorem Right.finish {r} (h : Right r) (q w) : Settles (start q w r) := by
  rcases scans w q with a | ⟨x, p⟩
  · exact a _
  apply Rank.reaches_of_reaches (p.sound r)
  cases q with
  | t => exact h.b _
  | u => exact h.d _

theorem atC {r} (h : ∀ w, Settles (aux w r)) (l) :
    Settles (.running 2 ⟨l, O, r⟩) := by
  match l with
  | [] => exact ⟨1, rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, rfl⟩ (h l)
    · exact ⟨2, rfl⟩

theorem rightNil : Right [] := by
  refine ⟨frontier, atC ?_, fun l => Rank.reaches_of_reaches ⟨1, rfl⟩ (frontier (O :: l))⟩
  intro w
  rcases scans w u with a | ⟨x, p⟩
  · exact a []
  exact Rank.reaches_of_reaches (p.sound [])
    (Rank.reaches_of_reaches ⟨1, rfl⟩ (frontier (O :: x)))

theorem Right.zero {r} (h : Right r) : Right (O :: r) :=
  ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.c (O :: l)),
    atC (h.finish u),
    fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.b (O :: l))⟩

theorem Right.one {r} (h : Right r) : Right (I :: r) :=
  ⟨h.finish t,
    fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (O :: l)),
    fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (I :: l))⟩

theorem right (r) : Right r := by
  induction r with
  | nil => exact rightNil
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · exact ih.zero
    · exact ih.one

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · match l with
        | [] => exact ⟨0, rfl⟩
        | j :: l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right (j :: O :: r)).b l)
      · exact ⟨1, rfl⟩
    · exact (right (i :: r)).b l
    · exact (right (i :: r)).c l
    · exact (right (i :: r)).d l

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 830913555 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 830913555) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Zigzags.T14
