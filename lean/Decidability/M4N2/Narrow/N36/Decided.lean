import Utmost.Cell
import Decidability.M4N2.Narrow.N36.Frontier

/-!
# All starting states and finite tapes of #36

Process the right half one cell at a time in A, C and D. The scan
on a C zero has an extra 1 waiting, consumed by a tick. From B one
step suffices to get to C or D.
-/

namespace Decidability.M4N2.Narrow.N36

open Utmost Phase Out

structure Right (r : Word) : Prop where
  a : ∀ l, Settles (enter 0 l r)
  c : ∀ l, Settles (enter 2 l r)
  d : ∀ l, Settles (enter 3 l r)

theorem rightNil : Right [] :=
  ⟨fun _ => ⟨1, rfl⟩, frontier,
    fun l => Rank.reaches_of_reaches ⟨1, rfl⟩ (frontier (I :: l))⟩

theorem Right.finish {r s u} (h : Right r) (p : Arrive s r u) : Settles s := by
  cases u with
  | stop => exact p
  | ret q =>
    apply Rank.reaches_of_reaches p
    cases q with
    | c => exact h.c _
    | d => exact h.d _
    | a => exact h.a _

theorem Right.one {r} (h : Right r) : Right (I :: r) := by
  refine ⟨?_, fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (O :: l)),
    fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.a (I :: l))⟩
  intro l
  obtain ⟨_, p⟩ := leftScan l r
  exact h.finish p

theorem Right.zero {r} (h : Right r) : Right (O :: r) := by
  refine ⟨fun _ => ⟨1, rfl⟩, ?_,
    fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.c (I :: l))⟩
  intro l
  match l with
  | [] => exact ⟨2, rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · exact ⟨2, rfl⟩
    obtain ⟨_, p⟩ := leftScan l (I :: r)
    exact Rank.reaches_of_reaches ⟨1, rfl⟩ (h.finish p.next)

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
    · exact (right (i :: r)).a l
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ ((right r).c (I :: l))
      match l with
      | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right (O :: I :: r)).d [])
      | j :: l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right (j :: I :: r)).d l)
    · exact (right (i :: r)).c l
    · exact (right (i :: r)).d l

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 70622042 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 70622042) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Narrow.N36
