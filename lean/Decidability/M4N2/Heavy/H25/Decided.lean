import Utmost.Cell
import Decidability.M4N2.Heavy.H25.Round

/-!
# Reduction of #25 to termination of Round

Induct on the unprocessed right half. C and D both move right on
a 1. On a zero C invokes a left scan, after which the unprocessed
right half is shorter. At the end we use the three-visit argument.
-/

namespace Decidability.M4N2.Heavy.H25

open Utmost Phase Out

structure Right (r : Word) : Prop where
  d : ∀ l, Settles (enter 3 l r)
  c : ∀ l, Settles (enter 2 l r)

theorem rightNil (h : Termination) : Right [] := by
  refine ⟨glider, ?_⟩
  intro l
  match l with
  | [] => exact ⟨2, rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · exact ⟨2, rfl⟩
    · exact frontier h _

theorem Right.finish {r} (h : Right r) {q w u} (p : Scan q w u) :
    Settles (start q w r) := by
  cases u with
  | stop => exact p.sound r
  | d => exact Rank.reaches_of_reaches (p.sound r) (h.d _)
  | c => exact Rank.reaches_of_reaches (p.sound r) (h.c _)

theorem Right.one {r} (h : Right r) : Right (I :: r) :=
  ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.c (I :: l)),
   fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (O :: l))⟩

theorem Right.zero {r} (h : Right r) : Right (O :: r) := by
  refine ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (I :: l)), ?_⟩
  intro l
  match l with
  | [] => exact ⟨2, rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · exact ⟨2, rfl⟩
    obtain ⟨_, p⟩ := (scans l).2
    exact Rank.reaches_of_reaches ⟨1, rfl⟩ (h.one.finish p)

theorem right (h : Termination) (r) : Right r := by
  induction r with
  | nil => exact rightNil h
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · exact ih.zero
    · exact ih.one

theorem settles (h : Termination) (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact ⟨1, rfl⟩
      obtain ⟨_, p⟩ := (scans l).2
      exact (right h r).finish p
    · obtain ⟨_, p⟩ := (scans (i :: l)).1
      exact (right h r).finish p
    · exact (right h (i :: r)).c l
    · exact (right h (i :: r)).d l

def decideWith (h : Termination) : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine (settles h)

theorem code_eq : machine.code = 53416735 := by decide +kernel

theorem decided_of_termination (h : Termination) :
    MachineDecidedBy (TM.ofCode 4 2 53416735) (decideWith h) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches machineClosed_check (settles h)

end Decidability.M4N2.Heavy.H25
