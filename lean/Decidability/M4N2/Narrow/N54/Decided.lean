import Decidability.M4N2.Narrow.N54.Frontier
import Utmost.Cell

/-!
# Deciding #54 from all states on arbitrary finite tapes

When C turns right on 0, the 1 it writes forces the returning
excursion to halt or cross that cell in A. Hence one induction
over the unprocessed left word suffices away from the frontier.
-/

namespace Decidability.M4N2.Narrow.N54

open Utmost Out

structure Left (l : Word) : Prop where
  a : ∀ w, Settles (enter sA l w)
  b : ∀ w, Settles (enter sB l w)
  c : ∀ w, Settles (enter sC l w)

theorem turn {l} (h : ∀ w, Settles (enter sA l w)) (w) :
    Settles (enter sC (O :: l) w) := by
  obtain ⟨u, p⟩ := scans w
  refine Rank.reaches_of_reaches (show Reaches machine (enter sC (O :: l) w)
    (start (I :: l) w) from ⟨1, by cases w <;> rfl⟩) ?_
  have g := (p.sound (I :: l)).waitOne
  cases u with
  | stop | a => exact g
  | b | c => exact Rank.reaches_of_reaches g (h _)

theorem leftNil : Left [] :=
  ⟨frontier, fun w => Rank.reaches_of_reaches ⟨1, rfl⟩
    (turn (l := []) frontier (O :: w)), turn (l := []) frontier⟩

theorem left (l) : Left l := by
  induction l with
  | nil => exact leftNil
  | cons i l h =>
    rcases bit i with rfl | rfl
    · exact ⟨fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.b (O :: w)),
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.c (O :: w)),
        turn h.a⟩
    · exact ⟨fun _ => ⟨1, rfl⟩,
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.a (I :: w)),
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.a (O :: w))⟩

theorem finish (l w) : Settles (start l w) := by
  obtain ⟨u, p⟩ := scans w
  cases u with
  | stop => exact p.sound l
  | a => exact Rank.reaches_of_reaches (p.sound l) ((left l).a _)
  | b => exact Rank.reaches_of_reaches (p.sound l) ((left l).b _)
  | c => exact Rank.reaches_of_reaches (p.sound l) ((left l).c _)

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (left (i :: l)).a r
    · exact (left (i :: l)).b r
    · exact (left (i :: l)).c r
    · exact finish l (i :: r)

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 825767630 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 825767630) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Narrow.N54
