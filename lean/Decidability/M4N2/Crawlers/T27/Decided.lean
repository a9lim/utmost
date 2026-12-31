import Utmost.Cell
import Decidability.M4N2.Crawlers.T27.Total

/-!
# Deciding T27 on arbitrary finite tapes

The scan theorem consumes the pending moves over a solved right word.
To prepend a zero we may first prepend two ones, which only move
the return further right.
-/

namespace Decidability.M4N2.Crawlers.T27

open Utmost

structure Right (r : Word) : Prop where
  c : ∀ x, Settles (C x r)
  d : ∀ x, Settles (D x r)

theorem Right.f {r} (h : Right r) (x) : Settles (F x r) :=
  (total x _ (.solved h.c h.d)).1

theorem Right.one {r} (h : Right r) : Right (I :: r) :=
  ⟨fun x => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.c (O :: x)),
   fun x => Rank.reaches_of_reaches ⟨3, by cases r <;> rfl⟩ (h.d (I :: x))⟩

theorem right (r) : Right r := by
  induction r with
  | nil =>
    have d : ∀ x, Settles (D x []) :=
      fun x => Rank.reaches_of_reaches ⟨2, by cases x <;> rfl⟩ (total x _ .blank).1
    exact ⟨fun x => Rank.reaches_of_reaches ⟨1, rfl⟩ (d x), d⟩
  | cons i r h =>
    rcases bit i with rfl | rfl
    · exact ⟨fun x => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d x),
        fun x => Rank.reaches_of_reaches ⟨2, by cases x <;> rfl⟩ (h.one.one.f x)⟩
    exact h.one

theorem atA (x r) : Settles (.running 0 (Tape.atL x r)) := by
  match x with
  | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right r).one.f [])
  | i :: x =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases x <;> rfl⟩ ((right r).one.f x)
    exact ⟨1, rfl⟩

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact atA (i :: l) r
    · exact (right r).f (i :: l)
    · exact (right (i :: r)).c l
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (atA l (I :: r))
    exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ ((right (O :: r)).f l)

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 4125728319 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 4125728319) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Crawlers.T27
