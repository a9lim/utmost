import Decidability.M4N2.Narrow.N55.Normalize
import Decidability.M4N2.Narrow.N55.Tape

/-!
# Deciding #55 from all states on arbitrary finite tapes

At A on a blank right end, a pass on the left word w is followed
by three steps to the same frontier with `0 f(w)`. After the first
pass strip that 0 and use termination of t. Induction on the
unprocessed right half handles configurations away from the frontier.
-/

namespace Decidability.M4N2.Narrow.N55

open Utmost

def front (w : Word) := enter sA w []

def Ready : Input → Prop
  | none => True
  | some w => Settles (front (O :: w))

theorem visit (w) (h : Ready (pass w)) : Settles (front w) := by
  have g : Reaches machine (front w) (start w []) := ⟨1, by cases w <;> rfl⟩
  have p := pass_sound w []
  cases e : pass w with
  | none =>
    rw [e] at p
    exact Rank.reaches_of_reaches g p
  | some x =>
    rw [e] at p h
    exact Rank.reaches_of_reaches (g.trans (Reaches.trans p ⟨3, rfl⟩))
      (show Settles (front (O :: x)) from h)

theorem ready {u} (h : Y u) : Ready u := by
  induction h with
  | stop => trivial
  | @step u _ ih =>
    cases u with
    | none => trivial
    | some w => exact visit (O :: w) ih

theorem frontier (w) : Settles (front w) := visit w (ready (safe w (.F .y)))

structure Right (r : Word) : Prop where
  a : ∀ w, Settles (enter sA w r)
  b : ∀ w, Settles (enter sB w r)
  d : ∀ w, Settles (enter sD w r)

theorem b0 {r} (h : ∀ w, Settles (enter sA w (O :: r))) (w) :
    Settles (enter sB w (O :: r)) := by
  match w with
  | [] => exact Rank.reaches_of_reaches ⟨2, rfl⟩ (h [O])
  | j :: w =>
    rcases bit j with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨2, rfl⟩ (h (O :: w))
    · exact ⟨2, rfl⟩

theorem rightNil : Right [] :=
  ⟨frontier, b0 (r := []) frontier,
    fun w => Rank.reaches_of_reaches ⟨3, rfl⟩ (frontier (O :: w))⟩

theorem Right.zero {r} (h : Right r) : Right (O :: r) := by
  have a (w) : Settles (enter sA w (O :: r)) := by
    refine Rank.reaches_of_reaches (show Reaches machine (enter sA w (O :: r)) (start w r)
      from ⟨1, by cases w <;> rfl⟩) ?_
    have p := pass_sound w r
    cases e : pass w with
    | none => rw [e] at p; exact p
    | some x =>
      rw [e] at p
      exact Rank.reaches_of_reaches p (h.d x)
  exact ⟨a, b0 a, fun w => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.b (O :: w))⟩

theorem Right.one {r} (h : Right r) : Right (I :: r) := by
  constructor
  · intro w
    match w with
    | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (h.zero.zero.b [])
    | j :: w =>
      rcases bit j with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, rfl⟩ (h.zero.zero.b w)
      · exact Rank.reaches_of_reaches ⟨2, rfl⟩ (h.zero.d (O :: w))
  · exact fun w => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (O :: w))
  · exact fun w => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (I :: w))

theorem right (r) : Right r := by
  induction r with
  | nil => exact rightNil
  | cons j _ h =>
    rcases bit j with rfl | rfl
    · exact h.zero
    · exact h.one

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, j, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (right (j :: r)).a l
    · exact (right (j :: r)).b l
    · rcases bit j with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ ((right r).a (O :: l))
      · exact ⟨1, rfl⟩
    · exact (right (j :: r)).d l

def decider : Fin 4 → Tape 2 → Bool := Rank.decideOfReaches closed machine settles

theorem decided : MachineDecidedBy (TM.ofCode 4 2 3746275617) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches closed_check settles

end Decidability.M4N2.Narrow.N55
