import Decidability.M4N2.Narrow.N56.Contexts
import Decidability.M4N2.Narrow.N56.Tape

/-!
# Deciding #56 from all states on arbitrary finite tapes

At B on a blank left end the new right word is 0 followed by
the pass result. After the first such visit, removing that 0
leaves exactly the iteration Y. Away from the frontier a pass
consumes one more cell of the unprocessed left half.
-/

namespace Decidability.M4N2.Narrow.N56

open Utmost

def front (w : Word) := exit sB [] w

def Ready : Input → Prop
  | none => True
  | some w => Settles (front (O :: w))

theorem visit (w) (h : Ready (pass w)) : Settles (front w) := by
  have g : Reaches machine (front w) (start [] w) := ⟨1, by cases w <;> rfl⟩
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

theorem frontier (w) : Settles (front w) := visit w (ready (safe w).yf)

structure Left (l : Word) : Prop where
  b : ∀ w, Settles (exit sB l w)
  c : ∀ w, Settles (exit sC l w)
  d : ∀ w, Settles (exit sD l w)

/-- C on 0 enters A. It halts on 0 or returns to B on that same 0. -/
theorem c0 {l} (h : ∀ w, Settles (exit sB (O :: l) w)) (w) :
    Settles (exit sC (O :: l) w) := by
  match w with
  | [] => exact ⟨2, rfl⟩
  | a :: w =>
    rcases bit a with rfl | rfl
    · exact ⟨2, rfl⟩
    · exact Rank.reaches_of_reaches ⟨2, rfl⟩ (h (O :: w))

theorem leftNil : Left [] :=
  ⟨frontier, c0 (l := []) frontier,
    fun w => Rank.reaches_of_reaches ⟨3, rfl⟩ (frontier (O :: w))⟩

theorem Left.zero {l} (h : Left l) : Left (O :: l) := by
  have b (w) : Settles (exit sB (O :: l) w) := by
    refine Rank.reaches_of_reaches (show Reaches machine (exit sB (O :: l) w) (start l w)
      from ⟨1, by cases w <;> rfl⟩) ?_
    have p := pass_sound w l
    cases e : pass w with
    | none => rw [e] at p; exact p
    | some x =>
      rw [e] at p
      exact Rank.reaches_of_reaches p (h.d x)
  exact ⟨b, c0 b, fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.c (I :: w))⟩

theorem Left.one {l} (h : Left l) : Left (I :: l) := by
  constructor
  · intro w
    match w with
    | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (h.zero.zero.c [])
    | a :: w =>
      rcases bit a with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, rfl⟩ (h.zero.zero.c w)
      · exact Rank.reaches_of_reaches ⟨2, rfl⟩ (h.zero.d (O :: w))
  · exact fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.d (O :: w))
  · exact fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.d (I :: w))

theorem left (l) : Left l := by
  induction l with
  | nil => exact leftNil
  | cons a _ h =>
    rcases bit a with rfl | rfl
    · exact h.zero
    · exact h.one

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, a, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit a with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ ((left l).b (O :: r))
    · exact (left (a :: l)).b r
    · exact (left (a :: l)).c r
    · exact (left (a :: l)).d r

def decider : Fin 4 → Tape 2 → Bool := Rank.decideOfReaches closed machine settles

theorem decided : MachineDecidedBy (TM.ofCode 4 2 68763703) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches closed_check settles

end Decidability.M4N2.Narrow.N56
