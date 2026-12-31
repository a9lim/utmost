import Decidability.M4N2.Narrow.N53.Data
import Decidability.M4N2.Narrow.N53.Wall

/-! # Decision of #53 from every state on a finite tape -/

namespace Decidability.M4N2.Narrow.N53

open Utmost

theorem on_visit {w} (g : Hit w) : Settles (visit w) := by
  induction g with
  | @wall u =>
    refine ⟨0, ?_⟩
    change wall.isPrefixOf (wall ++ u) = true
    exact List.isPrefixOf_iff_prefix.mpr ⟨_, rfl⟩
  | @step w _ ih =>
    have a : Reaches machine (visit w) (main w [I]) := ⟨1, rfl⟩
    rcases (scans w).1 with h | ⟨x, e, _⟩
    · exact Rank.reaches_of_reaches a (h _)
    · exact Rank.reaches_of_reaches (a.trans (jump e)) (ih x e)

theorem frontier (w : Word) : Settles (enter w []) := by
  match w with
  | [] => exact ⟨3, rfl⟩
  | i :: v =>
    rcases bit i with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact on_visit (hits v)

theorem right (b : Word) (w : Word) : Settles (enter w b) := by
  induction b generalizing w with
  | nil => exact frontier _
  | cons i b ih =>
    rcases bit i with rfl | rfl
    · apply Rank.reaches_of_reaches (launch w b)
      match w with
      | [] => exact Rank.reaches_of_reaches ⟨2, by cases b <;> rfl⟩ (ih [O,O])
      | j :: w =>
        rcases bit j with rfl | rfl
        · exact Rank.reaches_of_reaches (fO _) (ih _)
        · rcases (scans w).1 with h | ⟨_, e, _⟩
          · exact h _
          · exact Rank.reaches_of_reaches (fI e.tape _) (ih _)
    · exact Rank.reaches_of_reaches ⟨1, by cases b <;> rfl⟩ (ih (I :: w))

theorem a (v : Tape 2) : Settles (.running 0 v) := by
  obtain ⟨w, i, b⟩ := v
  rcases bit i with rfl | rfl
  · rcases (scans w).2 with h | ⟨_, e, _⟩
    · exact h _
    · exact Rank.reaches_of_reaches (rTape e _) (right _ _)
  · exact ⟨1, rfl⟩

theorem c (v : Tape 2) : Settles (.running 2 v) := by
  obtain ⟨w, i, b⟩ := v
  rcases bit i with rfl | rfl
  · exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ (a (Tape.atL w (I :: b)))
  · exact Rank.reaches_of_reaches ⟨1, by cases b <;> rfl⟩ (right b (O :: w))

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨w, i, b⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact a _
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases b <;> rfl⟩ (c (Tape.atR (O :: w) b))
      · rcases (scans w).1 with h | ⟨_, e, _⟩
        · exact h _
        · exact Rank.reaches_of_reaches (e.tape _) (right _ _)
    · exact c _
    · exact right (i :: b) w

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine escape settles

theorem decided : MachineDecidedBy (TM.ofCode 4 2 830913623) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop escape_sound settles

end Decidability.M4N2.Narrow.N53
