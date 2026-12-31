import Utmost.Cell
import Decidability.M4N2.Counters.T10.Wall

/-!
# Deciding T10 on arbitrary tapes

Before reaching a wall the leftward A scan either consumes a zero
or restarts B at the cell before the first one. With two adjacent
ones this is already a wall. With 01 the return, if any, skips the
two cells. Once A is covered, B just skips ones to its first token.
-/

namespace Decidability.M4N2.Counters.T10

open Utmost

theorem clear (w l) (ih : ∀ x, Settles (A x l)) : Settles (B (U w) l) := by
  match w with
  | [] =>
    exact Rank.reaches_of_reaches ((readLast l).trans
      ((retNil (P l)).trans (left2 _ _))) (ih _)
  | i :: w =>
    rcases bit i with rfl | rfl
    · apply Rank.reaches_of_reaches (read w l)
      rcases scan w (fun x _ t => wall x t) with g | ⟨x,g⟩
      · exact g (P l)
      exact Rank.reaches_of_reaches ((g.ret (P l)).trans (left2 _ _)) (ih _)
    exact halt _ _

theorem atA (l w) : Settles (A w l) := by
  match l with
  | [] => exact ⟨0,rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (atA l (O :: w))
    match l with
    | [] => exact Rank.reaches_of_reaches ⟨1,rfl⟩ (clear w [] (atA []))
    | i :: l =>
      rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1,rfl⟩ (clear w l (atA l))
      exact Rank.reaches_of_reaches (restart w l) (wall w l)
termination_by l.length

theorem atB (w l) : Settles (B w l) := by
  induction w generalizing l with
  | nil => exact Rank.reaches_of_reaches (bumpLast _) (atA _ _)
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · match w with
      | [] => exact Rank.reaches_of_reaches (bumpLast _) (atA _ _)
      | i :: w =>
        rcases bit i with rfl | rfl
        · exact Rank.reaches_of_reaches (bump w l) (atA _ _)
        exact clear w l (atA l)
    exact Rank.reaches_of_reaches (skip _ _) (ih _)

theorem atD (w l : Word) : Settles (.running 3 (Tape.atR l w)) := by
  match w with
  | [] => exact Rank.reaches_of_reaches ⟨1,rfl⟩ (atB [] (O :: l))
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ (atB w (O :: l))
    exact ⟨1,rfl⟩

theorem settles (k) : Settles k := by
  match k with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact atA (i :: l) r
    · exact atB (i :: r) l
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (atA l (I :: r))
      exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (atD r (O :: l))
    exact atD (i :: r) l

def decider := decideByStop machine perpetual settles

theorem code_eq : machine.code = 662869287 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 662869287) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Counters.T10
