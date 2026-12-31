import Utmost.Cell
import Decidability.M4N2.Crawlers.T5.Total

/-!
# Deciding T5 on all states and tapes

At the left end a B return with 01w waiting on the right
launches T on w. The bit prepended at the next visit is the
return tag, so the checked height strictly decreases. Away
from this end, every return consumes another left cell.
-/

namespace Decidability.M4N2.Crawlers.T5

open Utmost Mode Tag

theorem restart (l w) : Reaches machine (finish b w (O :: l)) (start t w (I :: l)) :=
  ⟨3, by cases w <;> rfl⟩

theorem restartZ (l x) : Reaches machine (finish z x (I :: l)) (finish b (O :: x) l) :=
  ⟨1, by cases l <;> rfl⟩

theorem restartO (l x) : Reaches machine (finish o x (I :: l)) (finish b (I :: x) l) :=
  ⟨3, by cases l <;> rfl⟩

theorem frontier (w : Word) : Settles (finish b w []) := by
  generalize he : height w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    apply Rank.reaches_of_reaches (restart [] w)
    rcases ready t w with h | ⟨x, p, e⟩ | ⟨x, p, e⟩
    · exact h _
    · apply Rank.reaches_of_reaches ((p _).trans (restartZ _ _))
      exact prev _ (he ▸ e.drop (dropZ_check _)) _ rfl
    apply Rank.reaches_of_reaches ((p _).trans (restartO _ _))
    exact prev _ (he ▸ e.drop (dropO_check _)) _ rfl

structure Left (l : Word) : Prop where
  aEnd : ∀ r, Settles (exit 0 l r)
  bEnd : ∀ r, Settles (finish b r l)
  dEnd : ∀ r, Settles (exit 3 l r)

theorem Left.atB {l} (h : Left l) (w) : Settles (enter 1 l w) := by
  rcases ready f w with s | ⟨_, p, _⟩ | ⟨_, p, _⟩
  · exact s _
  · exact Rank.reaches_of_reaches (p l) (h.bEnd _)
  exact Rank.reaches_of_reaches (p l) (h.dEnd _)

theorem Left.zero {l} (h : Left l) : Left (O :: l) := by
  refine ⟨fun _ => ⟨1, rfl⟩, ?_, fun r => Rank.reaches_of_reaches
    ⟨1, by cases l <;> rfl⟩ (h.aEnd (I :: r))⟩
  intro w
  apply Rank.reaches_of_reaches (restart l w)
  rcases ready t w with s | ⟨x, p, _⟩ | ⟨x, p, _⟩
  · exact s _
  · exact Rank.reaches_of_reaches ((p _).trans (restartZ _ _)) (h.bEnd _)
  exact Rank.reaches_of_reaches ((p _).trans (restartO _ _)) (h.bEnd _)

theorem Left.one {l} (h : Left l) (sub : Left l.tail) : Left (I :: l) := by
  refine ⟨?_, fun w => Rank.reaches_of_reaches (restartO l w) (h.bEnd _),
    fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.dEnd (O :: r))⟩
  intro r
  cases l with
  | nil => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (h.atB (O :: O :: r))
  | cons j l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (sub.atB (j :: O :: r))

theorem left (l : Word) : Left l := by
  match l with
  | [] => exact ⟨fun _ => ⟨1, rfl⟩, frontier, fun _ => ⟨2, rfl⟩⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · exact (left l).zero
    exact (left l).one (left l.tail)
termination_by l.length
decreasing_by all_goals simp <;> omega

theorem atC (w : Word) (l) : Settles (enter 2 l w) := by
  induction w generalizing l with
  | nil => exact ⟨0, rfl⟩
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ (ih (O :: l))
    exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ ((left (I :: l)).atB w)

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (left (i :: l)).aEnd r
    · exact (left l).atB (i :: r)
    · exact atC (i :: r) l
    · exact (left (i :: l)).dEnd r

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 70947923 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 70947923) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Crawlers.T5
