import Decidability.M4N2.Narrow.N48.Tape

/-! # Deciding #48 by the same iteration as #49 -/

namespace Decidability.M4N2.Narrow.N48

open Utmost
open DScan (Word O I bit)
open DScan.Growing

def onZero (w l : Word) : Config 4 2 := .running 2 ⟨l, O, w⟩

theorem launch (w l) : Reaches machine (onZero (O :: w) l) (start w l) := ⟨1, rfl⟩

theorem frontier {w} (h : Finishes w) : Settles (enter (O :: w) []) := by
  induction h with
  | stop p => exact Rank.reaches_of_reaches (launch _ []) (ends p [])
  | next p _ ih => exact Rank.reaches_of_reaches ((launch _ []).trans (returns p [])) ih

theorem zero_all {l} (h : ∀ w, Settles (onZero (O :: w) l)) (r) : Settles (onZero r l) := by
  match r with
  | [] =>
    obtain ⟨k, hk⟩ := h []
    cases k with
    | zero => contradiction
    | succ k => exact ⟨k+1, hk⟩
  | j :: w =>
    rcases bit j with rfl | rfl
    · exact h _
    · exact ⟨2, rfl⟩

theorem left (l : Word) (r) : Settles (enter r l) := by
  induction l generalizing r with
  | nil => exact zero_all (l := []) (fun w => frontier (total w).1) _
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · apply zero_all (l := l)
      intro w
      cases (total w).1 with
      | stop p => exact Rank.reaches_of_reaches (launch _ l) (ends p _)
      | next p _ => exact Rank.reaches_of_reaches ((launch _ l).trans (returns p _)) (ih _)
    · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih (O :: r))

theorem b (t : Tape 2) : Settles (.running 1 t) := by
  obtain ⟨l, i, r⟩ := t
  rcases bit i with rfl | rfl
  · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (left l (I :: r))
  · match r with
    | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (left (O :: I :: l) [])
    | j :: r => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (left (j :: I :: l) r)

theorem a (l : Word) (i : Fin 2) (r) : Settles (.running 0 ⟨l, i, r⟩) := by
  induction l generalizing i r with
  | nil =>
    rcases bit i with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (b (Tape.atR [I] r))
  | cons j l ih =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, rfl⟩ (ih j (O :: r))
    · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (b (Tape.atR (I :: j :: l) r))

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact a l i r
    · exact b _
    · exact left (i :: l) r
    · rcases bit i with rfl | rfl
      · match r with
        | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (a (O :: l) O [])
        | j :: r => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (a (O :: l) j r)
      · exact ⟨1, rfl⟩

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine escape settles

theorem decided : MachineDecidedBy (TM.ofCode 4 2 765215441) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop escape_sound settles

end Decidability.M4N2.Narrow.N48
