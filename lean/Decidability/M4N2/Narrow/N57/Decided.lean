import Decidability.M4N2.Narrow.N57.Frontier

/-!
# Deciding #57 from every starting configuration

Each 0 on the right calls a pass, using up that cell unless
the pass settles. This covers B with arbitrary right tape.
The other states reach B or halt in a bounded number of steps.
-/

namespace Decidability.M4N2.Narrow.N57

open Utmost

theorem right (r : Word) (w : Word) : Settles (enter 1 w r) := by
  induction r generalizing w with
  | nil => exact frontier _
  | cons j r ih =>
    rcases bit j with rfl | rfl
    · match w with
      | [] => exact Rank.reaches_of_reaches ⟨3, by cases r <;> rfl⟩ (ih [O,O])
      | i :: v =>
        rcases bit i with rfl | rfl
        · exact Rank.reaches_of_reaches ⟨3, by cases r <;> rfl⟩ (ih (O :: O :: v))
        · obtain ⟨x, e⟩ := eval v .g
          have a : Reaches machine (enter 1 (I :: v) (O :: r)) (start v r) := ⟨1, rfl⟩
          have b : G v x := realize e
          cases x with
          | none => exact Rank.reaches_of_reaches a (b _)
          | some x => exact Rank.reaches_of_reaches (a.trans (b _)) (ih _)
    · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih (I :: w))

theorem a (l : Word) (i : Fin 2) (r) : Settles (.running 0 ⟨l, i, r⟩) := by
  rcases bit i with rfl | rfl
  · match l with
    | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (right (O :: O :: r) [])
    | j :: l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (right (j :: O :: r) l)
  · exact ⟨1, rfl⟩

theorem d (l : Word) (i : Fin 2) (r) : Settles (.running 3 ⟨l, i, r⟩) := by
  rcases bit i with rfl | rfl
  · match l with
    | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (a [] O (I :: r))
    | j :: l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (a l j (I :: r))
  · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (right r (O :: l))

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact a l i r
    · exact right (i :: r) l
    · rcases bit i with rfl | rfl
      · match r with
        | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (d (O :: l) O [])
        | j :: r => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (d (O :: l) j r)
      · match l with
        | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (d [] O (O :: r))
        | j :: l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (d l j (O :: r))
    · exact d l i r

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem decided : MachineDecidedBy (TM.ofCode 4 2 837505686) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Narrow.N57
