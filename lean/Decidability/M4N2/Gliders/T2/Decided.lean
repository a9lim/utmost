import Utmost.Cell
import Decidability.M4N2.Gliders.T2.Wall

/-!
# Deciding T2

D consumes one right cell, possibly invoking a whole scan from
B before reaching the next. To enter this description from
arbitrary B, only a finite run of leading zeros on the left
needs to be considered.
-/

namespace Decidability.M4N2.Gliders.T2

open Utmost

theorem atD (w r) : Settles (D w r) := by
  induction r generalizing w with
  | nil => exact atBlank _
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · match w with
      | [] => exact Rank.reaches_of_reaches ⟨3, by cases r <;> rfl⟩ (ih (A []))
      | j :: w =>
        rcases bit j with rfl | rfl
        · exact Rank.reaches_of_reaches (drift w r) (ih _)
        apply Rank.reaches_of_reaches (down _ r)
        rcases totalM w (fun v _ => totalP v) (I :: r) with g | ⟨x,g⟩
        · exact g
        have h : Ret (I :: w) x := g.sound
        exact Rank.reaches_of_reaches ((h _).trans (up _ _)) (ih _)
    exact Rank.reaches_of_reaches (up w r) (ih _)

theorem atB (w r) : Settles (B w r) := by
  induction w generalizing r with
  | nil =>
    match r with
    | [] => exact ⟨3,rfl⟩
    | i :: r =>
      rcases bit i with rfl | rfl
      · exact ⟨0,rfl⟩
      exact Rank.reaches_of_reaches ⟨2, by cases r <;> rfl⟩ (atD (A []) r)
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · match r with
      | [] => exact Rank.reaches_of_reaches ⟨3, by cases w <;> rfl⟩ (ih [O,I])
      | j :: r =>
        rcases bit j with rfl | rfl
        · exact Rank.reaches_of_reaches (insert w r) (ih _)
        exact Rank.reaches_of_reaches ⟨2, by cases r <;> rfl⟩ (atD (A w) r)
    rcases totalM w (fun v _ => totalP v) r with g | ⟨x,g⟩
    · exact g
    have h : Ret (I :: w) x := g.sound
    exact Rank.reaches_of_reaches (h r) (atD _ _)

theorem atA (t : Tape 2) : Settles (.running 0 t) := by
  obtain ⟨l,i,r⟩ := t
  rcases bit i with rfl | rfl
  · exact ⟨1,rfl⟩
  exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (atB l (O :: r))

theorem settles (k) : Settles k := by
  match k with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact atA _
    · exact atB (i :: l) r
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (atA (Tape.atL l (I :: r)))
      exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (atD (O :: l) r)
    exact atD l (i :: r)

def decider := decideByStop machine perpetual settles

theorem code_eq : machine.code = 69870271 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 69870271) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Gliders.T2
