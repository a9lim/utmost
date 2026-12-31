import Utmost.Cell
import Decidability.M4N2.Crawlers.T1.Tape

/-!
# Deciding T1 from all states on all finite-support tapes

A B on 0 returns to the right in B with 01 on the left,
unless it halts. A B on 1 or a D moves right immediately.
Induct on the unprocessed right half, then handle A and C.
-/

namespace Decidability.M4N2.Crawlers.T1

open Utmost

def d (l r : Word) : Config 4 2 := .running 3 (Tape.atR l r)

theorem atZero (l r) (next : ∀ x, Settles (finish x r)) : Settles (b l (O :: r)) := by
  match l with
  | [] => exact ⟨3, rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · match l with
      | [] => exact ⟨3, rfl⟩
      | j :: l =>
        rcases bit j with rfl | rfl
        · exact ⟨3, rfl⟩
        rcases allPass l with s | ⟨x, p⟩
        · exact s.sound r
        exact Rank.reaches_of_reaches (p.sound r) (next x)
    match l with
    | [] => exact Rank.reaches_of_reaches ⟨5, by cases r <;> rfl⟩ (next [I])
    | j :: l =>
      rcases bit j with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨5, by cases r <;> rfl⟩ (next (I :: l))
      exact Rank.reaches_of_reaches ⟨5, by cases r <;> rfl⟩ (next (O :: l))

theorem right (r : Word) : (∀ l, Settles (b l r)) ∧ ∀ l, Settles (d l r) := by
  induction r with
  | nil =>
    have h : ∀ l, Settles (b l []) := fun l => atZero l [] (fun x => (frontier x).sound)
    exact ⟨h, fun l => Rank.reaches_of_reaches ⟨1, rfl⟩ (h (I :: l))⟩
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · exact ⟨fun l => atZero l r (fun x => ih.1 (P x)),
        fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih.1 (I :: l))⟩
    exact ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih.2 (I :: l)),
      fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih.1 (O :: l))⟩

theorem atA (t : Tape 2) : Settles (.running 0 t) := by
  obtain ⟨l, i, r⟩ := t
  rcases bit i with rfl | rfl
  · exact ⟨1, rfl⟩
  match l with
  | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right (O :: O :: r)).1 [])
  | j :: l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right (j :: O :: r)).1 l)

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact atA _
    · exact (right (i :: r)).1 l
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (atA (Tape.atL l (I :: r)))
      match l with
      | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right (O :: I :: r)).2 [])
      | j :: l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right (j :: I :: r)).2 l)
    · exact (right (i :: r)).2 l

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 65277830 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 65277830) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Crawlers.T1
