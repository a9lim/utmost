import Decidability.M4N2.Gliders.T2.Total
import Decidability.M4N2.Gliders.T2.Weight

/-!
# T2 at a blank right edge

Each successful jump removes a leading 1 until the remaining
word starts with 01. From there the next jump, if needed, gives
011. Pairs of jumps now implement K. Its nine-state weight drops
until a stop or the glider.
-/

namespace Decidability.M4N2.Gliders.T2

open Utmost Mode

theorem baseN (n w) (h : measure w < n) : Settles (base w) := by
  induction n generalizing w with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    if g : color w = 7 then
      obtain ⟨_,rfl⟩ := seven g
      exact ⟨0,rfl⟩
    else
      rcases totalK w with e | ⟨x,e⟩
      · exact e
      have p := e.drop g
      exact Rank.reaches_of_reaches e.reaches (ih x (by omega))

theorem atBase (w) : Settles (base w) := baseN _ w (Nat.lt_succ_self _)

theorem atPair (w) : Settles (wall (A w)) := by
  rcases jump (A w) with g | ⟨x,g⟩
  · exact g
  have step := g.reaches
  cases g with
  | p0 s =>
    cases s with
    | z11 => exact atBase _
    | z101 => exact Rank.reaches_of_reaches step (atBase _)

def high : Word → Nat
  | 1 :: w => high w + 1
  | _ => 0

theorem highF {w x} (h : Eval f w x) : high x = high w + 1 := by
  induction w generalizing x with
  | nil => cases h
  | cons i w ih =>
    cases h with
    | f1 h => exact congrArg Nat.succ (ih h)
    | f01 => rfl

theorem highJump {w x} (h : Jump (I :: w) x) : high x = high w := by
  cases h with
  | p1 h => exact Nat.succ.inj (highF h)

theorem wallN (n w) (h : high w < n) : Settles (wall w) := by
  induction n generalizing w with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    rcases jump w with g | ⟨x,g⟩
    · exact g
    apply Rank.reaches_of_reaches g.reaches
    match w with
    | [] => cases g
    | i :: w =>
      rcases bit i with rfl | rfl
      · cases g with
        | p0 => exact atPair _
      have e := highJump g
      change high w + 1 < n + 1 at h
      exact ih x (by omega)

theorem atWall (w) : Settles (wall w) := wallN _ w (Nat.lt_succ_self _)

theorem atBlank (w) : Settles (D w []) := by
  match w with
  | [] => exact ⟨3,rfl⟩
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact ⟨0,rfl⟩
    rcases totalM w (fun v _ => totalP v) [I] with g | ⟨x,g⟩
    · exact Rank.reaches_of_reaches (down _ []) g
    cases g with
    | m11 => exact Rank.reaches_of_reaches (wall11 _) (atWall _)
    | m101 => exact atWall _

end Decidability.M4N2.Gliders.T2
