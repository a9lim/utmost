import Decidability.M4N2.Gliders.T2.Stop

/-!
# Termination of each individual T2 scan

Bound the inputs to P by length. To use M on the result of P(v)
requires P on words of length at most |v|, since M first removes
three cells. Z can consume an arbitrary run of zeros, increasing
the pending count by one each time.
-/

namespace Decidability.M4N2.Gliders.T2

open Utmost Mode

def TotalP (w) := ∀ r, Settles (B (X w) r) ∨ ∃ x, Eval p w x

def Before (n : Nat) := ∀ v : Word, v.length < n → TotalP v

theorem single (r) : Settles (B [I] r) := ⟨3,rfl⟩
theorem pair (r) : Settles (B [I,O] r) := ⟨3,rfl⟩
theorem bomb (v r) : Settles (B (I :: O :: O :: v) r) := ⟨3,rfl⟩

theorem totalM (w : Word) (h : ∀ v : Word, v.length + 3 ≤ w.length + 1 → TotalP v) (r) :
    Settles (B (I :: w) r) ∨ ∃ x, Eval m (I :: w) x := by
  match w with
  | [] => exact .inl (single _)
  | i :: w =>
    rcases bit i with rfl | rfl
    · match w with
      | [] => exact .inl (pair _)
      | j :: w =>
        rcases bit j with rfl | rfl
        · exact .inl (bomb _ _)
        rcases h w (Nat.le_refl _) r with g | ⟨x,g⟩
        · exact .inl g
        exact .inr ⟨_, .m101 g⟩
    exact .inr ⟨_, .m11⟩

theorem nested {n} (h : Before n) (w : Word) (hw : w.length < n) (k r) :
    Settles (B (X w) (O :: ones (k+1) (O :: r))) ∨ ∃ x y, Eval p w x ∧ Eval m x y := by
  rcases h w hw (O :: ones (k+1) (O :: r)) with g | ⟨x,g⟩
  · exact .inl g
  obtain ⟨v,rfl⟩ := g.lead
  have e : v.length + 1 = w.length + 3 := g.len
  rcases totalM v (fun a ha => h a (by omega)) (ones (k+2) (O :: r)) with t | ⟨y,t⟩
  · have s : Ret (X w) (I :: v) := g.sound
    exact .inl (Rank.reaches_of_reaches ((s _).trans (down _ _)) t)
  exact .inr ⟨_,_,g,t⟩

theorem totalZ {n} (h : Before n) (w : Word) (hw : w.length < n) (k r) :
    Settles (B w (pending k r)) ∨ ∃ x, Eval z w x := by
  induction w generalizing k with
  | nil => exact .inl ⟨0,rfl⟩
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · rcases ih (Nat.lt_of_succ_lt hw) (k+1) with g | ⟨x,g⟩
      · exact .inl (Rank.reaches_of_reaches (insert w _) g)
      exact .inr ⟨_, .z0 g⟩
    match w with
    | [] => exact .inl (single _)
    | i :: w =>
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact .inl (pair _)
        | j :: w =>
          rcases bit j with rfl | rfl
          · exact .inl (bomb _ _)
          change w.length + 3 < n at hw
          rcases nested h w (by omega) (k+1) r with g | ⟨x,y,g,t⟩
          · exact .inl g
          exact .inr ⟨_, .z101 g t⟩
      exact .inr ⟨_, .z11⟩

theorem totalStep (w : Word) (h : Before w.length) : TotalP w := by
  intro r
  match w with
  | [] => exact .inl (Rank.reaches_of_reaches (cross [] r) ⟨0,rfl⟩)
  | i :: w =>
    rcases bit i with rfl | rfl
    · rcases totalZ h w (Nat.lt_succ_self _) 0 r with g | ⟨x,g⟩
      · exact .inl (Rank.reaches_of_reaches ((cross _ _).trans (insert w _)) g)
      exact .inr ⟨_, .p0 g⟩
    match w with
    | [] => exact .inl (Rank.reaches_of_reaches (cross _ _) (single _))
    | i :: w =>
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact .inl (Rank.reaches_of_reaches (cross _ _) (pair _))
        | j :: w =>
          rcases bit j with rfl | rfl
          · exact .inl (Rank.reaches_of_reaches (cross _ _) (bomb _ _))
          rcases nested h w (Nat.lt_add_of_pos_right (by decide : 0 < 3)) 0 r with
            g | ⟨x,y,g,t⟩
          · exact .inl (Rank.reaches_of_reaches (cross _ _) g)
          exact .inr ⟨_, .p1 (.f01 g t)⟩
      rcases h (I :: w) (Nat.lt_succ_self _) (I :: r) with g | ⟨x,g⟩
      · exact .inl (Rank.reaches_of_reaches (strip _ _) g)
      cases g with
      | p1 g => exact .inr ⟨_, .p1 (.f1 g)⟩

theorem before (n) : Before n := by
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro w h
    exact totalStep w (fun v g => ih v (by omega))

theorem totalP (w) : TotalP w := totalStep w (before _)

theorem jump (w) : Settles (wall w) ∨ ∃ x, Jump w x := by
  rcases totalP w [I] with g | ⟨x,g⟩
  · exact .inl (Rank.reaches_of_reaches (down _ []) g)
  obtain ⟨v,rfl⟩ := g.lead
  exact .inr ⟨_,g⟩

theorem totalK (w) : Settles (base w) ∨ ∃ x, K w x := by
  rcases jump (A (Y w)) with g | ⟨x,g⟩
  · exact .inl (Rank.reaches_of_reaches (jumpY w).reaches g)
  cases g with
  | p0 g =>
    cases g with
    | z101 h g =>
      cases h with
      | p1 h => exact .inr ⟨_,_,h,g⟩

end Decidability.M4N2.Gliders.T2
