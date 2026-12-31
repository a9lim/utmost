import Decidability.M4N2.Counters.T10.Stop

/-!
# All the returns with a zero on the left

The nested-looking moves on 100 and 1010 reduce to a single
recursive call each. If none of these rules applies the machine
halts, climbs, or crosses 11 and starts a wall on a shorter word.
-/

namespace Decidability.M4N2.Counters.T10

open Utmost

inductive Q : Word → Word → Prop where
  | nil : Q [] [I]
  | zero : Q [O] [I]
  | pair {w} : Q (P w) (I :: w)
  | last : Q [O,I] (Z [I])
  | digit {w x} : Q w x → Q (D w) (Z x)
  | climb {w x} : Q (I :: w) x → Q (I :: P w) (P x)
  | top : Q [I,O,I] (P (N []))
  | fork {w x} : Q w x → Q (I :: D w) (P (Y x))

theorem Q.ret {w x} (h : Q w x) : Ret w x := by
  induction h with
  | nil => exact retNil
  | zero => exact retZero
  | pair => exact retPair _
  | last => exact retLast
  | digit _ ih => exact retD ih
  | climb _ ih => exact retClimb ih
  | top => exact retForkLast
  | fork _ ih => exact retFork ih

theorem Q.bound {w x} (h : Q w x) : x.length ≤ w.length + 2 := by
  induction h with
  | nil | zero | last | top => decide
  | pair => exact Nat.le_add_right _ 3
  | digit _ ih => exact Nat.add_le_add_right ih 3
  | climb _ ih => exact Nat.add_le_add_right ih 2
  | fork _ ih => exact Nat.add_le_add_right ih 4

theorem Q.grows {w x} (h : Q w x) (eq : x.length = w.length + 2) : ∃ v, x = O :: v := by
  cases h with
  | nil | zero => contradiction
  | pair =>
    exfalso
    simp only [P, List.length_cons] at eq
    omega
  | _ => exact ⟨_,rfl⟩

theorem Q.starts {w x} (h : Q (I :: w) x) : ∃ v, x = P v := by
  cases h <;> exact ⟨_,rfl⟩

def Before (n : Nat) := ∀ w : Word, w.length < n → ∀ l, Settles (W w l)
def Scan (w : Word) := (∀ l, Settles (H w l)) ∨ ∃ x, Q w x

theorem Before.lower {m n} (h : Before n) (p : m ≤ n) : Before m :=
  fun w g l => h w (Nat.lt_of_lt_of_le g p) l

theorem scanN (n) (w : Word) (hw : w.length < n) (h : Before w.length) : Scan w := by
  induction n generalizing w with
  | zero => exact False.elim (Nat.not_lt_zero _ hw)
  | succ n ih =>
    match w with
    | [] => exact .inr ⟨_, .nil⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact .inr ⟨_, .zero⟩
        | j :: w =>
          rcases bit j with rfl | rfl
          · exact .inr ⟨_, .pair⟩
          match w with
          | [] => exact .inr ⟨_, .last⟩
          | a :: w =>
            rcases bit a with rfl | rfl
            · rcases ih w (by simp only [List.length_cons] at hw; omega) (h.lower (Nat.le_add_right _ 3)) with s | ⟨_, s⟩
              · exact .inl fun l => Rank.reaches_of_reaches (read w (O :: l)) (s (Z l))
              exact .inr ⟨_, .digit s⟩
            exact .inl fun l => halt _ _
      match w with
      | [] => exact .inl fun l => ⟨0,rfl⟩
      | j :: w =>
        rcases bit j with rfl | rfl
        · match w with
          | [] => exact .inl fun l => Rank.reaches_of_reaches (climbZero l) ⟨0,rfl⟩
          | a :: w =>
            rcases bit a with rfl | rfl
            · rcases ih (I :: w) (by simp only [List.length_cons] at hw ⊢; omega) (h.lower (Nat.le_add_right _ 2)) with s | ⟨_, s⟩
              · exact .inl fun l => Rank.reaches_of_reaches (climb w l) (s _)
              exact .inr ⟨_, .climb s⟩
            match w with
            | [] => exact .inr ⟨_, .top⟩
            | a :: w =>
              rcases bit a with rfl | rfl
              · rcases ih w (by simp only [List.length_cons] at hw; omega) (h.lower (Nat.le_add_right _ 4)) with s | ⟨_, s⟩
                · exact .inl fun l => Rank.reaches_of_reaches (fork w l) (s _)
                exact .inr ⟨_, .fork s⟩
              exact .inl fun l => Rank.reaches_of_reaches (skip _ _) (halt _ _)
        exact .inl fun l => Rank.reaches_of_reaches (skipTwo w (O :: l))
          (h w (Nat.lt_add_of_pos_right (by decide : 0 < 2)) _)

theorem scan (w) (h : Before w.length) : Scan w :=
  scanN _ w (Nat.lt_succ_self _) h

end Decidability.M4N2.Counters.T10
