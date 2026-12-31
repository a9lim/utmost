import Decidability.M4N2.Gliders.T24.Tape

/-!
# Termination of each individual left scan for T24

L reads a word on the left. T processes the pending 01 on the right.
The input measure counts the implicit 00 or 0 of an exit but excludes
the pending pair. The output budget includes the pair. Even in the
nested branch of T, both calls have strictly smaller input measure.
-/

namespace Decidability.M4N2.Gliders.T24

open Utmost Exit

inductive Op where
  | L (w : Word)
  | T (e : Exit)

open Op

inductive Eval : Op → Exit → Prop where
  | one {x} : Eval (L (I :: x)) (d x)
  | pair {x e f} : Eval (L x) e → Eval (T e) f → Eval (L (P x)) f
  | triple {x e} : Eval (L x) e → Eval (L (O :: Y x)) (V e)
  | done {x} : Eval (T (d x)) (d (Y x))
  | nested {x e f} : Eval (L (O :: x)) e → Eval (T e) f → Eval (T (b x)) (S f)

def Exit.len : Exit → Nat
  | b x => x.length + 2
  | d x => x.length + 1

def Op.need : Op → Nat
  | L x => x.length
  | T e => e.len

def Op.budget : Op → Nat
  | L x => x.length
  | T e => e.len + 2

def Op.start : Op → Word → Config 4 2
  | L x, r => F x r
  | T e, r => out e (U r)

theorem slen (e : Exit) : (S e).len = e.len + 1 := by cases e <;> rfl
theorem vlen (e : Exit) : (V e).len = e.len + 3 := by cases e <;> rfl

theorem bounded {o e} (h : Eval o e) : e.len ≤ o.budget := by
  induction h with
  | one | done => exact Nat.le_refl _
  | triple _ ih => rw [vlen]; exact Nat.add_le_add_right ih 3
  | pair _ _ ih jh => exact Nat.le_trans jh (Nat.add_le_add_right ih 2)
  | nested _ _ ih jh =>
    rw [slen]
    exact Nat.add_le_add_right (Nat.le_trans jh (Nat.add_le_add_right ih 2)) 1

theorem sound {o e} (h : Eval o e) (r) : Reaches machine (o.start r) (out e r) := by
  induction h generalizing r with
  | one => exact ⟨1, by cases r <;> rfl⟩
  | @pair x e f _ _ ih jh =>
    have step : Reaches machine (F (P x) r) (F x (U r)) := ⟨2, by cases x <;> rfl⟩
    exact step.trans ((ih (U r)).trans (jh r))
  | @triple x e _ ih =>
    have step : Reaches machine (F (O :: Y x) r) (F x (W r)) :=
      ⟨3, by cases x <;> rfl⟩
    exact step.trans ((ih (W r)).trans (triple _ r))
  | done => exact pairD _ _
  | nested _ _ ih jh =>
    exact (zeroB _ (I :: r)).trans ((ih (U (I :: r))).trans
      ((jh (I :: r)).trans (single _ r)))

def Total (o : Op) (r : Word) : Prop := Settles (o.start r) ∨ ∃ e, Eval o e

theorem totalN (n) (o : Op) (r : Word) (hn : o.need < n) : Total o r := by
  induction n generalizing o r with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    match o with
    | T (d x) => exact .inr ⟨_, .done⟩
    | T (b x) =>
      change x.length + 2 < n+1 at hn
      rcases ih (L (O :: x)) (U (I :: r)) (show x.length + 1 < n from by omega) with
        h | ⟨e, h⟩
      · exact .inl (Rank.reaches_of_reaches (zeroB _ _) h)
      have he : e.len ≤ x.length + 1 := bounded h
      rcases ih (T e) (I :: r) (show e.len < n from by omega) with g | ⟨f, g⟩
      · exact .inl (Rank.reaches_of_reaches ((zeroB _ _).trans (sound h _)) g)
      exact .inr ⟨_, .nested h g⟩
    | L [] => exact .inl ⟨0, rfl⟩
    | L (i :: w) =>
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact .inl ⟨0, rfl⟩
        | j :: w =>
          rcases bit j with rfl | rfl
          · change w.length + 2 < n+1 at hn
            have step : Reaches machine (F (P w) r) (F w (U r)) := ⟨2, by cases w <;> rfl⟩
            rcases ih (L w) (U r) (show w.length < n from by omega) with g | ⟨e, g⟩
            · exact .inl (Rank.reaches_of_reaches step g)
            have he : e.len ≤ w.length := bounded g
            rcases ih (T e) r (show e.len < n from by omega) with h | ⟨f, h⟩
            · exact .inl (Rank.reaches_of_reaches (step.trans (sound g _)) h)
            exact .inr ⟨_, .pair g h⟩
          match w with
          | [] => exact .inl ⟨3, rfl⟩
          | k :: w =>
            rcases bit k with rfl | rfl
            · change w.length + 3 < n+1 at hn
              rcases ih (L w) (W r) (show w.length < n from by omega) with h | ⟨e, h⟩
              · exact .inl (Rank.reaches_of_reaches ⟨3, by cases w <;> rfl⟩ h)
              exact .inr ⟨_, .triple h⟩
            exact .inl ⟨3, rfl⟩
      exact .inr ⟨_, .one⟩

theorem total (o : Op) (r) : Total o r := totalN (o.need + 1) o r (Nat.lt_succ_self _)

end Decidability.M4N2.Gliders.T24
