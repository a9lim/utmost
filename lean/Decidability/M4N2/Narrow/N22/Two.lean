import Decidability.M4N2.Narrow.N22.Bounds

/-!
# What remains at index two

To reach two on a term, a Beta response must pass through index
one on a deeper tail. Its output has a particularly simple H:
the next index is one. This breaks the possible cycle at Beta.
-/

namespace Decidability.M4N2.Narrow.N22

open Out

inductive Simple : Word → Prop where
  | s : Term x → Simple (S i x)
  | alpha : Term x → Simple (Alpha x)
  | beta : Term x → Simple (Beta x)

variable {i j k : Nat} {x y z : Word}

theorem Simple.one (s : Simple x) (h : H x k y) : k = 1 := by
  cases s with
  | s t => exact h.simpleS t
  | alpha t => exact (h.alpha t).1
  | beta => exact h.beta.1

theorem R.one (r : R 1 x 1 y) (t : Deep x) : Simple y := by
  cases t with
  | s => cases (Quiet.resp .s r (by decide)).1
  | @head v n a =>
    match n with
    | 0 => cases (Quiet.resp .ww r (by decide)).1
    | 1 =>
      obtain ⟨i,_,_,h,u,_⟩ := R.beta (x := v) r (by decide)
      obtain ⟨_,rfl⟩ := u.high_eq
      have l := h.bound a
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact .alpha h.term.2
      · exact .beta h.term.2
    | n+2 =>
      obtain ⟨_,_,_,b,rfl⟩ := R.gamma (i := n) r (by decide)
      exact .s b

theorem R.two (r : R j x 2 y) (t : Term x) : Simple y := by
  cases j with
  | succ j => have := (r.plus t).1; exfalso; omega
  | zero =>
    cases t with
    | s => cases (Quiet.resp .s r (by decide)).1
    | alpha => cases (Quiet.resp .ww r (by decide)).1
    | gamma => cases (r.gamma (by decide)).1
    | beta =>
      obtain ⟨i,_,_,h,u,e⟩ := r.beta (by decide)
      cases e
      cases i with
      | zero => exact u.one h.deep
      | succ i => cases u.high_eq.1

theorem H.oneS (h : H (S i x) 1 y) (u : R 1 y j z) : Quiet z := by
  cases h with
  | carry p | stop p => exact (Quiet.noD .s p).elim
  | @twice _ _ _ l _ _ _ p r v =>
    have t := (invRS p).term
    have b := r.bound t
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
    · cases v with
      | low _ g =>
        obtain ⟨_,_,_,rfl⟩ := Quiet.resp .s u (by decide)
        exact .s
    · obtain ⟨_,rfl⟩ := R.high_eq (i := 0) v
      obtain ⟨_,_,_,rfl⟩ := Quiet.resp .ww u (by decide)
      exact .s
    · obtain ⟨_,rfl⟩ := R.high_eq (i := 1) v
      obtain ⟨_,_,_,f,w,_⟩ := R.beta u (by decide)
      cases Nat.succ.inj (r.two t |>.one f)
      obtain ⟨_,rfl⟩ := R.high_eq (i := 0) w
      exact .ww

theorem R.zeroBeta (t : Deep x) (r : R 0 (Beta x) k y) : Quiet y := by
  obtain ⟨i,_,_,h,u,_⟩ := r.beta (by decide)
  cases t with
  | s =>
    have := h.bound .s
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h.oneS u
    · obtain ⟨_,rfl⟩ := R.high_eq (i := 0) u
      exact .ww
  | @head v n a =>
    match n with
    | 0 =>
      obtain ⟨e,q⟩ := H.alpha a h
      cases Nat.succ.inj e
      obtain ⟨_,_,_,rfl⟩ := q.resp u (by decide)
      exact .s
    | 1 =>
      obtain ⟨e,q⟩ := H.beta (x := v) h
      cases Nat.succ.inj e
      obtain ⟨_,_,_,rfl⟩ := q.resp u (by decide)
      exact .s
    | n+2 =>
      cases Nat.succ.inj (H.gamma (i := n) h)
      obtain ⟨_,rfl⟩ := R.high_eq (i := 0) u
      exact .ww

end Decidability.M4N2.Narrow.N22
