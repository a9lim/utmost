import Decidability.M4N2.Narrow.N22.Alpha

/-!
# Bounds on the indices of successive responses

After one response the tail is a Term. On such tails an index
of at most two is returned. A second distinction, Deep, will
control the case in which the next tail begins with Beta.
-/

namespace Decidability.M4N2.Narrow.N22

open Out

inductive Deep : Word → Prop where
  | s : Deep (S i x)
  | head : Term x → Deep (W (headS i x))

variable {i j k : Nat} {x y z : Word}

theorem invHB (p : Probe (Beta x) (d (S i y))) : H x i y := by
  obtain ⟨_,_,h,e⟩ := probeBeta p
  obtain ⟨rfl,rfl⟩ := S.inj (Out.d.inj e)
  exact h

theorem invRS (p : Probe (S i x) (c (S j y))) : R i x j y := by
  obtain ⟨_,_,h,e⟩ := probeS p
  obtain ⟨rfl,rfl⟩ := S.inj (Out.c.inj e)
  exact h

theorem R.beta (r : R j (Beta x) k y) (l : j ≤ 1) :
    ∃ i z n, H x (i+1) z ∧ R (i+1+j) z n y ∧ k = n+1 := by
  cases r with
  | high => exfalso; omega
  | low _ p => obtain ⟨_,_,_,e⟩ := probeBeta p; cases e
  | @more _ i _ _ _ _ _ p u =>
    have h := invHB p
    have := h.term.1
    cases i with
    | zero => exfalso; omega
    | succ i => exact ⟨_,_,_,h,u,rfl⟩

theorem R.gamma (r : R j (Gamma i x) k y) (l : j ≤ 1) :
    k = 1 ∧ ∃ n w, Term w ∧ y = S n w := by
  cases r with
  | high => exfalso; omega
  | low _ p => obtain ⟨_,_,_,e⟩ := probeGamma p; cases e
  | more _ p u =>
    obtain ⟨_,_,_,e⟩ := probeGamma p
    obtain ⟨rfl,rfl⟩ := S.inj (Out.d.inj e)
    rw [Nat.zero_add] at u
    cases u with
    | high => exfalso; omega
    | low _ v => exact ⟨rfl,_,_,(invRS v).term,rfl⟩
    | more _ v _ => exact (Quiet.noD .s v).elim

theorem R.plus (r : R (j+1) x k y) (t : Term x) : k ≤ 1 ∧ Deep y := by
  cases j with
  | succ j =>
    obtain ⟨rfl,rfl⟩ := r.high_eq
    exact ⟨by decide,.head t⟩
  | zero =>
    cases t with
    | s =>
      obtain ⟨rfl,_,_,rfl⟩ := Quiet.resp .s r (by decide)
      exact ⟨by decide,.s⟩
    | alpha =>
      obtain ⟨rfl,_,_,rfl⟩ := Quiet.resp .ww r (by decide)
      exact ⟨by decide,.s⟩
    | gamma =>
      obtain ⟨rfl,_,_,_,rfl⟩ := r.gamma (by decide)
      exact ⟨by decide,.s⟩
    | beta =>
      obtain ⟨_,_,_,h,u,rfl⟩ := r.beta (by decide)
      obtain ⟨rfl,rfl⟩ := u.high_eq
      exact ⟨by decide,.head h.term.2⟩

theorem H.deep (h : H x k y) : Deep y := by
  induction h with
  | carry _ _ ih => exact ih
  | stop => exact .s
  | twice _ r u => exact (u.plus r.term).2

theorem R.bound (r : R j x k y) (t : Term x) : k ≤ 2 := by
  cases j with
  | succ j => have := (r.plus t).1; omega
  | zero =>
    cases t with
    | s => rw [(Quiet.resp .s r (by decide)).1]; decide
    | alpha => rw [(Quiet.resp .ww r (by decide)).1]; decide
    | gamma => rw [(r.gamma (by decide)).1]; decide
    | beta =>
      obtain ⟨_,_,_,h,u,rfl⟩ := r.beta (by decide)
      exact Nat.succ_le_succ (u.plus h.term.2).1

theorem H.simpleS (h : H (S i x) k y) (t : Term x) : k = 1 := by
  cases h with
  | carry p | stop p => exact (Quiet.noD .s p).elim
  | @twice _ _ _ j z _ _ p r u =>
    have b := (invRS p).bound t
    cases j with
    | succ j => rw [u.high_eq.1]
    | zero =>
      have q : Quiet z := by
        cases r with
        | low => exact .s
        | @high i x =>
          have : i = 0 := by omega
          subst i
          exact .ww
      rw [(q.resp u (by decide)).1]

theorem H.gamma (h : H (Gamma i x) k y) : k = 2 := by
  cases h with
  | carry p f =>
    obtain ⟨_,_,r,e⟩ := probeGamma p
    obtain ⟨_,rfl⟩ := S.inj (Out.d.inj e)
    rw [f.simpleS r.term]
  | stop p => obtain ⟨_,_,_,e⟩ := probeGamma p; cases (S.inj (Out.d.inj e)).1
  | twice p => obtain ⟨_,_,_,e⟩ := probeGamma p; cases e

theorem H.beta (h : H (Beta x) k y) : k = 1 ∧ Quiet y := by
  cases h with
  | carry p => have := (invHB p).term.1; exfalso; omega
  | stop => exact ⟨rfl,.s⟩
  | twice p => obtain ⟨_,_,_,e⟩ := probeBeta p; cases e

theorem H.bound (h : H x k y) (t : Term x) : k ≤ 2 := by
  cases h with
  | stop => decide
  | twice _ r u => exact Nat.succ_le_succ (u.plus r.term).1
  | carry p f =>
    cases t with
    | s => exact (Quiet.noD .s p).elim
    | alpha => exact (noWW p).elim
    | beta => have := (invHB p).term.1; exfalso; omega
    | gamma =>
      obtain ⟨_,_,r,e⟩ := probeGamma p
      obtain ⟨_,rfl⟩ := S.inj (Out.d.inj e)
      rw [f.simpleS r.term]; decide

end Decidability.M4N2.Narrow.N22
