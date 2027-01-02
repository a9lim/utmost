import Decidability.M4N2.Narrow.N22.Two

/-!
# Termination of pairs of returns

DC means a D return followed by a C return. On S (i+1) x it
acts by R on i and x. S 0 cannot take a pair. The lemmas below
work backwards from tails where every pair lands at index zero.
-/

namespace Decidability.M4N2.Narrow.N22

open Out

inductive DC : Word → Word → Prop where
  | pair : G x (d y) → G y (c z) → DC z x

variable {i j k : Nat} {x y z : Word}

theorem invDC (p : DC y (S i x)) :
    ∃ j k z, i = j+1 ∧ R j x k z ∧ y = S k z := by
  cases p with
  | pair g t =>
    cases invGS g
    cases i with
    | zero =>
      rcases invU t with ⟨_,_,e⟩ | ⟨_,a,q,h,e⟩
      · cases e
      · cases a <;> cases e
        cases probeShape q
        obtain ⟨_,_,_,b⟩ := probeS h
        cases b
    | succ i =>
      obtain ⟨_,_,r,e⟩ := probeS t
      cases e
      exact ⟨_,_,_,rfl,r,rfl⟩

theorem dcZero (x) : Acc DC (S 0 x) := by
  constructor
  intro _ p
  obtain ⟨_,_,_,e,_⟩ := invDC p
  cases e

theorem dcNext (h : ∀ k y, R j x k y → Acc DC (S k y)) : Acc DC (S (j+1) x) := by
  constructor
  intro _ p
  obtain ⟨_,_,_,e,r,rfl⟩ := invDC p
  cases e
  exact h _ _ r

theorem dcHigh (i x) : Acc DC (S (i+2+1) x) := by
  apply dcNext
  intro _ _ r
  rw [r.high_eq.1]
  exact dcZero _

theorem Quiet.acc (q : Quiet x) (i) : Acc DC (S i x) := by
  cases i with
  | zero => exact dcZero _
  | succ i =>
    by_cases l : i ≤ 1
    · apply dcNext
      intro _ _ r
      rw [(q.resp r l).1]
      exact dcZero _
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
    exact dcHigh _ _

theorem dcGamma (i x n) : Acc DC (S n (Gamma i x)) := by
  cases n with
  | zero => exact dcZero _
  | succ j =>
    by_cases l : j ≤ 1
    · apply dcNext
      intro _ _ r
      obtain ⟨_,_,_,_,rfl⟩ := r.gamma l
      exact Quiet.acc .s _
    obtain ⟨j,rfl⟩ : ∃ m, j = m+2 := ⟨j-2, by omega⟩
    exact dcHigh _ _

theorem dcBetaOne (t : Deep x) : Acc DC (S 1 (Beta x)) := by
  apply dcNext (j := 0)
  intro k y r
  exact (R.zeroBeta t r).acc _

theorem dcBetaTwo (x) : Acc DC (S 2 (Beta x)) := by
  apply dcNext (j := 1)
  intro k y r
  obtain ⟨i,_,_,h,u,rfl⟩ := r.beta (by decide)
  obtain ⟨rfl,rfl⟩ := u.high_eq
  match i with
  | 0 => exact Quiet.acc .ww _
  | 1 => exact dcBetaOne h.deep
  | j+2 => exact dcGamma j _ _

theorem dcBeta (x i) : Acc DC (S i (Beta x)) := by
  match i with
  | 0 => exact dcZero _
  | 1 =>
    apply dcNext (j := 0)
    intro k y r
    obtain ⟨j,z,n,h,u,rfl⟩ := r.beta (by decide)
    cases j with
    | zero =>
      obtain ⟨b,t⟩ := u.plus h.term.2
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · cases u with
        | low => exact Quiet.acc .s _
      · cases u.one h.deep with
        | s => exact Quiet.acc .s _
        | alpha => exact Quiet.acc .ww _
        | beta => exact dcBetaTwo _
    | succ j =>
      obtain ⟨rfl,rfl⟩ := u.high_eq
      match j with
      | 0 => exact Quiet.acc .ww _
      | 1 => exact dcBetaOne h.deep
      | n+2 => exact dcGamma n _ _
  | 2 => exact dcBetaTwo _
  | j+3 => exact dcHigh j _

theorem Term.acc (t : Term x) (i) : Acc DC (S i x) := by
  cases t with
  | s => exact Quiet.acc .s _
  | alpha => exact Quiet.acc .ww _
  | beta => exact dcBeta _ _
  | gamma => exact dcGamma _ _ _

theorem dcS (i x) : Acc DC (S i x) := by
  constructor
  intro _ p
  obtain ⟨_,_,_,_,r,rfl⟩ := invDC p
  exact r.term.acc _

theorem Depth.acc (b : Depth i x) : Acc DC x := by
  induction i using Nat.strongRecOn generalizing x with
  | _ n ih =>
    constructor
    intro z p
    cases p with
    | pair g t =>
      cases b with
      | base u =>
        obtain ⟨_,_,rfl⟩ := (u.d_next g).c_next t
        exact dcS _ _
      | next u =>
        obtain ⟨_,_,a⟩ := (Depth.next u).after g
        obtain ⟨_,_,v⟩ := a.after t
        exact ih _ (by omega) v

theorem dcAll (x) : Acc DC x := by
  constructor
  intro z p
  cases p with
  | pair _ t =>
    obtain ⟨_,b⟩ := t.depth
    exact b.acc

end Decidability.M4N2.Narrow.N22
