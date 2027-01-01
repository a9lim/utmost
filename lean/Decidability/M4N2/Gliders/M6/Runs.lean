import Decidability.M4N2.Gliders.M6.Gaps

/-!
# Two simultaneous output restrictions for M6

R on a positive even run of zeros and J on 0x can call
one another with a strictly shorter result. The second claim
is only needed for an odd number of leading zeros.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

structure Below (m : Nat) : Prop where
  outer : ∀ {a b t y}, R clear (start a b t) y → y.length < m → Rich y
  firstZero : ∀ {x y}, inner (O :: x) y → y.length < m → Marked y

variable {a b k n m : Nat} {t x y z : Word}

theorem Below.even (ih : Below m) (p : inner (start a b t) y)
    (le : y.length ≤ m) : Rich y := by
  obtain ⟨v,h,rfl⟩ := inner_even (k := a+1) p
  exact (ih.outer h (Nat.lt_of_succ_le le)).zero

theorem Below.positive (ih : Below m) (p : inner (zeros k (B b t)) y)
    (le : y.length ≤ m) (pos : 0 < k) (f : k % 2 = 1 → Fits b t) :
    Rich y := by
  by_cases e : k % 2 = 1
  · have g := f e
    rw [show k = 2*(k/2)+1 by omega] at p
    rw [inner_odd p]
    exact .even 0 _ g
  · rw [show k = 2*(k/2-1)+2 by omega] at p
    exact ih.even p le

theorem Below.step (ih : Below m) (h : Rich x) (p : inner x y)
    (le : y.length ≤ m) : Rich y := by
  cases h with
  | @even n t k b f =>
    cases k with
    | zero =>
      obtain ⟨v,g,rfl⟩ := inner_run (k := 2*b+3) (x := O :: E n t) p
      obtain rfl := inner_unique g (first (D n t))
      exact .odd (2*b) f
    | succ k =>
      exact ih.positive p le (by omega) (fun _ => ⟨.even _ _,fun _ => ⟨_,_,rfl⟩⟩)
  | odd k f =>
    exact ih.positive (b := 0) p le (by omega) (fun _ => ⟨f.odd,fun e => False.elim (e rfl)⟩)

theorem Below.returning (ih : Below m) (p : R clear (start a b t) y)
    (le : y.length ≤ m) : Rich y := by
  cases p with
  | pair h j =>
    have sz := inner_size j
    cases a with
    | succ a => exact ih.step (ih.outer h (by omega)) j le
    | zero =>
      cases h with
      | one g =>
        obtain ⟨v,f,rfl⟩ := inner_run (k := 2*b+2) g
        have lt : v.length < m := by rw [length_zeros] at sz; omega
        obtain ⟨k,d,u,rfl,q⟩ := ih.firstZero f lt
        rw [← zeros_add] at j
        exact ih.positive j le (by omega) (fun e => q (by omega))


theorem Below.afterShape (ih : Below m) (p : inner (zeros k (B b t)) y)
    (lt : y.length < m) : Marked (O :: y) := by
  by_cases e : k % 2 = 1
  · rw [show k = 2*(k/2)+1 by omega] at p
    rw [inner_odd p]
    exact ⟨1,_,_,rfl,fun _ => ⟨.even _ _,fun _ => ⟨_,_,rfl⟩⟩⟩
  · by_cases eq : k = 0
    · subst k
      obtain ⟨v,f,rfl⟩ := inner_run (k := 2*b+3) (x := O :: t) p
      rw [length_zeros] at lt
      obtain ⟨r,d,u,rfl,q⟩ := ih.firstZero f (by omega)
      rw [← zeros_add]
      exact ⟨r+(2*b+3)+1,d,u,rfl,fun e => q (by omega)⟩
    · rw [show k = 2*(k/2-1)+2 by omega] at p
      exact (ih.even p (Nat.le_of_lt lt)).zero.marked

theorem Below.leading (ih : Below m) (p : inner (O :: t) y)
    (le : y.length ≤ m) : Marked y := by
  generalize e : O :: t = w at p
  cases p with
  | odd k u => exact ⟨0,k,u,rfl,fun h => False.elim (by omega)⟩
  | even p =>
    cases p with
    | one g => cases e
    | pair g j =>
      obtain ⟨k,b,u,rfl⟩ := shape g
      exact ih.afterShape j (Nat.lt_of_succ_le le)

theorem below (m) : Below m := by
  induction m with
  | zero => exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih => exact ⟨fun p h => ih.returning p (Nat.le_of_lt_succ h),
      fun p h => ih.leading p (Nat.le_of_lt_succ h)⟩

theorem rich (p : R clear (start a b t) y) : Rich y :=
  (below _).outer p (Nat.lt_succ_self _)

theorem marked (p : inner (O :: t) y) : Marked y :=
  (below _).firstZero p (Nat.lt_succ_self _)

end Decidability.M4N2.Gliders.M6
