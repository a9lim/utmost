import Decidability.M4N2.CDScan.Rules

/-!
# Powers of the inner operation

An initial block of 2k zeros and a one translates into k+1
applications of J on the tail. This is the form used to compute
both glider families.
-/

namespace Decidability.M4N2.CDScan

open Variant

inductive Power (v : Variant) : Nat → Word → Word → Prop where
  | refl : Power v 0 x x
  | more : J v x y → Power v k y z → Power v (k+1) x z

variable {v : Variant} {x y z : Word} {k m n : Nat}

theorem Power.single (p : J v x y) : Power v 1 x y := .more p .refl

theorem Power.two (p : J v x y) (q : J v y z) : Power v 2 x z :=
  .more p (.single q)

theorem Power.swap (p : Power v n x y) (q : Power v m y z) : Power v (m+n) x z := by
  induction p with
  | refl => exact q
  | more h _ ih => exact .more h (ih q)

theorem Power.trans (p : Power v n x y) (q : Power v m y z) : Power v (n+m) x z :=
  Nat.add_comm m n ▸ p.swap q

theorem Power.last (p : Power v n x y) (q : J v y z) : Power v (n+1) x z :=
  p.trans (.single q)

theorem Power.tail (p : Power v (n+1) x y) : ∃ t, Power v n x t ∧ J v t y := by
  induction n generalizing x with
  | zero =>
    cases p with
    | more h t => cases t; exact ⟨_,.refl,h⟩
  | succ n ih =>
    cases p with
    | more h t =>
      obtain ⟨_,g,f⟩ := ih t
      exact ⟨_,.more h g,f⟩

theorem Power.resume (p : Power v (k+1) x y) : R v (zeros (2*k) (I :: x)) y := by
  induction k generalizing y with
  | zero =>
    obtain ⟨_,g,h⟩ := p.tail
    cases g
    exact .one h
  | succ k ih =>
    obtain ⟨_,g,h⟩ := p.tail
    exact .pair (ih g) h

theorem Power.inner (p : Power v (k+1) x y) : J v (zeros (2*k) (I :: x)) (O :: y) :=
  .even p.resume

theorem Act.inc (p : J v x y) : J v (I :: x) (O :: y) := .even (.one p)

theorem Act.shift (p : J v x y) (k) : J v (ones k x) (zeros k y) := by
  induction k with
  | zero => exact p
  | succ _ ih => exact ih.inc

theorem length_zeros (n x) : (zeros n x).length = x.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem length_ones (n x) : (ones n x).length = x.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- Each power statement is exact at the level of real restarts. -/
theorem power_iff (hv : v ≠ plain) :
    Power v (k+1) x y ↔ Return v (zeros (2*k) (I :: x)) y := by
  rw [← r_iff hv]
  refine ⟨Power.resume, ?_⟩
  induction k generalizing y with
  | zero =>
    intro h
    change R v (I :: x) y at h
    cases h with
    | one p => exact .single p
  | succ k ih =>
    intro h
    change R v (P (zeros (2*k) (I :: x))) y at h
    cases h with
    | pair g p => exact (ih g).last p

end Decidability.M4N2.CDScan
