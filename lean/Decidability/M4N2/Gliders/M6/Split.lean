import Decidability.M4N2.Gliders.M6.Peel

/-!
# Returns indexed by the parity of the train length

The input to the inner pair of J calls is independent of
the train length. This includes the case of zero copies of 10.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m s : Nat} {t x y z : Word}

theorem split_power (p : Power clear (a+b) x y) :
    ∃ z, Power clear b x z ∧ Power clear a z y := by
  induction b generalizing x with
  | zero => exact ⟨_,.refl,p⟩
  | succ b ih =>
    cases p with
    | more h q =>
      obtain ⟨_,r,f⟩ := ih q
      exact ⟨_,.more h r,f⟩

theorem start_iff :
    R clear (start a b t) y ↔
      ∃ z, twice (E b t) z ∧ Power clear a z y := by
  constructor
  · intro p
    have q : Power clear (a+2) (E b t) y :=
      (power_iff (by decide : clear ≠ plain)).mpr
        ((r_iff (by decide : clear ≠ plain)).mp p)
    exact split_power q
  · rintro ⟨_,p,q⟩
    exact (p.swap q).resume

theorem even_iff :
    R clear (start a 0 (train (2*s) (I :: I :: x))) y ↔
      ∃ z, Power clear (2*s+2) (H x) z ∧ Power clear a (P z) y := by
  rw [start_iff]
  constructor
  · rintro ⟨_,p,q⟩
    obtain ⟨_,h,rfl⟩ := (even_train s).mp p
    exact ⟨_,h,q⟩
  · rintro ⟨z,h,q⟩
    exact ⟨_,(even_train s).mpr ⟨_,h,rfl⟩,q⟩

theorem odd_iff :
    R clear (start a 0 (train (2*s+1) (I :: x))) y ↔
      ∃ u v, twice x u ∧ inner (zeros (4*s+3) u) v ∧ Power clear a (O :: v) y := by
  rw [start_iff]
  constructor
  · rintro ⟨_,p,q⟩
    obtain ⟨_,_,h,j,rfl⟩ := (odd_train s).mp p
    exact ⟨_,_,h,j,q⟩
  · rintro ⟨_,_,h,j,q⟩
    exact ⟨_,(odd_train s).mpr ⟨_,_,h,j,rfl⟩,q⟩

theorem peel_run (k : Nat) :
    twice (H (ones k (U x))) y ↔
      ∃ u v, twice x u ∧ inner (zeros 3 u) v ∧ y = zeros k v := by
  induction k generalizing y with
  | zero =>
    constructor
    · intro p
      obtain ⟨_,g,j⟩ := peel_pair.mp p
      exact ⟨_,_,g,j,rfl⟩
    · rintro ⟨_,_,g,j,rfl⟩
      exact peel_pair.mpr ⟨_,g,j⟩
  | succ k ih =>
    constructor
    · intro p
      obtain ⟨_,q,rfl⟩ := peel_one.mp p
      obtain ⟨_,_,g,j,rfl⟩ := ih.mp q
      exact ⟨_,_,g,j,rfl⟩
    · rintro ⟨_,_,g,j,rfl⟩
      exact promote (ih.mpr ⟨_,_,g,j,rfl⟩)

theorem run_iff :
    R clear (start a b (tail n x)) y ↔
      ∃ u v z, twice x u ∧ inner (zeros 3 u) v ∧
        Power clear b (zeros (2*n+1) v) z ∧ Power clear a (O :: z) y := by
  have shift : inner (E b (tail n x)) (zeros (2*(b+1)) (I :: H (D n (I :: x)))) :=
    (first _).shift (2*b+2)
  rw [start_iff]
  constructor
  · rintro ⟨_,p,q⟩
    obtain ⟨_,f,g⟩ := two_iff.mp p
    rw [inner_unique f shift] at g
    obtain ⟨z,j,rfl⟩ := unwrap g
    obtain ⟨_,p,r⟩ := split_power (a := b) (b := 2) j
    obtain ⟨_,_,u,v,rfl⟩ := (peel_run (2*n+1)).mp p
    exact ⟨_,_,_,u,v,r,q⟩
  · rintro ⟨_,_,_,u,v,r,q⟩
    exact ⟨_,.two shift (((peel_run (2*n+1)).mpr ⟨_,_,u,v,rfl⟩).swap r).inner,q⟩

end Decidability.M4N2.Gliders.M6
