import Decidability.M4N2.Gliders.M6.Restricted

/-!
# Removing and inserting the start of a train

Moving a one past the pair of J calls adds a zero. Two
copies of 01 move past the same pair and add four zeros.
These identities also detect an undefined call.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m : Nat} {t x y z : Word}

theorem unwrap (p : inner (zeros (2*k) (I :: x)) y) :
    ∃ z, Power clear (k+1) x z ∧ y = O :: z := by
  obtain ⟨z,h,rfl⟩ := inner_even p
  exact ⟨z,(power_iff (by decide : clear ≠ plain)).mpr
    ((r_iff (by decide : clear ≠ plain)).mp h),rfl⟩

theorem two_iff : twice x y ↔ ∃ t, inner x t ∧ inner t y := by
  refine ⟨?_,fun ⟨_,p,q⟩ => .two p q⟩
  intro p
  cases p with
  | more h q =>
    cases q with
    | more g r => cases r; exact ⟨_,h,g⟩

theorem peel_one :
    twice (H (I :: x)) y ↔ ∃ z, twice (H x) z ∧ y = O :: z := by
  constructor
  · intro p
    obtain ⟨t,h,g⟩ := two_iff.mp p
    rw [inner_unique h (first x).inc.inc] at g
    exact unwrap (k := 1) g
  · rintro ⟨z,h,rfl⟩
    exact promote h

theorem peel_weave :
    twice (U (U x)) y ↔ ∃ z, twice x z ∧ y = zeros 4 z := by
  constructor
  · intro p
    obtain ⟨t,h,g⟩ := two_iff.mp p
    rw [inner_unique h (first (U x))] at g
    obtain ⟨u,f,rfl⟩ := inner_run (k := 3) (x := P (I :: x)) g
    obtain ⟨v,j,rfl⟩ := unwrap (k := 1) f
    exact ⟨_,j,rfl⟩
  · rintro ⟨z,h,rfl⟩
    exact weave h

theorem peel_pair :
    twice (H (U x)) y ↔ ∃ z, twice x z ∧ inner (zeros 3 z) y := by
  constructor
  · intro p
    obtain ⟨t,h,g⟩ := two_iff.mp p
    obtain ⟨v,f,rfl⟩ := inner_run (k := 2) (x := P (I :: x)) h
    obtain ⟨u,j,rfl⟩ := unwrap (k := 1) f
    exact ⟨u,j,g⟩
  · rintro ⟨z,h,g⟩
    exact afterPair h g

def weaveWord : Nat → Word → Word
  | 0, x => x
  | s+1, x => U (U (weaveWord s x))

theorem train_odd (s x) :
    train (2*s+1) (I :: x) = I :: U (weaveWord s x) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change T (T (train (2*s+1) (I :: x))) = _
    rw [ih]
    rfl

theorem peel_pairs (s : Nat) :
    twice (weaveWord s x) y ↔ ∃ z, twice x z ∧ y = zeros (4*s) z := by
  induction s generalizing y with
  | zero =>
    exact ⟨fun p => ⟨_,p,rfl⟩,fun ⟨_,p,e⟩ => e.symm ▸ p⟩
  | succ s ih =>
    rw [weaveWord,peel_weave]
    constructor
    · rintro ⟨_,p,rfl⟩
      obtain ⟨_,g,rfl⟩ := ih.mp p
      exact ⟨_,g,rfl⟩
    · rintro ⟨_,g,rfl⟩
      exact ⟨_,ih.mpr ⟨_,g,rfl⟩,rfl⟩

theorem odd_train (s : Nat) :
    twice (H (train (2*s+1) (I :: x))) y ↔
      ∃ u v, twice x u ∧ inner (zeros (4*s+3) u) v ∧ y = O :: v := by
  rw [train_odd,peel_one]
  constructor
  · rintro ⟨v,p,rfl⟩
    obtain ⟨_,g,j⟩ := peel_pair.mp p
    obtain ⟨u,h,rfl⟩ := (peel_pairs s).mp g
    exact ⟨u,v,h,j,rfl⟩
  · rintro ⟨u,v,h,j,rfl⟩
    exact ⟨v,peel_pair.mpr ⟨_,(peel_pairs s).mpr ⟨u,h,rfl⟩,j⟩,rfl⟩

theorem train_snoc (s x) : train (s+1) x = train s (T x) := by
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg T ih

theorem even_train (s : Nat) :
    twice (H (train (2*s) (I :: I :: x))) y ↔
      ∃ u, Power clear (2*s+2) (H x) u ∧ y = P u := by
  cases s with
  | zero =>
    change twice (H (I :: I :: x)) y ↔ _
    rw [peel_one]
    constructor
    · rintro ⟨_,p,rfl⟩
      obtain ⟨u,h,rfl⟩ := peel_one.mp p
      exact ⟨u,h,rfl⟩
    · rintro ⟨u,h,rfl⟩
      exact ⟨_,promote h,rfl⟩
  | succ s =>
    rw [Nat.mul_succ,train_snoc (2*s+1)]
    change twice (H (train (2*s+1) (I :: U (I :: x)))) y ↔ _
    rw [odd_train]
    have g : twice (U (I :: x)) (zeros 3 (A x)) :=
      .two (first _) (first _).inc.inc.inc
    have e : zeros (4*s+3) (zeros 3 (A x)) = zeros (2*(2*s+3)) (I :: H x) := by
      rw [← zeros_add,show 3+(4*s+3) = 2*(2*s+3) by omega]
    constructor
    · rintro ⟨u,v,h,j,rfl⟩
      obtain ⟨_,p,q⟩ := two_iff.mp h
      rw [inner_unique p (first _)] at q
      rw [inner_unique q (first _).inc.inc.inc] at j
      change inner (zeros (4*s+3) (zeros 3 (A x))) v at j
      rw [e] at j
      obtain ⟨_,r,rfl⟩ := unwrap j
      exact ⟨_,r,rfl⟩
    · rintro ⟨u,h,rfl⟩
      refine ⟨_,_,g,?_,rfl⟩
      rw [e]
      exact h.inner

end Decidability.M4N2.Gliders.M6
