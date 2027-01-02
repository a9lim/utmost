import Decidability.M4N2.CDScan.Plain.Counts

/-!
# The count on a suffix with an odd number of leading zeros
-/

namespace Decidability.M4N2.CDScan.Plain

open Decidability.M4N2.CDScan Variant Utmost

open Kind

variable {x y z : Word} {n a : Nat}

theorem odd_iff (f : Flip x z) :
    Runs up 2 (block a (O :: x)) y ↔
      (a = 0 ∧ ∃ v, Up z v ∧ y = P v) ∨
      ∃ m t, a = m+1 ∧ Down z t ∧ Follow m (P t) y := by
  rw [paired_iff]
  have b : Up (I :: I :: O :: x) (I :: I :: z) := .lift (.base f)
  constructor
  · rintro ⟨_,p,w,r,h⟩
    cases p.unique b
    cases r with
    | nil =>
      rcases up_ones_cases h with ⟨v,u,e⟩ | ⟨_,_,e,_,_⟩
      · exact Or.inl ⟨rfl,v,u,e⟩
      obtain ⟨_,e'⟩ := f.starts
      rw [e] at e'
      cases e'
    | cons g d =>
      obtain ⟨_,k,rfl⟩ := down_ones g
      exact Or.inr ⟨_,_,rfl,k,_,d,h⟩
  · rintro (⟨rfl,_,g,rfl⟩ | ⟨_,_,rfl,d,_,g,h⟩)
    · exact ⟨_,b,_,.nil,up_ones g⟩
    exact ⟨_,b,_,.cons (.lower (.lift d)) g,h⟩

theorem flip_size (f : Flip x z) : z.length = x.length + 2 := f.eval.size

theorem odd_shorter (f : Flip x y) (d : Down y z) :
    z.length < (block (n+1) (O :: x)).length := by
  have p := flip_size f
  have q := down_size d
  simp only [block,length_zeros,List.length_cons]
  omega

/-- For a positive number of pairs, the 0 immediately following
the first two ones must be followed by an even block of zeros,
a one and another zero. -/
theorem odd_gate (f : Flip x y) (d : Down y z) :
    ∃ k w, x = zeros (2*k) (T w) := by
  induction f generalizing z with
  | one =>
    obtain ⟨_,p,_⟩ := down_ones d
    have e := p.even.1
    cases e
    exact ⟨0,_,rfl⟩
  | pair _ ih =>
    obtain ⟨_,p,_⟩ := down_ones d
    obtain ⟨k,w,rfl⟩ := ih p
    exact ⟨k+1,w,rfl⟩

end Decidability.M4N2.CDScan.Plain
