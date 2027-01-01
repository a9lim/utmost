import Decidability.M4N2.CDScan.Plain.Reduce

/-!
# Two operations on the first run of ones

Prepending two ones to an up input prepends two zeros to
the result. Applying Flip to a frame gives an up input on
which the first pair of ones is replaced by 11110.
-/

namespace Decidability.M4N2.CDScan.Plain

open Decidability.M4N2.CDScan Variant Utmost

open Kind

def block (a : Nat) (x : Word) := zeros (2*a) (I :: I :: x)

inductive Insert : Word → Word → Prop where
  | start : Insert (I :: I :: x) (I :: I :: H x)
  | pair : Insert x y → Insert (P x) (P y)

variable {x y z : Word} {n : Nat}

theorem up_ones (p : Up x y) : Up (I :: I :: x) (P y) := .lift (.lower p)

theorem up_ones_cases (p : Up (I :: I :: x) y) :
    (∃ t, Up x t ∧ y = P t) ∨ ∃ u v, x = O :: u ∧ Flip u v ∧ y = I :: I :: v := by
  cases p with
  | lift g =>
    cases g with
    | lower h => exact Or.inl ⟨_,h,rfl⟩
    | base f => exact Or.inr ⟨_,_,rfl,f,rfl⟩

theorem insert_form (p : Insert x y) : ∃ n w, x = block n w ∧ y = block n (H w) := by
  induction p with
  | start => exact ⟨0,_,rfl,rfl⟩
  | pair _ ih =>
    obtain ⟨m,w,rfl,rfl⟩ := ih
    exact ⟨m+1,w,rfl,rfl⟩

theorem insert_block (n w) : Insert (block n w) (block n (H w)) := by
  induction n with
  | zero => exact .start
  | succ _ ih => exact .pair ih

theorem Frame.insert (p : Frame x) : ∃ y, Insert x y := by
  obtain ⟨n,w,rfl⟩ := p
  exact ⟨_,insert_block n w⟩

theorem Frame.flip (p : Frame x) : ∃ y, Flip x y := by
  obtain ⟨_,g⟩ := p.insert
  clear p
  induction g with
  | start => exact ⟨_,.one⟩
  | pair _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.pair h⟩

theorem insert_up (g : Insert x y) (f : Flip x z) : Up z y := by
  induction g generalizing z with
  | start =>
    cases f
    exact .lift (.base .one)
  | pair _ ih =>
    cases f with
    | pair h => exact up_ones (ih h)

theorem insert_iff (p : Frame x) (f : Flip x z) : Insert x y ↔ Up z y := by
  refine ⟨fun g => insert_up g f, ?_⟩
  intro h
  obtain ⟨_,g⟩ := p.insert
  cases h.unique (insert_up g f)
  exact g

end Decidability.M4N2.CDScan.Plain
