import Decidability.M4N2.CDScan.Plain.Classify

/-!
# Leading pairs of zeros count successive down steps
-/

namespace Decidability.M4N2.CDScan.Plain

open Decidability.M4N2.CDScan Variant Utmost

open Kind

inductive Runs (k : Kind) : Nat → Word → Word → Prop where
  | nil : Runs k 0 x x
  | cons : Move k x y → Runs k n y z → Runs k (n+1) x z

variable {x y z w : Word} {k : Kind} {n : Nat}

theorem Runs.last (p : Runs k n x y) (q : Move k y z) : Runs k (n+1) x z := by
  induction p with
  | nil => exact .cons q .nil
  | cons f _ ih => exact .cons f (ih q)

theorem Runs.pop (p : Runs k (n+1) x y) : ∃ t, Runs k n x t ∧ Move k t y := by
  induction n generalizing x with
  | zero =>
    cases p with
    | cons h t => cases t; exact ⟨_,.nil,h⟩
  | succ n ih =>
    cases p with
    | cons h t =>
      obtain ⟨_,g,f⟩ := ih t
      exact ⟨_,.cons h g,f⟩

theorem Runs.unique (p : Runs k n x y) (q : Runs k n x z) : y = z := by
  induction p generalizing z with
  | nil => cases q; rfl
  | cons g _ ih =>
    cases q with
    | cons h t => cases g.unique h; exact ih t

theorem pairs_iff : Up (zeros (2*n) x) y ↔ ∃ z, Up x z ∧ Runs down n z y := by
  induction n generalizing y with
  | zero =>
    exact ⟨fun p => ⟨_,p,.nil⟩,fun ⟨_,p,q⟩ => by cases q; exact p⟩
  | succ n ih =>
    change Up (P (zeros (2*n) x)) y ↔ _
    constructor
    · intro p
      cases p with
      | next g h =>
        obtain ⟨_,a,b⟩ := ih.mp g
        exact ⟨_,a,b.last h⟩
    · rintro ⟨_,g,h⟩
      obtain ⟨_,a,b⟩ := h.pop
      exact .next (ih.mpr ⟨_,g,a⟩) b

theorem Flip.starts (p : Flip x y) : ∃ t, y = I :: t := by
  cases p <;> exact ⟨_,rfl⟩

/-- A down step between words with two leading zeros stands
for precisely two up steps between the stripped words. -/
theorem twice_iff : Down (P x) (P y) ↔ ∃ z, Up x z ∧ Up z y := by
  refine ⟨?_,fun ⟨_,g,h⟩ => .twice g h⟩
  intro p
  cases p with
  | wrap _ f => obtain ⟨_,e⟩ := f.starts; cases e
  | twice g h => exact ⟨_,g,h⟩

theorem up_pair (p : Up (P x) y) : ∃ z, Up x z ∧ Down z y := by
  cases p with
  | next g h => exact ⟨_,g,h⟩

theorem strip_blocked (p : Up (P x) y) (q : Up x z) (r : Up z w) : False := by
  obtain ⟨_,g,h⟩ := up_pair p
  cases q.unique g
  exact disjoint r h

end Decidability.M4N2.CDScan.Plain
