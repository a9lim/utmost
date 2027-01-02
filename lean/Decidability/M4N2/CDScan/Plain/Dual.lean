import Decidability.M4N2.CDScan.Plain.Frames

/-!
# Exact conversion between the two kinds of runs
-/

namespace Decidability.M4N2.CDScan.Plain

open Decidability.M4N2.CDScan Variant Utmost

open Kind

variable {x y z : Word} {n : Nat}

theorem double_iff :
    Runs down n (P x) (P y) ↔ Runs up (2*n) x y := by
  induction n generalizing x with
  | zero =>
    change Runs down 0 (P x) (P y) ↔ Runs up 0 x y
    constructor <;> intro p <;> cases p <;> exact .nil
  | succ n ih =>
    rw [Nat.mul_succ]
    constructor
    · intro p
      cases p with
      | cons h t =>
        cases h with
        | wrap g f =>
          cases t with
          | nil => obtain ⟨_,e⟩ := f.starts; cases e
          | cons h => exact False.elim (no_down g.frame f h)
        | twice g q => exact .cons g (.cons q (ih.mp t))
    · intro p
      cases p with
      | cons g t =>
        cases t with
        | cons h u => exact .cons (.twice g h) (ih.mpr u)

theorem tail_iff :
    Runs down (n+1) (P x) y ↔ ∃ z, Runs up (2*n) x z ∧ Down (P z) y := by
  constructor
  · intro p
    obtain ⟨v,g,h⟩ := p.pop
    cases n with
    | zero => cases g; exact ⟨_,.nil,h⟩
    | succ n =>
      obtain ⟨_,u,f⟩ := g.pop
      cases n with
      | zero =>
        cases u
        obtain ⟨_,_,rfl,_⟩ := keep_pair f h
        exact ⟨_, double_iff.mp (.cons f .nil), h⟩
      | succ =>
        obtain ⟨_,a,b⟩ := u.pop
        obtain ⟨_,rfl⟩ := enter_pair b.frame f h
        exact ⟨_, double_iff.mp ((a.last b).last f), h⟩
  · rintro ⟨_,g,h⟩
    exact (double_iff.mpr g).last h

/-- All but the last down step after the first two are forced pairs
of up steps. The word used for these pairs is strictly shorter. -/
theorem count_iff :
    Up (zeros (2*(n+2)) x) y ↔
      ∃ s t v, Up x s ∧ Down s (P t) ∧ Runs up (2*n) t v ∧ Down (P v) y := by
  rw [pairs_iff]
  constructor
  · rintro ⟨_,p,q⟩
    cases q with
    | cons h t =>
      cases t with
      | cons g u =>
        obtain ⟨_,rfl⟩ := enter_pair p.frame h g
        obtain ⟨_,a,b⟩ := tail_iff.mp (.cons g u)
        exact ⟨_,_,_,p,h,a,b⟩
  · rintro ⟨_,_,_,p,h,g,q⟩
    exact ⟨_,p,.cons h (tail_iff.mpr ⟨_,g,q⟩)⟩

theorem test_shorter (p : Up x y) (q : Down y (P z)) :
    z.length = x.length + 1 := by
  have e : z.length + 2 = x.length + 1 + 2 :=
    (down_size q).trans (congrArg (· + 2) (up_size p))
  exact Nat.add_right_cancel e

end Decidability.M4N2.CDScan.Plain
