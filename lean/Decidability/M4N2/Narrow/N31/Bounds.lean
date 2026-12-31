import Decidability.M4N2.Narrow.N31.Cost

/-!
# Descent at the left frontier of #31

At the frontier we measure the word after its leading 1.
A C return entails a second visit whose outcome is forced.
The charge for both visits is included in `b_bonus`.
-/

namespace Decidability.M4N2.Narrow.N31

open Phase Out

variable {w x : Word} {u : Out}

theorem Scan.bound (p : Scan w u) : Bound w u := by
  induction p with
  | nil | single | end0 | end1 | ic => trivial
  | @pair w =>
    have h := pair_check (color w)
    simp only [Bound, cost, color, if_pos, if_false, show I ≠ O by decide]
    exact ⟨h.1, by omega⟩
  | @ib w x _ ih =>
    simp only [Bound, cost, color, if_pos, if_false, show I ≠ O by decide] at ih ⊢
    obtain ⟨a, h⟩ := ib_check (color w) (color x) ih.1
    exact ⟨a, by omega⟩
  | @id w x _ ih =>
    simp only [Bound, cost, color, if_pos, if_false, show I ≠ O by decide] at ih ⊢
    obtain ⟨a, h⟩ := id_check (color w) (color x) ih.1
    exact ⟨a, by omega⟩
  | @oc w x _ ih =>
    simp only [Bound, cost, color, if_pos, if_false, show I ≠ O by decide] at ih ⊢
    obtain ⟨a, h⟩ := oc_check (color w) (color x) ih.1
    exact ⟨a, by omega⟩
  | @od w x _ ih =>
    simp only [Bound, cost, color, if_pos, if_false, show I ≠ O by decide] at ih ⊢
    obtain ⟨a, h⟩ := od_check (color w) (color x) ih.1
    exact ⟨a, by omega⟩
  | @again w x t _ _ ih ig =>
    cases t with
    | stop => trivial
    | ret q y =>
      simp only [Bound, cost, color, if_pos] at ih ig ⊢
      obtain ⟨a, h⟩ := again_check q (color w) (color x) ih.1 (color y) ig.1
      exact ⟨a, by omega⟩

theorem pair_lt (w) : measure (P w) < measure (I :: w) := by
  have h := pair_bonus (color w)
  simp only [measure, cost, color, if_pos, if_false, show I ≠ O by decide]
  omega

theorem Scan.b_lt (p : Scan (O :: w) (ret b x)) :
    measure (P (O :: x)) < measure (O :: w) := by
  have a := p.bound
  simp only [measure, Bound, cost, color, if_pos, if_false, show I ≠ O by decide] at a ⊢
  have h := b_bonus (color w) (color x) a.1
  omega

theorem Scan.d_lt (p : Scan (O :: w) (ret d x)) :
    measure (O :: x) < measure (O :: w) := by
  have a := p.bound
  simp only [measure, Bound, cost, color, if_pos] at a ⊢
  have h := d_bonus (color w) (color x) a.1
  omega

end Decidability.M4N2.Narrow.N31
