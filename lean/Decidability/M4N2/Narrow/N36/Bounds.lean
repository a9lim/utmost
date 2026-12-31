import Decidability.M4N2.Narrow.N36.Cost

/-!
# Termination of each scan and decrease across two C returns
-/

namespace Decidability.M4N2.Narrow.N36

open Phase Out

variable {w x y : Word} {u : Out}

theorem Scan.bound (p : Scan w u) : Bound w u := by
  induction p with
  | nil => exact ⟨by decide, by decide⟩
  | done | halt => trivial
  | @zero w =>
    have h := zero_check (color w)
    simp only [Bound, cost, color, if_pos]
    exact ⟨h.1, by omega⟩
  | @back w x _ ih =>
    simp only [Bound, cost, color, if_pos, if_false, show I ≠ O by decide] at ih ⊢
    obtain ⟨a, h⟩ := back_check (color w) (color x) ih.1
    exact ⟨a, by omega⟩
  | @nest w x t _ _ ih ig =>
    cases t with
    | stop => trivial
    | ret q y =>
      simp only [Bound] at ih ig
      cases q with
      | c =>
        obtain ⟨a, h⟩ := cc_check (color w) (color x) ih.1 (color y) ig.1
        simp only [tick, Bound, cost, color, if_false, show I ≠ O by decide]
        exact ⟨a, by omega⟩
      | d =>
        obtain ⟨a, h⟩ := cd_check (color w) (color x) ih.1 (color y) ig.1
        simp only [tick, Bound, P, cost, color, if_pos, if_false, show I ≠ O by decide]
        exact ⟨a, by omega⟩
      | a =>
        obtain ⟨a, h⟩ := ca_check (color w) (color x) ih.1 (color y) ig.1
        simp only [tick, Bound, P, cost, color, if_pos, if_false, show I ≠ O by decide]
        exact ⟨a, by omega⟩

theorem Scan.c_le (p : Scan w (ret c x)) : cost x ≤ cost w := by
  have a := p.bound
  simp only [Bound] at a
  have h := c_check _ _ a.1
  omega

theorem Scan.drop (p : Scan w (ret c x)) (t : Scan x (ret c y)) :
    measure (P y) < measure w := by
  have a := p.bound
  have b := t.bound
  simp only [Bound] at a b
  have h := drop_check _ _ a.1 _ b.1
  simp only [measure, cost, color, if_pos, if_false, show I ≠ O by decide]
  omega

theorem scans (w : Word) : ∃ t, Scan w t := by
  generalize he : cost w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    match w with
    | [] => exact ⟨_, .nil⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · exact ⟨_, .zero⟩
      have pos : 0 < w1 (color w) := (by decide : ∀ i, 0 < w1 i) _
      simp only [cost, if_false, show I ≠ O by decide] at he
      obtain ⟨t, h⟩ := prev (cost w) (by omega) w rfl
      cases t with
      | stop => exact ⟨_, .done h⟩
      | ret q x =>
        cases q with
        | c =>
          have a := h.c_le
          obtain ⟨_, b⟩ := prev (cost x) (by omega) x rfl
          exact ⟨_, .nest h b⟩
        | d => exact ⟨_, .back h⟩
        | a => exact ⟨_, .halt h⟩

end Decidability.M4N2.Narrow.N36
