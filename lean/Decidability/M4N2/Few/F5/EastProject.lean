import Decidability.M4N2.Few.F5.EastTail

/-!
# Projecting every successful right scan of #5 onto blocks
-/

namespace Decidability.M4N2.Few.F5.East

open Utmost

open Letter Exit

variable {n : Nat} {r : Word} {u t : Exit Word} {p : Letters}

theorem Scan.xxx (s : Scan (Z (Z (pack r p))) t) (ih : Bound n)
    (le : (pack r p).length + 5 ≤ n) : Lift r (X :: X :: X :: p) t := by
  obtain ⟨_, g, q⟩ := s.stride_inv
  obtain ⟨_, h, f⟩ := g.stride_inv
  have lu := h.size_eq
  have lv := g.size_eq
  simp only [Z, List.length_cons] at lv
  rcases ih h (by omega) r p rfl with a | ⟨z, a, rfl⟩
  · exact .inl (q.small ih (by omega) (f.small ih (by omega) a))
  rcases f.lift ih (by omega) with b | ⟨v, b, rfl⟩
  · exact .inl (q.small ih (by omega) b)
  rcases q.lift ih (by omega) with c | ⟨w, c, rfl⟩
  · exact .inl c
  · exact .inr ⟨_, .xxx a b c, rfl⟩

theorem Scan.xxy (s : Scan (X0 (X0 (Y0 (pack r p)))) t) (ih : Bound n)
    (le : (pack r p).length + 6 ≤ n) : Lift r (X :: X :: Y :: p) t := by
  obtain ⟨_, g, q⟩ := s.stride_inv
  obtain ⟨_, d, rfl⟩ := g.merge_inv
  obtain ⟨_, h, f⟩ := d.stride_inv
  have lu := h.size_eq
  have lv := g.size_eq
  simp only [List.length_cons] at lv
  rcases ih h (by omega) r p rfl with a | ⟨z, a, rfl⟩
  · exact .inl (q.small ih (by omega) (f.small ih (by omega) a).flip)
  rcases f.lift ih (by omega) with b | ⟨v, b, rfl⟩
  · exact .inl (q.small ih (by omega) b.flip)
  rw [← Exit.map_m] at q lv
  rcases q.lift ih (by omega) with c | ⟨w, c, rfl⟩
  · exact .inl c
  · exact .inr ⟨_, .xxy a b c, rfl⟩

theorem bound (n) : Bound n := by
  induction n with
  | zero =>
    intro w t s le
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    cases s
  | succ n ih =>
    intro w t s le r p e
    subst w
    match p with
    | [] => exact .inl (s.raw ih le)
    | Y :: _ => cases s
    | [X] => exact .inl (s.x_end ih (by simp only [pack, X0, List.length_cons] at le ⊢; omega))
    | [X, X] => exact .inl (s.xx_end ih (by simp only [pack, X0, List.length_cons] at le ⊢; omega))
    | X :: Y :: p =>
      rcases Scan.glide (r := r) p s with a | ⟨x, h, rfl⟩
      · exact .inl a
      · exact .inr ⟨_, .glide h, rfl⟩
    | X :: X :: X :: _ =>
      exact s.xxx ih (by simp only [pack, X0, List.length_cons] at le; omega)
    | X :: X :: Y :: _ =>
      exact s.xxy ih (by simp only [pack, X0, Y0, List.length_cons] at le; omega)

theorem Scan.good {w} (s : Scan w t) : Good w t := bound w.length s (Nat.le_refl _)

/-- Either B consumes some of the unparsed part, or this is exactly
a block return with the same tail. -/
theorem Scan.project {x} (s : Scan (pack r p) (b x)) :
    Small (cost r) x ∨ ∃ y, Next y p ∧ x = pack r y := by
  rcases s.good r p rfl with a | ⟨e, h, eq⟩
  · exact .inl a
  cases e with
  | a => cases eq
  | b y =>
    cases eq
    exact .inr ⟨y, h, rfl⟩

end Decidability.M4N2.Few.F5.East
