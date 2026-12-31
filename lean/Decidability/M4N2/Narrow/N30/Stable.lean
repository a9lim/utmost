import Decidability.M4N2.Narrow.N30.Scan

/-!
# Words of unit gaps and gaps of three

Write p for 1, d for 3. On words of odd gaps the scan on `p w`
can only return with prefix `d p`. Write `K w x` when the remaining
output is x. The rule on `p p w` calls K twice. On the two-letter
alphabet p,d the first output is stable, meaning that the second
call either settles or leaves a string of 3j+1 units.
-/

namespace Decidability.M4N2.Narrow.N30

open Decidability.M4N2.GapScan

abbrev K (w x) := Run (1 :: w) (head3 x)
abbrev Dead (w) := Done (1 :: w)
abbrev triple (x : Gaps) := 1 :: 1 :: 1 :: x
abbrev middle (x : Gaps) := 1 :: head3 x
abbrev units (n) := pref n []

variable {w x y : Gaps}

theorem pos1 (x) : Pos (1 :: x) := ⟨0, _, rfl⟩
theorem pos3 (x) : Pos (3 :: x) := ⟨2, _, rfl⟩

theorem k_p : K [1] [1] := units_odd 0 G_nil G_nil (pos1 _)
theorem k_d : Dead [3] := (turn_odd 0 G_nil (pos1 _)).stop (one_done.supply 4).T.T

theorem k_pd (r : K w x) : K (1 :: 3 :: w) (head3 x) :=
  units_odd 0 (G_long 1 _) r (pos3 _)

theorem stop_pd (s : Dead w) : Dead (1 :: 3 :: w) := units_done (G_long 1 _) s

theorem k_dp (r : K w x) : K (3 :: 1 :: w) (triple x) :=
  pair_odd 0 r (pos3 _) (G_long 1 _) (pos1 _)

theorem stop_dp (s : Dead w) : Dead (3 :: 1 :: w) := pair_done 3 s

theorem k_dd (r : K (1 :: w) x) : K (3 :: 3 :: w) (head3 x) :=
  pair_odd 0 (G_long 1 _) (pos1 _) r (pos3 _)

theorem stop_dd (s : Dead (1 :: w)) : Dead (3 :: 3 :: w) :=
  (turn_odd 0 (G_long 1 _) (pos1 _)).stop (s.supply 4).T.T

theorem k_pp (r : K w x) (t : K x y) : K (1 :: 1 :: w) (middle y) :=
  units_odd 1 r t (pos3 _)

theorem stop_pp (s : Dead w) : Dead (1 :: 1 :: w) := pair_done 1 s
theorem stop_pp₂ (r : K w x) (s : Dead x) : Dead (1 :: 1 :: w) := units_done r s

theorem dead_two : Dead [1, 1] := stop_pp one_done

theorem dead_four (n) : Dead (units (n+4)) := by
  match n with
  | 0 => exact stop_pp dead_two
  | 1 => exact stop_pp₂ (k_pp k_p k_p) (stop_pd dead_two)
  | n+2 => exact stop_pp (dead_four n)

theorem dead_more (j) : Dead (units (3*j+2)) := by
  cases j with
  | zero => exact dead_two
  | succ j =>
    rw [show 3*(j+1)+2 = (3*j+1)+4 by omega]
    exact dead_four _

theorem unit_result (j) : Dead (units (3*j+1)) ∨ units (3*j+1) = [1] := by
  cases j with
  | zero => exact .inr rfl
  | succ j =>
    rw [show 3*(j+1)+1 = 3*j+4 by omega]
    exact .inl (dead_four _)

structure Stable (x : Gaps) : Prop where
  extra : Dead (1 :: x)
  next : Dead x ∨ ∃ j, K x (units (3*j+1))

theorem stable_p : Stable [1] := ⟨dead_two, .inr ⟨0, k_p⟩⟩

theorem Stable.dp (h : Stable x) : Stable (head3 x) := by
  refine ⟨stop_pd h.extra, ?_⟩
  rcases h.next with s | ⟨j, r⟩
  · exact .inl (stop_dp s)
  · right
    refine ⟨j+1, ?_⟩
    rw [show 3*(j+1)+1 = 3*j+1+3 by omega]
    exact k_dp r

theorem Stable.ppp (h : Stable x) : Stable (triple x) := by
  refine ⟨?_, .inl (stop_pp h.extra)⟩
  rcases h.next with s | ⟨j, r⟩
  · exact stop_pp (stop_pp s)
  rcases unit_result j with s | e
  · exact stop_pp (stop_pp₂ r s)
  rw [e] at r
  exact stop_pp₂ (k_pp r k_p) (stop_pd dead_two)

theorem stable_middle (j) : Stable (middle (units (3*j+1))) := by
  refine ⟨?_, .inl (stop_pd (dead_more j))⟩
  rcases unit_result j with s | e
  · exact stop_pp (stop_dp s)
  rw [e]
  exact stop_pp₂ (k_dp k_p) (dead_four 0)

end Decidability.M4N2.Narrow.N30
