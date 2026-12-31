import Decidability.M4N2.Narrow.N23.Short
import Decidability.M4N2.Narrow.N23.Long

/-!
# Runs ending in 01 and runs at the right end of the word

The last run has no following 01. With odd length the scan falls
into the closed set. With even length the implicit blank turns the
scan in the same way as an explicit zero.
-/

namespace Decidability.M4N2.Narrow.N23

private theorem residue (k : Nat) :
    ∃ p, k = 4*p ∨ k = 4*p+1 ∨ k = 4*p+2 ∨ k = 4*p+3 := by
  refine ⟨k/4, ?_⟩
  rcases Nat.lt_or_ge (k%4) 1 with l | l
  · left; omega
  right
  rcases Nat.lt_or_ge (k%4) 2 with m | m
  · left; omega
  right
  rcases Nat.lt_or_ge (k%4) 3 with n | n
  · left; omega
  · right; omega

theorem report_token (k w) : Prior (token k w) → Report (token k w) := by
  match k with
  | 0 => exact report_zero w
  | 1 => exact report_one w
  | 2 => exact report_two w
  | 3 => exact report_three w
  | 4 => exact report_four w
  | 5 => exact report_five w
  | 6 => exact report_six w
  | 7 => exact report_seven w
  | k+8 =>
    obtain ⟨p, rfl | rfl | rfl | rfl⟩ := residue k
    · exact report8 p w
    · exact report9 p w
    · exact report10 p w
    · exact report11 p w

theorem report_last_four (p : Nat) (ih : Prior (ones (4*p+4) [])) :
    Report (ones (4*p+4) []) := by
  have r : P (ones (4*p+4) []) ⟹ C (blocks (p+1) []) := by
    rw [show 4*p+4 = 4*(p+1)+0 by omega]
    exact To.extendC (k := 0) (w := []) F_last _
  have s : wt (ones (4*p+4) []) = 3*p+3 ∧ mu (ones (4*p+4) []) = 3*p+1 := by
    simp only [wt, mu, prices_last, last_four, and_self]
  have := (bounds (blocks p [])).mu_one
  have := wt_blocks p []
  rw [wt_nil] at this
  apply ih.longC (x := blocks p []) r
  · simp
  all_goals intros; omega

theorem report_last_six (p : Nat) (ih : Prior (ones (4*p+6) [])) :
    Report (ones (4*p+6) []) := by
  have r : P (ones (4*p+6) []) ⟹ A (blocks (p+1) []) := by
    rw [show 4*p+6 = 4*(p+1)+2 by omega]
    exact To.extendA (k := 2) (w := []) ((F_pair _).trans (F_last.R.trans (R_C _))) _
  have s : wt (ones (4*p+6) []) = 3*p+4 ∧ mu (ones (4*p+6) []) = 3*p+3 := by
    simp only [wt, mu, prices_last, last_six, and_self]
  have := (bounds (blocks p [])).mu_three
  have := wt_blocks p []
  rw [wt_nil] at this
  apply ih.longA (x := blocks p []) r
  · simp
  all_goals intros; omega

theorem report_last (k) (ih : Prior (ones k [])) : Report (ones k []) := by
  obtain ⟨p, rfl | rfl | rfl | rfl⟩ := residue k
  · cases p with
    | zero => exact .stop H_nil
    | succ p =>
      rw [show 4*(p+1) = 4*p+4 by omega] at ih ⊢
      exact report_last_four p ih
  · exact .stop (Stops.extendP (k := 1) (w := []) ((F_pair []).stop F_nil.R) p).U.U.T
  · cases p with
    | zero =>
      have r : P (two []) ⟹ A [] := (F_pair _).trans (F_last.R.trans (R_C _))
      exact .ca r.H_A (.inr ⟨rfl, by decide⟩) (.stop H_nil.E_b.T.G)
    | succ p =>
      rw [show 4*(p+1)+2 = 4*p+6 by omega] at ih ⊢
      exact report_last_six p ih
  · have s : Stops (P (three [])) := (F_pair _).stop ((F_pair []).stop F_nil.R).R
    exact .stop (Stops.extendP (k := 3) (w := []) s p).U.U.T

end Decidability.M4N2.Narrow.N23
