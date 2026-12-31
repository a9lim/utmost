import Decidability.M4N2.Narrow.N23.Induction

/-!
# Runs of fewer than eight ones

Use the report on the suffix, or a trace on a smaller word. The
five-block needs the map on traces. The six- and seven-blocks can
discard two entries from a trace.
-/

namespace Decidability.M4N2.Narrow.N23

theorem report_zero (w) (ih : Prior (O :: I :: w)) : Report (O :: I :: w) := by
  have hw : wt (O :: I :: w) = 4 + wt w := rfl
  have hm : mu (O :: I :: w) = 4 + wt w := rfl
  have hb : budget (O :: I :: w) = 8 + wt w := rfl
  have := (bounds w).wt_one
  have := (bounds w).mu_one
  apply ih.cross (H_zero _) (ih.use (I :: w) (by scan_cost) (by scan_cost)) (by scan_cost)
  intro
  constructor
  · omega
  · constructor <;> omega

theorem report_one (w) (ih : Prior (I :: O :: I :: w)) : Report (I :: O :: I :: w) := by
  have hw : wt (I :: O :: I :: w) = 6 + wt w := rfl
  have hm : mu (I :: O :: I :: w) = 4 + wt w := rfl
  have hb : budget (I :: O :: I :: w) = 5 + wt w := rfl
  have := (bounds w).mu_le
  cases ih.use w (by scan_cost) (by scan_cost) with
  | stop s => exact .stop ((F_t _).stop s).U.U.T
  | @back x f l _ =>
    have r := ((((F_t _).trans f).U.trans (U_B _)).U.trans (U_B _)).T.trans (T_B _)
    refine .c r (.b x) ?_ ?_
    · apply Fits.of_le <;> scan_cost
    · apply ih.trace <;> scan_cost
  | @c x f _ l _ =>
    have := (bounds x).mu_le
    have r : P (I :: O :: I :: w) ⟹ C x := (F_t _).trans f
    apply ih.cross r.E_C.T (ih.use x (by scan_cost) (by scan_cost)) (by scan_cost)
    intro
    constructor
    · scan_cost
    · constructor <;> scan_cost

theorem report_two (w) (ih : Prior (t w)) : Report (t w) := by
  have := (bounds w).wt_one
  refine .ca (H_t _) ?_ ?_
  · apply Fits.of_le <;> scan_cost
  · apply ih.trace <;> scan_cost

theorem report_three (w) (ih : Prior (a w)) : Report (a w) := by
  have h := ih.short w (zz_a _).symm (by rw [mu_a]; exact (bounds w).mu_le) rfl
    (by simp [a, t, two]; omega)
  rcases h.first with s | ⟨x, r, l, _⟩
  · exact .stop s.T
  · refine .ca (r.T.trans (T_B _)) ?_ ?_
    · apply Fits.of_le <;> scan_cost
    · apply ih.trace <;> scan_cost

theorem report_four (w) (ih : Prior (d w)) : Report (d w) := by
  have := (bounds w).mu_two
  have := (bounds w).budget_two
  apply Report.via (H_d _)
  apply ih.shortTrace (by simp) (by scan_cost) rfl (by simp [d, a, t, two])
  scan_cost

theorem report_five (w) (ih : Prior (b w)) : Report (b w) := by
  have h := ih.short w (zz_b _).symm (by rw [mu_b]; exact (bounds w).mu_le) rfl
    (by simp [b, d, a, t, two]; omega)
  cases h with
  | stop s => exact .stop s.E_b.T
  | @c x f _ l _ =>
    have := (bounds x).mu_one
    have := (bounds x).budget_one
    apply Report.via f.H_b_C
    apply ih.trace <;> scan_cost
  | @back x f l tr =>
    refine .ca f.H_b_B ?_ ?_
    · apply Fits.of_le <;> scan_cost
    · rw [zz_b]
      exact tr.map.raise (by scan_cost)

theorem report_six (w) (ih : Prior (I :: b w)) : Report (I :: b w) := by
  have r : P (I :: b w) ⟹ A (t (I :: w)) :=
    (F_pair _).trans ((P_d _).R.trans (R_C _))
  have := (bounds w).wt_one
  have := (bounds w).mu_four
  have := (bounds w).budget_four
  refine .ca r.H_A ?_ ?_
  · apply Fits.of_le <;> scan_cost
  · have tr : Trace (zz (I :: b w)) (wt w + 7) (two (two w)) :=
      ih.shortTrace (by simp) (by scan_cost) rfl (by simp [b, d, a, t, two]) (by scan_cost)
    exact (Trace.bt (x := I :: w) tr).raise (by scan_cost)

theorem report_seven (w) (ih : Prior (two (b w))) : Report (two (b w)) := by
  have := (bounds w).mu_le
  have p : P (two (b w)) ⟹ R (R (R (H w))) := (F_pair _).trans (P_b _).R
  cases ih.use w (by scan_cost) (by scan_cost) with
  | stop s => exact .stop (p.stop s.R.R.R).U.U.T
  | @back x f l _ =>
    have r := p.trans (((f.R.trans (R_B _)).R.trans (R_C _)).R.trans (R_A _))
    apply Report.via (x := b x) ((r.E_C.trans (H_t _)).T.trans (T_C _))
    apply ih.trace <;> scan_cost
  | @c x f _ l _ =>
    have r := p.trans (((f.R.trans (R_C _)).R.trans (R_A _)).R.trans (R_C _))
    have := (bounds x).mu_three
    have := (bounds x).budget_three
    refine .ca r.H_A ?_ ?_
    · apply Fits.of_le <;> scan_cost
    · have tr : Trace (zz (two (b w))) (wt w + 4) (three x) := by
        apply ih.trace <;> scan_cost
      exact tr.bt.raise (by scan_cost)

end Decidability.M4N2.Narrow.N23
