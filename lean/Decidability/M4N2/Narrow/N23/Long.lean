import Decidability.M4N2.Narrow.N23.Induction

/-!
# Long runs

Four more ones add two applications of R. After a return to A or C
this preserves the state and prepends `t` to the payload. This accounts
for the period four in all three costs.
-/

namespace Decidability.M4N2.Narrow.N23

def blocks : Nat → Word → Word
  | 0, w => w
  | n+1, w => t (blocks n w)

@[simp] theorem zz_blocks (n w) : zz (blocks n w) = zz w := by
  induction n <;> simp_all [blocks]

theorem wt_blocks (n w) : wt (blocks n w) = 3 * n + wt w := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [blocks, wt_t, ih]; omega

theorem mu_plus (n w) : mu (I :: blocks (n+1) w) = 3 * n + wt w := by
  change mu (a (blocks n w)) = _
  rw [mu_a, wt_blocks]

theorem mu_triple (n w) : mu (three (blocks (n+1) w)) = 3 * n + wt w := by
  change mu (b (blocks n w)) = _
  rw [mu_b, wt_blocks]

variable {w x : Word} {k : Nat}

theorem four_more (k w) : P (ones (k + 4) w) ⟹ R (R (P (ones k w))) := by
  rw [ones_succ, ones_succ, ones_succ, ones_succ]
  exact (F_pair _).trans (F_pair _).R

theorem To.extendA (r : P (ones k w) ⟹ A x) (p : Nat) :
    P (ones (4*p + k) w) ⟹ A (blocks p x) := by
  induction p with
  | zero => simpa [blocks] using r
  | succ p ih =>
    rw [show 4*(p+1)+k = 4*p+k+4 by omega]
    exact (four_more _ _).trans ((ih.R.trans (R_A _)).R.trans (R_C _))

theorem To.extendC (r : P (ones k w) ⟹ C x) (p : Nat) :
    P (ones (4*p + k) w) ⟹ C (blocks p x) := by
  induction p with
  | zero => simpa [blocks] using r
  | succ p ih =>
    rw [show 4*(p+1)+k = 4*p+k+4 by omega]
    exact (four_more _ _).trans ((ih.R.trans (R_C _)).R.trans (R_A _))

theorem Stops.extendP (s : Stops (P (ones k w))) (p : Nat) :
    Stops (P (ones (4*p + k) w)) := by
  induction p with
  | zero => simpa using s
  | succ p ih =>
    rw [show 4*(p+1)+k = 4*p+k+4 by omega]
    exact (four_more _ _).stop ih.R.R

theorem Prior.longC (ih : Prior w) (r : P w ⟹ C (t x)) (z : zz x ≤ zz w)
    (lt : zz x = zz w → mu (I :: x) < mu w) (le : zz x = zz w → wt x ≤ wt w) :
    Report w := by
  have := (bounds x).budget_one
  apply Report.via (x := I :: x) ((r.E_C.trans (H_t _)).T.trans (T_C _))
  apply ih.trace
  · simpa using z
  · simpa using lt
  · rw [zz_one]; intro e; have := le e; omega

theorem reportA (r : P w ⟹ A (t x)) (l : Fits (zz w) (wt w - 4) x)
    (tr : Trace (zz w) (wt w + 1) (three x)) : Report w := by
  refine .ca r.H_A ?_ ?_
  · apply Fits.of_le <;> scan_cost
  · have := (bounds w).budget_ge
    exact tr.bt.raise (by omega)

theorem Prior.longA (ih : Prior w) (r : P w ⟹ A (t x)) (z : zz x ≤ zz w)
    (lt : zz x = zz w → mu (three x) < mu w) (le : zz x = zz w → wt x + 4 ≤ wt w) :
    Report w := by
  apply reportA r (Fits.of_le z (fun e => by have := le e; omega))
  apply ih.trace
  · simpa using z
  · simpa using lt
  · rw [zz_three]; intro e; have := le e; have := (bounds x).budget_three; omega

private theorem score8 (p : Nat) (w) :
    wt (token (4*p+8) w) = 3*p + 5 + wt w ∧ mu (token (4*p+8) w) = 3*p + 3 + wt w := by
  rw [show 4*p+8 = 4*(p+1)+4 by omega]
  simp only [wt, mu, prices_token, block_four, Price.add]
  constructor <;> omega

private theorem score9 (p : Nat) (w) :
    wt (token (4*p+9) w) = 3*p + 7 + wt w ∧ mu (token (4*p+9) w) = 3*p + 3 + wt w := by
  rw [show 4*p+9 = 4*(p+1)+5 by omega]
  simp only [wt, mu, prices_token, block_five, Price.add]
  constructor <;> omega

private theorem score10 (p : Nat) (w) :
    wt (token (4*p+10) w) = 3*p + 9 + wt w ∧ mu (token (4*p+10) w) = 3*p + 5 + wt w := by
  rw [show 4*p+10 = 4*(p+1)+6 by omega]
  simp only [wt, mu, prices_token, block_six, Price.add]
  constructor <;> omega

private theorem score11 (p : Nat) (w) :
    wt (token (4*p+11) w) = 3*p + 6 + wt w ∧ mu (token (4*p+11) w) = 3*p + 5 + wt w := by
  rw [show 4*p+11 = 4*(p+1)+7 by omega]
  simp only [wt, mu, prices_token, block_seven, Price.add]
  constructor <;> omega

macro "long_cost" : tactic => `(tactic|
  (intros
   try simp only [zz_blocks, mu_triple, mu_plus, wt_blocks] at *
   scan_cost))

theorem report8 (p : Nat) (w) (ih : Prior (token (4*p+8) w)) : Report (token (4*p+8) w) := by
  have r : P (token (4*p+8) w) ⟹ C (blocks (p+2) (I :: w)) := by
    rw [show 4*p+8 = 4*(p+2)+0 by omega]
    exact To.extendC (k := 0) (w := O :: I :: w) (F_turn _) _
  have := score8 p w
  have := (bounds w).wt_one
  apply ih.longC (x := blocks (p+1) (I :: w)) r <;> long_cost

theorem report10 (p : Nat) (w) (ih : Prior (token (4*p+10) w)) :
    Report (token (4*p+10) w) := by
  have r : P (token (4*p+10) w) ⟹ A (blocks (p+2) (I :: w)) := by
    rw [show 4*p+10 = 4*(p+2)+2 by omega]
    exact To.extendA (k := 2) (w := O :: I :: w) (P_t _) _
  have := score10 p w
  have := (bounds w).wt_one
  apply ih.longA (x := blocks (p+1) (I :: w)) r <;> long_cost

/-- The possible tie between a nine-block and a seven-block. -/
theorem report9_back (w x) (ih : Prior (token 9 w))
    (r : P (token 9 w) ⟹ A (t (d x))) (l : Fits (zz w) (wt w + 1) x) :
    Report (token 9 w) := by
  have hw : wt (token 9 w) = 7 + wt w := rfl
  have hm : mu (token 9 w) = 3 + wt w := rfl
  apply reportA r
  · apply Fits.of_le <;> scan_cost
  · change Trace _ _ (two (b x))
    rcases l with lt | ⟨e, le⟩
    · apply ih.trace <;> scan_cost
    · have h := ih.tied (two (b x)) (by simp [e]) (by scan_cost)
        (by rw [tie_seven]; change 0 < (token 9 w).length + 1; omega)
      have t := h.trace
      rw [zz_two, zz_b, e, ← zz_token 9 w] at t
      exact t.raise (by scan_cost)

theorem report9 (p : Nat) (w) (ih : Prior (token (4*p+9) w)) : Report (token (4*p+9) w) := by
  have := score9 p w
  have := (bounds w).mu_le
  cases ih.use w (by simp) (by scan_cost) with
  | stop s =>
    have u := Stops.extendP (k := 1) (w := O :: I :: w) ((F_t _).stop s) (p+2)
    rw [show 4*(p+2)+1 = 4*p+9 by omega] at u
    exact .stop u.U.U.T
  | @c x f _ l _ =>
    have r : P (token (4*p+9) w) ⟹ C (blocks (p+2) x) := by
      rw [show 4*p+9 = 4*(p+2)+1 by omega]
      exact To.extendC (k := 1) (w := O :: I :: w) ((F_t _).trans f) _
    apply ih.longC (x := blocks (p+1) x) r <;> long_cost
  | @back x f l _ =>
    have r : P (token (4*p+9) w) ⟹ A (blocks (p+1) (d x)) := by
      rw [show 4*p+9 = 4*(p+1)+5 by omega]
      exact To.extendA (k := 5) (w := O :: I :: w)
        ((P_b _).trans ((f.R.trans (R_B _)).R.trans (R_C _))) _
    cases p with
    | zero => exact report9_back w x ih r l
    | succ p => apply ih.longA (x := blocks (p+1) (d x)) r <;> long_cost

theorem report11 (p : Nat) (w) (ih : Prior (token (4*p+11) w)) :
    Report (token (4*p+11) w) := by
  have := score11 p w
  have := (bounds w).mu_le
  cases ih.use w (by simp) (by scan_cost) with
  | stop s =>
    have u := Stops.extendP (k := 3) (w := O :: I :: w) ((P_a _).stop s.R) (p+2)
    rw [show 4*(p+2)+3 = 4*p+11 by omega] at u
    exact .stop u.U.U.T
  | @c x f _ l _ =>
    have r : P (token (4*p+11) w) ⟹ A (blocks (p+2) x) := by
      rw [show 4*p+11 = 4*(p+2)+3 by omega]
      exact To.extendA (k := 3) (w := O :: I :: w) ((P_a _).trans (f.R.trans (R_C _))) _
    apply ih.longA (x := blocks (p+1) x) r <;> long_cost
  | @back x f l _ =>
    have r : P (token (4*p+11) w) ⟹ C (blocks (p+2) (d x)) := by
      rw [show 4*p+11 = 4*(p+2)+3 by omega]
      exact To.extendC (k := 3) (w := O :: I :: w) ((P_a _).trans (f.R.trans (R_B _))) _
    apply ih.longC (x := blocks (p+1) (d x)) r <;> long_cost

end Decidability.M4N2.Narrow.N23
