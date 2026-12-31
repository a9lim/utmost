import Decidability.M4N2.Narrow.N23.Trace

/-!
# Induction on words

Order words first by pairs of zeros, then by the cost called `mu`.
Usually a tie is broken by length. A call from nine ones to seven
can tie even on an output that has grown, so put the seven-block
first in each group of equal cost.
-/

namespace Decidability.M4N2.Narrow.N23

def tie (w : Word) : Nat := if w.take 9 = two (b []) then 0 else w.length + 1

def Smaller (x w : Word) : Prop :=
  zz x < zz w ∨ zz x = zz w ∧ (mu x < mu w ∨ mu x = mu w ∧ tie x < tie w)

def Prior (w : Word) : Prop := ∀ x, Smaller x w → Report x

theorem report_induction (step : ∀ w, Prior w → Report w) (w : Word) : Report w := by
  suffices ∀ z m k, ∀ w, zz w = z → (mu w).toNat = m → tie w = k → Report w from
    this _ _ _ w rfl rfl rfl
  intro z
  induction z using Nat.strongRecOn with
  | _ z outer =>
    intro m
    induction m using Nat.strongRecOn with
    | _ m middle =>
      intro k
      induction k using Nat.strongRecOn with
      | _ k inner =>
        intro w hz hm hk
        apply step
        rintro x (lt | ⟨e, lt | ⟨e', lt⟩⟩)
        · exact outer _ (hz ▸ lt) _ _ x rfl rfl rfl
        · have := (bounds x).mu_nonneg
          exact middle (mu x).toNat (by omega) _ x (e.trans hz) rfl rfl
        · exact inner _ (hk ▸ lt) x (e.trans hz) (e' ▸ hm) rfl

variable {w x : Word} {m : Int}

theorem tie_le (w) : tie w ≤ w.length + 1 := by unfold tie; split <;> omega
theorem tie_seven (w) : tie (two (b w)) = 0 := by
  simp [tie, b, d, a, t, two, List.take]

theorem Prior.use (ih : Prior w) (x : Word)
    (hz : zz x ≤ zz w) (lt : zz x = zz w → mu x < mu w) : Report x := by
  apply ih
  rcases Nat.lt_or_eq_of_le hz with l | e
  · exact .inl l
  · exact .inr ⟨e, .inl (lt e)⟩

theorem Prior.tied (ih : Prior w) (x : Word) (hz : zz x = zz w) (le : mu x ≤ mu w)
    (lt : tie x < tie w) : Report x := by
  apply ih
  refine .inr ⟨hz, ?_⟩
  exact (Int.lt_or_eq_of_le le).imp_right fun e => ⟨e, lt⟩

theorem Prior.short (ih : Prior w) (x : Word) (hz : zz x = zz w) (le : mu x ≤ mu w)
    (ordinary : tie w = w.length + 1) (len : x.length < w.length) : Report x :=
  ih.tied x hz le (by have := tie_le x; omega)

theorem Prior.trace (ih : Prior w) (hz : zz x ≤ zz w)
    (lt : zz x = zz w → mu x < mu w) (cost : zz x = zz w → budget x ≤ m) :
    Trace (zz w) m x := by
  have t := (ih.use x hz lt).trace
  rcases Nat.lt_or_eq_of_le hz with l | e
  · exact t.lift l _
  · rw [e] at t
    exact t.raise (cost e)

theorem Prior.shortTrace (ih : Prior w) (hz : zz x = zz w) (le : mu x ≤ mu w)
    (ordinary : tie w = w.length + 1) (len : x.length < w.length) (cost : budget x ≤ m) :
    Trace (zz w) m x := by
  have t := (ih.short x hz le ordinary len).trace.raise cost
  rwa [hz] at t

theorem Fits.of_le {z} (hz : zz x ≤ z) (le : zz x = z → wt x ≤ m) : Fits z m x :=
  (Nat.lt_or_eq_of_le hz).imp_right fun e => ⟨e, le e⟩

theorem Fits.bound {z} (h : Fits z m x) (e : zz x = z) : wt x ≤ m := by
  rcases h with l | ⟨_, a⟩ <;> omega

/-- Arithmetic on the short blocks. -/
macro "scan_cost" : tactic => `(tactic|
  (intros
   try simp only [Fits, zz_one, zz_turn, zz_t, zz_a, zz_d, zz_b, zz_two, zz_three, zz_token,
     wt_t, wt_a, wt_d, wt_b, wt_six, wt_seven, mu_t, mu_a, mu_d, mu_b, mu_six, mu_seven,
     budget_t, budget_a, budget_d, budget_b, budget_six, budget_seven] at *
   omega))

/-- After crossing a blank, two units of slack in weight and measure
    and six in the trace budget suffice for another return. -/
theorem Prior.cross (ih : Prior w) {u : Word} (r : H w ⟹ T (H u)) (hu : Report u)
    (z : zz u ≤ zz w) (cost : zz u = zz w →
      wt u + 2 ≤ mu w ∧ wt u + 2 ≤ wt w ∧ wt u + 6 ≤ budget w) : Report w := by
  have h : zz u < zz w ∨ wt u + 2 ≤ mu w ∧ wt u + 2 ≤ wt w ∧ wt u + 6 ≤ budget w :=
    (Nat.lt_or_eq_of_le z).imp_right cost
  clear cost
  cases hu with
  | stop s => exact .stop (r.stop s.T)
  | @back x f l _ =>
    refine .ca (r.trans (f.T.trans (T_B _))) ?_ ?_
    · apply Fits.of_le <;> scan_cost
    · apply ih.trace <;> scan_cost
  | @c x f sh l _ =>
    have u' := r.trans (f.T.trans (T_C _))
    cases sh with
    | a y =>
      have := (bounds y).mu_le
      have := (bounds y).budget_le
      apply Report.via (x := y) u'
      apply ih.trace <;> scan_cost
    | b y =>
      have := (bounds y).mu_le
      have hy := ih.use y (by scan_cost) (by scan_cost)
      cases hy with
      | stop s => exact .stop (u'.stop s.E_b)
      | @c v g _ k _ =>
        have := (bounds v).wt_one
        refine .ca (u'.trans g.E_b_C) ?_ ?_
        · apply Fits.of_le <;> scan_cost
        · apply ih.trace <;> scan_cost
      | @back v g k _ =>
        refine .back (u'.trans g.E_b_B) ?_ ?_
        · apply Fits.of_le <;> scan_cost
        · change Trace _ _ (I :: b v)
          apply ih.trace <;> scan_cost

end Decidability.M4N2.Narrow.N23
