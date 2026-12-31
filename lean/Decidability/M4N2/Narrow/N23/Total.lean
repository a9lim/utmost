import Decidability.M4N2.Narrow.N23.Runs
import Decidability.M4N2.Narrow.N23.Returns

/-!
# Totality of the nested scans

At a blank pair, the first zero can be removed before the rest of
the scan. All the remaining calls have fewer blank pairs than the
initial word. This completes the induction.
-/

namespace Decidability.M4N2.Narrow.N23

theorem Ready.gap {n : Nat} (h : Ready n) {w} (l : zz w ≤ n) (k) :
    Pair n (P (ones k (O :: w))) := by
  match k with
  | 0 => exact .retC (F_turn _) l
  | 1 => exact ((h.scan _ l).one h (F_zero _)).pair h (F_pair _)
  | k+2 =>
    rw [ones_succ, ones_succ]
    exact (h.gap l k).returns.pair h (F_pair _)

theorem Ready.recover {n : Nat} (h : Ready n) {w} (l : n < zz w) (u : Exit n false (H w)) :
    Report w := by
  cases u with
  | stop s => exact .stop s
  | @back x r k =>
    exact .back r (.inl (Nat.lt_of_le_of_lt k l))
      ((h (two x) (by simpa using k)).trace.lift (by simp; omega) _)
  | long e => cases e
  | @turn x r sh k =>
    exact .c r sh (.inl (Nat.lt_of_le_of_lt k l))
      ((h (two x) (by simpa using k)).trace.lift (by simp; omega) _)

theorem report_gap (k w) (e : w.headD O = O) (ih : Prior (ones k (O :: w))) :
    Report (ones k (O :: w)) := by
  have l : zz w < zz (ones k (O :: w)) := by rw [zz_ones, zz, e]; simp
  have h : Ready (zz w) := fun x hx => ih x (.inl (Nat.lt_of_le_of_lt hx l))
  exact h.recover l (((h.gap (Nat.le_refl _) k).exit h).cross h (.refl _))

theorem report_step (w : Word) : Prior w → Report w := by
  suffices ∀ k, Prior (ones k w) → Report (ones k w) from this 0
  induction w with
  | nil => exact report_last
  | cons i w ih =>
    intro k
    rcases bit i with rfl | rfl
    · cases w with
      | nil => exact report_gap k [] rfl
      | cons j w =>
        rcases bit j with rfl | rfl
        · exact report_gap k (O :: w) rfl
        · exact report_token k w
    · have e : ones k (I :: w) = ones (k+1) w := by
        simp [ones, List.replicate_succ']
      rw [e]
      exact ih _

theorem report (w : Word) : Report w := report_induction report_step w

theorem ready (n : Nat) : Ready n := fun w _ => report w

end Decidability.M4N2.Narrow.N23
