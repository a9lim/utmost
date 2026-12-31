import Decidability.M4N2.Few2.F15.Trace

/-!
# Scans on words without 00 or 010, ending at the last one

The counter is at most one. For a count of one the payload begins
with a, and the remaining word is ready. This is precisely where
ab makes a nested call. Two copies of a before a ready word can be
handled from its trace, regardless of length.
-/

namespace Decidability.M4N2.Few2.F15

inductive Strong (w : Word) : Prop where
  | stop : End w → Strong w
  | zero {x} : Turn w 0 x → Trace x → Trace (a x) → Ready (one x) → Strong w
  | unit {y} : Turn w 1 (a y) → Ready y → Strong w

variable {w x y : Word}

theorem Strong.preB (h : Strong w) : Strong (b w) := by
  cases h with
  | stop s => exact .stop s.preB
  | zero t u v p => exact .zero t.preB v u.aa (ready_b (turn_zero _) p.more)
  | unit t p =>
    exact .zero t.preB (.stop (end_ten _).preB) (.stop (end_ten _).preAB)
      (ready_baa p)

theorem Strong.preAA (h : Strong w) : Strong (a (a w)) := by
  cases h with
  | stop s => exact .stop s.preAA
  | zero t u _ p => exact .zero t.aa_zero u.bb u.bb_ready.more p.first.trace.bb_ready
  | unit t p => exact .unit t.aa_next p.aa

theorem Strong.preAB (h : Strong w) : Strong (a (b w)) := by
  cases h with
  | stop s => exact .stop s.preAB
  | zero t _ _ p => exact .unit t.ab_zero p
  | unit t p =>
    cases p.first with
    | stop s => exact .stop (t.ab_stop s.preAA)
    | step u r => exact .unit (t.ab_next u.aa_zero) r.bb_ready

theorem Strong.trace (h : Strong w) : Trace w := by
  cases h with
  | stop s => exact .stop s
  | zero t u _ _ => exact .step t u
  | unit t _ => exact .last t

theorem Strong.readyB (h : Strong w) : Ready (b w) := by
  refine ⟨?_, h.preAB.trace⟩
  cases h with
  | stop s => exact .stop s.preB
  | zero t _ v _ => exact .step t.preB v
  | unit t _ => exact .step t.preB (.stop (end_ten _).preB)

theorem strong_nil : Strong [] := .zero turn_nil trace_one trace_a_one ready_two

theorem strong_last : Strong [O,I] :=
  .zero (turn_zero _) (.stop end_two) trace_a_two strong_nil.readyB

theorem strong_gap (h : Strong w) (g : Strong (one w)) : Strong (O :: two w) :=
  .zero (turn_zero _) h.preB.trace h.preAB.trace g.readyB

theorem strong_step (w : Word) (c : Clean w)
    (ih : ∀ u : Word, u.length < w.length → Clean u → Strong u) : Strong w := by
  match w with
  | [] => exact strong_nil
  | i :: w =>
    rcases sym_cases i with rfl | rfl
    · cases c with
      | last => exact strong_last
      | gap h =>
        exact strong_gap (ih _ (by simp only [List.length_cons]; omega) h)
          (ih _ (by simp only [one, List.length_cons]; omega) h.one)
    · match w with
      | [] => exact .stop end_one
      | j :: w =>
        rcases sym_cases j with rfl | rfl
        · exact .stop (end_ten _)
        match w with
        | [] => exact .stop end_two
        | l :: w =>
          rcases sym_cases l with rfl | rfl
          · cases c.tail.tail with
            | last => exact .stop (.stop (End.a_stop g_one))
            | gap h =>
              rename_i u
              match u with
              | [] =>
                exact .zero turn_a_two trace_one.bb trace_one.bb_ready.more
                  (Trace.bb_ready (.stop end_two))
              | z :: u =>
                rcases sym_cases z with rfl | rfl
                · exact (ih _ (by simp only [List.length_cons]; omega) h.tail).preAA
                · exact (ih _ (by simp only [List.length_cons]; omega) h.tail).preAB
          · exact (ih _ (by simp only [List.length_cons]; omega) c.drop3).preB

theorem strong (w : Word) (c : Clean w) : Strong w := by
  generalize e : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n ih => exact strong_step w c fun u l h => ih _ (e ▸ l) u h rfl

end Decidability.M4N2.Few2.F15
