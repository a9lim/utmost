import Decidability.M4N2.Narrow.N30.Stable

/-!
# Scanning words with no even gap

First count all the zeros in excess of three per gap, then the
number of gaps. A live K scan consumes some excess whenever there
is any. At zero excess use the stability property of the output.
-/

namespace Decidability.M4N2.Narrow.N30

open Decidability.M4N2.GapScan

def excess : Gaps → Nat
  | [] => 0
  | k :: w => k - 3 + excess w

@[simp] theorem excess_p (w) : excess (1 :: w) = excess w := by simp [excess]
@[simp] theorem excess_d (w) : excess (3 :: w) = excess w := by simp [excess]
@[simp] theorem excess_pref (j w) : excess (pref j w) = excess w := by
  induction j <;> simp_all [pref]

structure Keeps (w x : Gaps) : Prop where
  odd : count x = 0
  size : excess x < excess w ∨ excess w = 0 ∧ excess x = 0 ∧ Stable x

inductive Answer (w : Gaps) : Prop where
  | stop : Dead w → Answer w
  | back {x} : K w x → Keeps w x → Answer w

variable {w x y : Gaps}

theorem Keeps.le (h : Keeps w x) : excess x ≤ excess w := by
  rcases h.size with l | ⟨e, f, _⟩ <;> omega

theorem Keeps.dp (h : Keeps w x) {u} (e : excess u = excess w) : Keeps u (head3 x) := by
  refine ⟨by simp [head3, h.odd], ?_⟩
  simp only [e, head3, excess_d, excess_p]
  exact h.size.imp_right fun ⟨a, b, s⟩ => ⟨a, b, s.dp⟩

theorem Keeps.ppp (h : Keeps w x) : Keeps (3 :: 1 :: w) (triple x) := by
  refine ⟨by simp [triple, h.odd], ?_⟩
  simp only [triple, excess_p, excess_d]
  exact h.size.imp_right fun ⟨a, b, s⟩ => ⟨a, b, s.ppp⟩

theorem Keeps.middle (_h : Keeps w x) (t : Keeps x y) (l : excess x < excess w) :
    Keeps (1 :: 1 :: w) (N30.middle y) := by
  have := t.le
  exact ⟨by simp [N30.middle, head3, t.odd], .inl (by simp [N30.middle, head3]; omega)⟩

def Prior (w : Gaps) : Prop :=
  ∀ x : Gaps, count x = 0 →
    excess x < excess w ∨ excess x = excess w ∧ x.length < w.length → Answer x

theorem Prior.call (ih : Prior w) (x) (z : count x = 0) (e : excess x ≤ excess w)
    (l : x.length < w.length) : Answer x :=
  ih x z ((Nat.lt_or_eq_of_le e).imp_right fun a => ⟨a, l⟩)

/-- An ordinary G scan at strictly smaller excess. -/
theorem Prior.run (ih : Prior w) (x) (z : count x = 0) (l : excess x < excess w) :
    Done x ∨ ∃ y, Run x y ∧ Pos y ∧ count y = 0 ∧ excess y ≤ excess x := by
  match x with
  | [] => exact .inr ⟨_, G_nil, pos1 _, rfl, by decide⟩
  | 0 :: _ => exact .inl (G_zero _)
  | 1 :: x =>
    simp at z l
    cases ih x z (.inl l) with
    | stop s => exact .inl s
    | back r h => exact .inr ⟨_, r, pos3 _, by simp [head3, h.odd], by simpa [head3] using h.le⟩
  | (k+2) :: x =>
    exact .inr ⟨_, G_long _ _, pos1 _, by simpa using z, by simp [excess]; omega⟩

theorem answer_pp (ih : Prior (1 :: 1 :: w)) (h : Answer w) : Answer (1 :: 1 :: w) := by
  cases h with
  | stop s => exact .stop (stop_pp s)
  | @back x r b =>
    rcases b.size with l | ⟨e, _, s⟩
    · cases ih x b.odd (.inl (by simpa using l)) with
      | stop s => exact .stop (stop_pp₂ r s)
      | back t c => exact .back (k_pp r t) (b.middle c l)
    · rcases s.next with u | ⟨j, t⟩
      · exact .stop (stop_pp₂ r u)
      refine .back (k_pp r t) ⟨?_, .inr ⟨by simpa using e, ?_, stable_middle j⟩⟩
      · simp [middle, head3, units]
      · simp [units, excess]

theorem answer_big (j : Nat) (ih : Prior ((2*j+5) :: w)) (z : count w = 0) :
    Answer ((2*j+5) :: w) := by
  rcases ih.run w z (by rw [excess]; omega) with s | ⟨x, r, p, a, l⟩
  · exact .stop (pair_done _ s)
  rcases ih.run (pref (j+1) x) (by simp [a]) (by rw [excess_pref, excess]; omega) with
    s | ⟨y, t, q, b, m⟩
  · rw [show 2*j+5 = 2*(j+1)+3 by omega]
    exact .stop ((turn_odd (j+1) r p).stop (s.supply 4).T.T)
  · refine .back (x := y) ?_ ⟨b, .inl ?_⟩
    · rw [show 2*j+5 = 2*(j+1)+3 by omega]
      exact pair_odd (j+1) r p t q
    · rw [excess_pref] at m; rw [excess]; omega

theorem answer_pd_big (k : Nat) (z : count ((k+5) :: w) = 0) :
    Answer (1 :: (k+5) :: w) := by
  have r : K (1 :: (k+5) :: w) (1 :: (k+1) :: w) :=
    units_odd 0 (G_long (k+3) w) (G_long (k+1) w) (pos1 _)
  refine .back r ⟨?_, .inl ?_⟩
  · simpa only [count_one, show k+5 = k+1+2+2 by omega, count_add] using z
  · simp only [excess]; omega

theorem answer_dd_big (k : Nat) (z : count ((k+5) :: w) = 0)
    (ih : Prior (3 :: (k+5) :: w)) : Answer (3 :: (k+5) :: w) := by
  have h : count (1 :: (k+3) :: w) = 0 := by
    simpa only [count_one, show k+5 = k+3+2 by omega, count_add] using z
  have l : excess (1 :: (k+3) :: w) < excess (3 :: (k+5) :: w) := by
    simp only [excess]; omega
  rcases ih.run _ h l with s | ⟨x, r, p, a, m⟩
  · exact .stop ((turn_odd 0 (G_long (k+3) w) (pos1 _)).stop (s.supply 4).T.T)
  · exact .back (pair_odd 0 (G_long (k+3) w) (pos1 _) r p) ⟨a, .inl (by omega)⟩

private theorem split_gap {k w} (z : count (k :: w) = 0) :
    count w = 0 ∧ (k = 1 ∨ k = 3 ∨ ∃ j, k = 2*j+5) := by
  rw [count] at z
  have h : k%2 ≠ 0 := by intro e; rw [if_pos e] at z; omega
  refine ⟨by omega, ?_⟩
  rcases Nat.lt_or_ge k 3 with l | l
  · left; omega
  right
  rcases Nat.lt_or_ge k 5 with m | m
  · left; omega
  · exact .inr ⟨k/2-2, by omega⟩

theorem answer_step (w : Gaps) (z : count w = 0) (ih : Prior w) : Answer w := by
  cases w with
  | nil => exact .stop one_done
  | cons k w =>
    obtain ⟨zw, rfl | rfl | ⟨j, rfl⟩⟩ := split_gap z
    · cases w with
      | nil => exact .back k_p ⟨rfl, .inr ⟨rfl, rfl, stable_p⟩⟩
      | cons k w =>
        obtain ⟨a, rfl | rfl | ⟨j, rfl⟩⟩ := split_gap zw
        · exact answer_pp ih (ih.call _ a (by simp) (by simp; omega))
        · cases ih.call _ a (by simp) (by simp; omega) with
          | stop s => exact .stop (stop_pd s)
          | back r h => exact .back (k_pd r) (h.dp (by simp))
        · exact answer_pd_big (2*j) zw
    · cases w with
      | nil => exact .stop k_d
      | cons k w =>
        obtain ⟨a, rfl | rfl | ⟨j, rfl⟩⟩ := split_gap zw
        · cases ih.call _ a (by simp) (by simp; omega) with
          | stop s => exact .stop (stop_dp s)
          | back r h => exact .back (k_dp r) h.ppp
        · cases ih.call (1 :: w) (by simp [a]) (by simp) (by simp) with
          | stop s => exact .stop (stop_dd s)
          | back r h => exact .back (k_dd r) (h.dp (by simp))
        · exact answer_dd_big (2*j) zw ih
    · exact answer_big j ih zw

theorem pure_scan (w) (z : count w = 0) : Answer w := by
  suffices ∀ n k, ∀ w : Gaps, count w = 0 → excess w = n → w.length = k → Answer w from
    this _ _ w z rfl rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n outer =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k inner =>
      intro w zw hn hk
      apply answer_step w zw
      rintro x zx (lt | ⟨e, lt⟩)
      · exact outer _ (hn ▸ lt) _ x zx rfl rfl
      · exact inner _ (hk ▸ lt) x zx (e.trans hn) rfl

end Decidability.M4N2.Narrow.N30
