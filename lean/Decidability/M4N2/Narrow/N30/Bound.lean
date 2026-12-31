import Decidability.M4N2.Narrow.N30.Pure
import Decidability.M4N2.Narrow.N30.Weight

/-! # Returns that preserve the even-gap count in #30 -/

namespace Decidability.M4N2.Narrow.N30

open Decidability.M4N2.GapScan

inductive Form : Gaps → Gaps → Prop where
  | nil : Form [] [1]
  | long (k w) : Form ((k+2) :: w) (1 :: k :: w)
  | even (j w x) : Form (1 :: w) ((2*j+2) :: x)
  | deep (k w x) : Form (1 :: (k+1) :: w) (head3 x)

structure Bound (w x : Gaps) : Prop where
  le : count x ≤ count w
  form : count x = count w → Form w x
  size : 0 < count w → count x = count w → cost x ≤ cost w

inductive Scan (w : Gaps) : Prop where
  | stop : Done w → Scan w
  | back {x} : Run w x → Pos x → Bound w x → Scan w

variable {w x : Gaps}

theorem Scan.drop (r : Run w x) (p : Pos x) (l : count x < count w) : Scan w :=
  .back r p ⟨Nat.le_of_lt l, fun e => (Nat.ne_of_lt l e).elim,
    fun _ e => (Nat.ne_of_lt l e).elim⟩

theorem scan_pure (w) (h : count w = 0) : Scan w := by
  match w with
  | [] => exact .back G_nil (pos1 _) ⟨by decide, fun _ => .nil, by simp⟩
  | 0 :: _ => exact .stop (G_zero _)
  | (k+2) :: w =>
    exact .back (G_long _ _) (pos1 _) ⟨by simp, fun _ => .long _ _, fun _ _ => cost_shift _ _⟩
  | 1 :: w =>
    rw [count_one] at h
    cases w with
    | nil => exact .stop one_done
    | cons k w =>
      cases k with
      | zero => simp at h
      | succ k =>
        cases pure_scan _ h with
        | stop s => exact .stop s
        | back r b =>
          refine .back r (pos3 _) ⟨by simp [head3, b.odd, h], fun _ => .deep _ _ _, ?_⟩
          simp [h]

def Earlier (w : Gaps) : Prop :=
  ∀ x : Gaps, count x < count w ∨ count x = count w ∧
    (cost x < cost w ∨ cost x = cost w ∧ x.length < w.length) → Scan x

theorem Earlier.use (ih : Earlier w) (x) (l : count x ≤ count w)
    (lt : count x = count w → cost x < cost w) : Scan x := by
  apply ih
  exact (Nat.lt_or_eq_of_le l).imp_right fun e => ⟨e, .inl (lt e)⟩

theorem Earlier.before_units (ih : Earlier (1 :: 1 :: w)) : Scan w := by
  have t : ∀ a : Tag, a.credit ≤ 2 := by intro a; cases a <;> decide
  have l : cost w ≤ cost (1 :: 1 :: w) := by
    have := t (tag w)
    simp only [cost, width_p]; omega
  apply ih
  exact .inr ⟨by simp, (Nat.lt_or_eq_of_le l).imp_right fun e => ⟨e, by simp; omega⟩⟩

theorem scan_zero (s : Scan w) : Scan (1 :: 0 :: w) := by
  cases s with
  | stop h => exact .stop (pair_done _ h)
  | @back x r p b =>
    rcases Nat.lt_or_eq_of_le b.le with l | e
    · obtain ⟨k, y, rfl⟩ := p
      refine .drop (pair_zero r) ⟨_, _, rfl⟩ ?_
      rw [count] at l
      rw [count, count_one, count_zero]
      split <;> omega
    · cases b.form e with
      | nil | long =>
        exact .back (pair_zero r) ⟨3, _, rfl⟩
          ⟨by simp, fun _ => .even 1 _ _, by simp⟩
      | deep =>
        exact .back (pair_zero r) ⟨5, _, rfl⟩
          ⟨by simp [head3] at e ⊢; omega, fun _ => .even 2 _ _, by simp⟩
      | even j w x =>
        refine .drop (pair_zero r) ⟨_, _, rfl⟩ ?_
        simp [count, Nat.add_mod] at e ⊢
        omega

theorem scan_even (j : Nat) (s : Scan w) : Scan (1 :: (2*j+2) :: w) := by
  cases s with
  | stop h => exact .stop (pair_done _ h)
  | back r p b =>
    have := b.le
    exact .back (pair_even j r p) ⟨3, _, rfl⟩
      ⟨by simp; omega, fun _ => .even 1 _ _, fun _ _ => cost_even _ _⟩

theorem scan_odd (j : Nat) (z : 0 < count w) (ih : Earlier (1 :: (2*j+3) :: w)) :
    Scan (1 :: (2*j+3) :: w) := by
  have a := cost_odd j w
  cases ih.use w (by simp) (by intro; omega) with
  | stop s => exact .stop (pair_done _ s)
  | @back x r p b =>
    have c := cost_pref j x
    have := b.le
    cases ih.use (pref j x) (by simp; omega) (by
        intro e; simp at e; have := b.size z e; omega) with
    | stop s => exact .stop ((turn_odd j r p).stop (s.supply 4).T.T)
    | @back y t q d =>
      have l := d.le
      rw [count_pref] at l
      refine .back (pair_odd j r p t q) (pos3 _) ⟨by simp [head3]; omega, fun _ => .deep _ _ _, ?_⟩
      intro _ e
      simp [head3] at e
      have := b.size z (by omega)
      have := d.size (by rw [count_pref]; omega) (by rw [count_pref]; omega)
      have := cost_head y
      omega

theorem units_lost (ih : Earlier (1 :: 1 :: w)) {k} (r : Run w (k :: x))
    (l : count (k :: x) < count w) : Scan (1 :: 1 :: w) := by
  rw [count] at l
  cases ih x (.inl (by simp; omega)) with
  | stop s => exact .stop (units_done r s)
  | @back y t q d =>
    have := d.le
    rcases Nat.lt_or_ge (k%2) 1 with a | a
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2*j := ⟨k/2, by omega⟩
      simp at l
      cases ih (pref j y) (.inl (by simp; omega)) with
      | stop s => exact .stop ((turn_even j r t q).stop (s.supply 4).T)
      | back u v c =>
        have m := c.le
        rw [count_pref] at m
        exact .drop (units_even j r t q u v) ⟨1, _, rfl⟩ (by simp; omega)
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
      exact .drop (units_odd j r t q) (pos3 _) (by simp [head3]; omega)

theorem units_even_scan (ih : Earlier (1 :: 1 :: w)) (j : Nat) (r : Run w ((2*j) :: x))
    (e : count ((2*j) :: x) = count w) (a : 3 ≤ cost (1 :: 1 :: w)) : Scan (1 :: 1 :: w) := by
  rw [count_even] at e
  cases ih x (.inl (by simp; omega)) with
  | stop s => exact .stop (units_done r s)
  | @back y t q d =>
    have := d.le
    cases ih (pref j y) (.inl (by simp; omega)) with
    | stop s => exact .stop ((turn_even j r t q).stop (s.supply 4).T)
    | back u v c =>
      have m := c.le
      rw [count_pref] at m
      exact .back (units_even j r t q u v) ⟨1, _, rfl⟩
        ⟨by simp; omega, fun _ => .even 0 _ _, fun _ _ => by rwa [cost_two]⟩

theorem units_long (k : Nat) (z : 0 < count ((k+2) :: w))
    (ih : Earlier (1 :: 1 :: (k+2) :: w)) : Scan (1 :: 1 :: (k+2) :: w) := by
  by_cases h : k = 0
  · subst k
    exact .stop (units_done (G_long 0 _) (G_zero _))
  by_cases e : k = 2
  · subst k
    exact .back (units_odd 0 (G_long 2 _) (G_long 0 _) (pos1 _)) (pos3 _)
      ⟨by simp [head3, pref], fun _ => .deep _ _ _, fun _ _ => Nat.le_refl _⟩
  have a := cost_tail k w h e
  cases ih.use (k :: w) (by simp) (by intro; omega) with
  | stop s => exact .stop (units_done (G_long k _) s)
  | @back y t q d =>
    have := d.le
    refine .back (units_odd 0 (G_long k _) t q) (pos3 _) ⟨by simp [head3, pref]; omega,
      fun _ => .deep _ _ _, ?_⟩
    intro _ l
    simp [head3, pref] at l
    have := d.size (by simpa using z) l
    have := cost_head y
    change cost (head3 y) ≤ _
    omega

theorem units_deep (k : Nat) (r : Run (1 :: (k+1) :: w) (head3 x))
    (b : Bound (1 :: (k+1) :: w) (head3 x))
    (e : count (head3 x) = count (1 :: (k+1) :: w)) (z : 0 < count (1 :: (k+1) :: w))
    (ih : Earlier (1 :: 1 :: 1 :: (k+1) :: w)) : Scan (1 :: 1 :: 1 :: (k+1) :: w) := by
  have a := cost_deep k w
  have c := cost_inner x
  have := b.size z e
  simp [head3] at e
  cases ih.use (1 :: x) (by simp [e]) (by intro; omega) with
  | stop s => exact .stop (units_done r s)
  | @back y t q d =>
    have := d.le
    refine .back (units_odd 1 r t q) (pos3 _) ⟨?_, fun _ => .deep _ _ _, ?_⟩
    · simp [head3, pref] at *
      omega
    · intro _ l
      simp [head3, pref] at l
      have := d.size (by simp at z ⊢; omega) (by simp; omega)
      have := cost_head (1 :: y)
      have u : cost (1 :: y) ≤ 1 + cost y := cost_pref 1 y
      change cost (head3 (1 :: y)) ≤ _
      omega

theorem scan_units (z : 0 < count w) (ih : Earlier (1 :: 1 :: w)) :
    Scan (1 :: 1 :: w) := by
  cases ih.before_units with
  | stop s => exact .stop (pair_done _ s)
  | @back x r p b =>
    rcases Nat.lt_or_eq_of_le b.le with l | e
    · obtain ⟨k, y, rfl⟩ := p
      exact units_lost ih r l
    cases b.form e with
    | nil => simp at z
    | long k w => exact units_long k z ih
    | even j w x =>
      rw [show 2*j+2 = 2*(j+1) by omega] at e r
      exact units_even_scan ih (j+1) r e (cost_units 0 w)
    | deep k w x => exact units_deep k r b e z ih

end Decidability.M4N2.Narrow.N30
