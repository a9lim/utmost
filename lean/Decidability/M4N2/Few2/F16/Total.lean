import Decidability.M4N2.Few2.F16.Bound

/-!
# Termination of the right scan of #16

The odd case below is the nested call. The even-gap bound on the
first return gives a smaller argument for the second call. The
protected suffix then gives the same bound on the composite.
-/

namespace Decidability.M4N2.Few2.F16

open Decidability.M4N2.GapScan

inductive Scan (w : Gaps) : Prop where
  | stop : Stops lastAction (G w) → Scan w
  | back {x} : G w ⟹ A x → Pos x → Bound w x → Scan w

variable {w x : Gaps}

theorem even_return (r : G w ⟹ A x) (p : Pos x) (j : Nat) :
    G (1 :: (2*j+2) :: w) ⟹ A (2 :: pref (j+1) x) := by
  have h := (G_pair (2*j+1) w).trans (r.supply _).T
  rw [show 2*j+1+3 = 2*(j+2) by omega] at h
  exact h.trans ((supply_even (j+2) p).T.trans (T_A _ _))

theorem odd_return (r : G w ⟹ A x) (p : Pos x) (j : Nat) :
    G (1 :: (2*j+1) :: w) ⟹ GapScan.supply 4 (G (pref j x)) := by
  have h := (G_pair (2*j) w).trans (r.supply _).T
  rw [show 2*j+3 = 2*(j+1)+1 by omega] at h
  exact h.trans ((supply_odd (j+1) p).T.trans (T_B_one _))

theorem unit_stop (j : Nat) : Stops lastAction (G (pref (j+1) [])) := by
  match j with
  | 0 => exact G_one
  | 1 => exact (odd_return G_nil ⟨0, [], rfl⟩ 0).stop (G_one.supply 4)
  | j+2 => exact (G_pair 0 _).stop ((unit_stop j).supply 3).T

theorem scan_even (j) (h : Scan w) : Scan (1 :: (2*j+2) :: w) := by
  cases h with
  | stop s => exact .stop ((G_pair (2*j+1) _).stop (s.supply _).T)
  | back r p l => exact .back (even_return r p j) ⟨1, _, rfl⟩ (l.even j)

theorem scan_odd (j) (ih : ∀ x, Smaller x (1 :: (2*j+1) :: w) → Scan x) :
    Scan (1 :: (2*j+1) :: w) := by
  cases w with
  | nil =>
    clear ih
    have h : pref j [1] = pref (j+1) [] := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pref, ih]; rfl
    have r := odd_return G_nil ⟨0, [], rfl⟩ j
    rw [h] at r
    exact .stop (r.stop ((unit_stop j).supply 4))
  | cons k w =>
    have hw := ih (k :: w) (.inr ⟨by simp, by simp only [span]; omega⟩)
    cases hw with
    | stop s => exact .stop ((G_pair (2*j) _).stop (s.supply _).T)
    | @back x r p l =>
      have u := odd_return r p j
      cases ih _ (l.next j) with
      | stop s => exact .stop (u.stop (s.supply 4))
      | back t q b =>
        exact .back (u.trans ((t.supply 4).trans (supply_even 2 q))) (q.pref 2)
          (l.odd (by simp) j b)

theorem scan_ten_succ (k w) : Scan (1 :: 0 :: (k+1) :: w) := by
  refine .back (G_ten_succ _ _) ⟨2, _, rfl⟩ ?_
  by_cases e : k % 2 = 0
  · apply Bound.same _ _ (fun h => h.shift e)
    · simp [count, e, show (k+1)%2 ≠ 0 by omega]
    · simp only [span]; omega
  · apply Bound.drop
    simp [count, e, show (k+1)%2 = 0 by omega]
    omega

theorem scan_ten_zero (w) (h : Scan (1 :: w)) : Scan (1 :: 0 :: 0 :: w) := by
  cases h with
  | stop s => exact .stop ((G_ten_zero _).stop s.T.T)
  | back r p l =>
    obtain ⟨k, x, rfl⟩ := p
    have u := (G_ten_zero _).trans ((r.T.trans (T_A _ _)).T.trans (T_A _ _))
    refine .back u ⟨_, _, rfl⟩ (.drop ?_)
    have := l.le
    simp at this ⊢
    omega

theorem scan_step (w : Gaps) (ih : ∀ x, Smaller x w → Scan x) : Scan w := by
  match w with
  | [] =>
    refine .back G_nil ⟨0, _, rfl⟩ ⟨by decide, by decide, ?_, ?_, fun _ _ => .last⟩
    · intro _ h; cases h
    · intro _ h; cases h
  | 0 :: w => exact .stop (G_zero _)
  | (k+2) :: w =>
    exact .back (G_long k w) ⟨0, _, rfl⟩ (.same (by simp) (by simp only [span]; omega) Safe.long)
  | [1] => exact .stop G_one
  | [1, 0] => exact .back G_ten ⟨2, _, rfl⟩ (.drop (by decide))
  | 1 :: 0 :: 0 :: w =>
    exact scan_ten_zero w (ih _ (.inl (by simp; omega)))
  | 1 :: 0 :: (k+1) :: w => exact scan_ten_succ _ _
  | 1 :: (k+1) :: w =>
    rcases Nat.lt_or_ge (k%2) 1 with l | l
    · have h : k = 2*(k/2) := by omega
      rw [h] at ih ⊢
      exact scan_odd _ ih
    · have h : k+1 = 2*(k/2)+2 := by omega
      rw [h] at ih ⊢
      apply scan_even
      apply ih
      unfold Smaller
      simp only [count_one, count_add, count_even]
      left; omega

theorem scan (w) : Scan w := by
  suffices ∀ n k, ∀ w, count w = n → span w = k → Scan w from this _ _ w rfl rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n outer =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k inner =>
      intro w hn hk
      apply scan_step
      rintro x (lt | ⟨e, lt⟩)
      · exact outer _ (hn ▸ lt) _ x rfl rfl
      · exact inner _ (hk ▸ lt) x (e.trans hn) rfl

end Decidability.M4N2.Few2.F16
