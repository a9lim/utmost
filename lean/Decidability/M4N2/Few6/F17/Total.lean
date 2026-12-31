import Decidability.M4N2.Few6.F17.Rules

/-!
# Termination of a scan and of its left continuation

The first induction uses the weighted cost of a right word.
A separate induction on the unscanned left word handles the
return. On a blank left half C can launch a new scan. If that
scan returns in B, one more scan suffices by parity.
-/

namespace Decidability.M4N2.Few6.F17

open Utmost Phase

def Total (w) := (∀ l, Settles (start w l)) ∨ ∃ q x, Scan w q x

theorem Total.zero {w} (t : Total w) : Total (O :: w) := by
  rcases t with h | ⟨q, x, s⟩
  · exact .inl fun l => Rank.reaches_of_reaches (step_zero w l) (h _)
  by_cases ne : q = a
  · subst q
    exact .inl fun l => Rank.reaches_of_reaches
      ((step_zero w l).trans (s.sound _)) ⟨1, rfl⟩
  · exact .inr ⟨_, _, s.zero ne⟩

theorem Total.pair {w} (t : Total w) (ih : ∀ v, cost v < cost (two w) → Total v) :
    Total (two w) := by
  rcases t with h | ⟨q, x, s⟩
  · exact .inl fun l => Rank.reaches_of_reaches (step_two w l) (h _)
  by_cases n : Nest q
  · have step := fun l =>
      (step_two w l).trans ((s.sound _).trans (retry _ _ _ n))
    rcases ih _ (s.second_lt n) with h | ⟨r, y, u⟩
    · exact .inl fun l => Rank.reaches_of_reaches (step l) (h _)
    by_cases ne : r = a
    · subst r
      exact .inl fun l => Rank.reaches_of_reaches ((step l).trans (u.sound _)) ⟨1, rfl⟩
    · exact .inr ⟨_, _, s.pair n u ne⟩
  · exact .inr ⟨_, _, s.flat n⟩

theorem total (w) : Total w := by
  generalize he : cost w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih : ∀ v, cost v < cost w → Total v :=
      fun v lt => prev (cost v) (he ▸ lt) v rfl
    match w with
    | [] => exact .inl start_nil
    | i :: w =>
      rcases bit i with rfl | rfl
      · exact (ih w (by rw [cost_zero]; omega)).zero
      match w with
      | [] => exact .inr ⟨_, _, .last⟩
      | j :: w =>
        rcases bit j with rfl | rfl
        · exact .inr ⟨_, _, .turn⟩
        · exact (ih _ (first_lt w)).pair ih

theorem escapeA (x) : Settles (back a x []) := by
  obtain ⟨_, hr, _, hd, _⟩ := machineClosed.wellFormed_spec 2 wf
  have check : ∀ i : Fin 12, machineClosed.nonhalt 0 0 0
      (machineClosed.dR (machineClosed.dR i.val 0) 1) = true := by decide +kernel
  exact ⟨0, check ⟨_, machineClosed.classR_lt hr hd (I :: O :: I :: x)⟩⟩

theorem escapeD (x) : Settles (back d x []) := by
  obtain ⟨_, hr, _, hd, _⟩ := machineClosed.wellFormed_spec 2 wf
  have check : ∀ i : Fin 12, machineClosed.nonhalt 0 3 0 (machineClosed.dR i.val 0) = true := by
    decide +kernel
  exact ⟨0, check ⟨_, machineClosed.classR_lt hr hd (I :: O :: I :: x)⟩⟩

theorem blankC (x) :
    Settles (back c x []) ∨
    odd x = true ∧ ∃ y, odd y = false ∧ Reaches machine (back c x []) (back c y []) := by
  have move : Reaches machine (back c x []) (start (one x) (two [])) := ⟨5, rfl⟩
  rcases total (one x) with h | ⟨q, y, s⟩
  · exact .inl (Rank.reaches_of_reaches move (h _))
  have t := move.trans (s.sound _)
  cases q with
  | a => exact .inl (Rank.reaches_of_reaches t ⟨1, rfl⟩)
  | b =>
    have even := s.b_even rfl ⟨_, rfl⟩
    have hx := s.parity
    simp only [odd, if_true] at hx
    have oddx : odd x = true := by cases e : odd x <;> first | rfl | (rw [e] at hx; contradiction)
    exact .inr ⟨oddx, two y, by simp only [odd, if_true, Bool.not_not, even],
      (t.trans (up_twice _ _ _ (by decide))).trans ⟨1, rfl⟩⟩
  | c => exact .inl (Rank.reaches_of_reaches (t.trans (up_twice _ _ _ (by decide))) (escapeD _))
  | d => exact .inl (Rank.reaches_of_reaches (t.trans (up_twice _ _ _ (by decide))) (escapeD _))


theorem escapeC (x) : Settles (back c x []) := by
  rcases blankC x with s | ⟨_, y, even, move⟩
  · exact s
  apply Rank.reaches_of_reaches move
  rcases blankC y with s | ⟨h, _⟩
  · exact s
  · rw [even] at h
    contradiction

theorem left (l) : ∀ q x, Settles (back q x l) := by
  induction l with
  | nil =>
    intro q x
    cases q with
    | a => exact escapeA x
    | b => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (escapeC x)
    | c => exact escapeC x
    | d => exact escapeD x
  | cons i l ih =>
    intro q x
    rcases bit i with rfl | rfl
    · cases q with
      | a => exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih b (block x))
      | b => exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih c x)
      | d => exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih a x)
      | c =>
        have move : Reaches machine (back c x (O :: l)) (start (one x) (two l)) := ⟨5, rfl⟩
        rcases total (one x) with h | ⟨r, y, s⟩
        · exact Rank.reaches_of_reaches move (h _)
        apply Rank.reaches_of_reaches (move.trans (s.sound _))
        by_cases ne : r = a
        · subst r
          exact ⟨1, rfl⟩
        · exact Rank.reaches_of_reaches (up_twice _ _ _ ne) (ih _ _)
    · by_cases ne : q = a
      · subst q
        exact ⟨1, rfl⟩
      · exact Rank.reaches_of_reaches (up_step q x l ne) (ih _ _)

theorem start_settles (w l) : Settles (start w l) := by
  rcases total w with h | ⟨_, _, s⟩
  · exact h l
  · exact Rank.reaches_of_reaches (s.sound l) (left l _ _)

end Decidability.M4N2.Few6.F17
