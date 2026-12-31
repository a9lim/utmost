import Decidability.M4N2.Narrow.N57.Tape

/-!
# The blank right frontier of #57

At B the left word is empty, starts in 0 and grows by zeros,
or starts in 1 and follows G. There is also a left-edge escape
within a pass. It adds a 1 to the right in eleven steps.
-/

namespace Decidability.M4N2.Narrow.N57

open Utmost Mode

theorem safe_next (w : Word) (h : safe w = true) :
    ∃ x, Reaches machine (step machine (front w)) (front x) ∧ safe x = true := by
  match w with
  | [] => contradiction
  | a :: w =>
    rcases bit a with rfl | rfl
    · exact ⟨O :: O :: w, ⟨2, rfl⟩, rfl⟩
    · obtain ⟨x, e, f⟩ := infinite_step (w := w) h
      exact ⟨I :: x, (show G w (some x) from realize e) [], f⟩

theorem running {k : Nat} {s d} (a : Reaches machine (step machine s) d)
    (b : (run machine k d).isHalted = false) :
    (run machine (k+1) s).isHalted = false := by
  obtain ⟨m, hm⟩ := a
  rw [← hm, ← run_add, Nat.add_comm, run_add] at b
  rw [run]
  cases e : run machine k (step machine s) with
  | running => rfl
  | halted => rw [e, run_halted] at b; contradiction

theorem safe_runs (k : Nat) (w : Word) (h : safe w = true) :
    (run machine k (front w)).isHalted = false := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_, a, b⟩ := safe_next w h
    exact running a (ih _ b)

theorem escape_runs (k : Nat) (r) :
    (run machine k (start [O,O,O] r)).isHalted = false := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => exact running ⟨10, rfl⟩ (ih (I :: r))

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l, i, r⟩ := t
  simp only [perpetual, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨k, hk⟩
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, g⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, g⟩
  · exact Bool.false_ne_true ((safe_runs k l g).symm.trans hk)
  · cases r with
    | nil => contradiction
    | cons j r =>
      cases g
      exact Bool.false_ne_true ((escape_runs k r).symm.trans hk)

theorem finite_passes (n : Nat) (hn : n ≤ 84) (w) (d : table.accept (table.root n) w = false) :
    Settles (front (I :: w)) := by
  have v := Table.valid checked
  induction n generalizing w with
  | zero => exact False.elim (Bool.false_ne_true (d.symm.trans (v.start _)))
  | succ n ih =>
    obtain ⟨x, e⟩ := eval w g
    have a : Reaches machine (front (I :: w)) (start w []) := ⟨1, rfl⟩
    have b : G w x := realize e
    have h := Nat.le_of_succ_le hn
    rw [v.next h e] at d
    cases x with
    | none => exact Rank.reaches_of_reaches a (b _)
    | some x => exact Rank.reaches_of_reaches (a.trans (b _)) (ih h x d)

theorem frontier (w : Word) : Settles (front w) := by
  match w with
  | [] => exact ⟨3, rfl⟩
  | a :: v =>
    rcases bit a with rfl | rfl
    · exact ⟨0, rfl⟩
    · cases h : infinite v with
      | true => exact ⟨0, by change (infinite v || false) = true; rw [h]; rfl⟩
      | false => exact finite_passes 84 (Nat.le_refl _) v h

end Decidability.M4N2.Narrow.N57
