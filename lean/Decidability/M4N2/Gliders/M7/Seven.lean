import Decidability.M4N2.Gliders.M7.Height

/-!
# Sharp bound on strings of consecutive four-run words

A streak counts returns whose inputs have the specified form and
are outside the drift. The last output can have any shape.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

abbrev Step := Jump turn glide
def Covered (w : Word) : Prop := ∃ b i j m x, w = runs b i j m x

inductive Streak : Nat → Word → Word → Prop where
  | done {x} : Streak 0 x x
  | more {b i j m x y z n} :
    Step y (runs b i j m x) → Streak n y z → Streak (n+1) (runs b i j m x) z

variable {x y z : Word} {b i j m n : Nat}

theorem height_pos (b i j) : 0 < height b i j := by
  match b with
  | 0 => cases i <;> exact Nat.zero_lt_succ _
  | 1 =>
    change 0 < cost i
    unfold cost
    split <;> decide
  | 2 | 3 | _+4 => exact Nat.zero_lt_succ _

theorem Streak.bound (h : Streak n (runs b i j m x) z) : n ≤ height b i j := by
  induction n generalizing b i j m x with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    generalize e : runs b i j m x = w at h
    cases h with
    | @more c u v k t y _ _ p q =>
      obtain ⟨rfl,rfl,rfl⟩ := run_lengths (x := zeros (2*m) (I :: x)) (y := zeros (2*k) (I :: t)) e
      cases n with
      | zero => exact height_pos _ _ _
      | succ n =>
        cases q with
        | more a f => exact Nat.lt_of_le_of_lt (ih (.more a f)) (height_lt p a.1)

theorem Streak.le_seven (h : Streak n x z) : n ≤ 7 := by
  cases h with
  | done => exact Nat.zero_le _
  | more a f => exact Nat.le_trans (Streak.bound (.more a f)) (height_bound _ _ _)

theorem Streak.sound (h : Streak n x z) :
    Reaches (machine turn) (wall x) (wall z) := by
  induction h with
  | done => exact ⟨0,rfl⟩
  | more p _ ih => exact (p.2.sound (by decide)).trans ih

/-- All seven returns take place before the suffix is needed. -/
theorem seven (x : Word) : ∃ t, Streak 7 (runs 3 4 0 0 x) (P (P t)) := by
  exact ⟨_, .more ⟨rfl,many 1 4 0 0 x⟩
    (.more ⟨rfl,two 0 4 0 _⟩
    (.more ⟨rfl,four 4 0 0 _⟩
    (.more ⟨rfl,many 2 1 0 0 _⟩
    (.more ⟨rfl,two 0 0 0 _⟩
    (.more ⟨rfl,four 0 0 0 _⟩
    (.more ⟨rfl,two 1 0 0 _⟩ .done))))))⟩

end Decidability.M4N2.Gliders.M7
