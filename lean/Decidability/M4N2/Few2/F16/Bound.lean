import Decidability.M4N2.Few2.F16.Scan

/-!
# Controlling growth in #16

Count gaps with an even number of zeros. At a fixed count a scan
can add two cells, but then the end of the word is protected. The
next scan preserves this property and cannot grow, even with any
number of unit gaps supplied at the front.
-/

namespace Decidability.M4N2.Few2.F16

def count : Gaps → Nat
  | [] => 0
  | k :: w => (if k % 2 = 0 then 1 else 0) + count w

def span : Gaps → Nat
  | [] => 0
  | k :: w => k + 1 + span w

@[simp] theorem count_nil : count [] = 0 := rfl
@[simp] theorem count_zero (w) : count (0 :: w) = 1 + count w := rfl
@[simp] theorem count_one (w) : count (1 :: w) = count w := by simp [count]
@[simp] theorem count_two (w) : count (2 :: w) = 1 + count w := rfl
@[simp] theorem count_three (w) : count (3 :: w) = count w := by simp [count]
@[simp] theorem count_add (k w) : count ((k+2) :: w) = count (k :: w) := by
  simp [count]
@[simp] theorem count_even (j w) : count ((2*j) :: w) = 1 + count w := by
  simp [count]
@[simp] theorem count_odd (j w) : count ((2*j+1) :: w) = count w := by
  simp [count, Nat.add_mod]
@[simp] theorem count_pref (j w) : count (pref j w) = count w := by
  induction j <;> simp_all [pref]

@[simp] theorem span_pref (j w) : span (pref j w) = 2*j + span w := by
  induction j with
  | zero => simp [pref]
  | succ j ih => rw [pref, span, ih]; omega

inductive Units : Gaps → Prop where
  | nil : Units []
  | cons {x} : Units x → Units (1 :: x)

/-- If there is a last even gap, it is zero, or it is two with
    at least one following gap. Everything after it must be a unit.
    With no even gap, require a nonempty string of units. -/
inductive Safe : Gaps → Prop where
  | last : Safe [1]
  | zero {x} : Units x → Safe (0 :: x)
  | two {x} : Units x → Safe (2 :: 1 :: x)
  | cons {x k} : Safe x → (0 < count x ∨ k = 1) → Safe (k :: x)

variable {w x y : Gaps} {k : Nat}

theorem Safe.one (h : Safe x) : Safe (1 :: x) := .cons h (.inr rfl)

theorem Safe.pref (h : Safe x) (j) : Safe (F16.pref j x) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.one

theorem Units.safe (h : Units x) : Safe (1 :: x) := by
  induction h with
  | nil => exact .last
  | cons _ ih => exact ih.one

theorem Safe.units (h : Safe x) (z : count x = 0) : Units x := by
  induction h with
  | last => exact .cons .nil
  | zero | two => simp at z
  | cons h hk ih =>
    rcases hk with l | rfl
    · rw [count] at z; exfalso; omega
    · exact .cons (ih (by simpa using z))

theorem Safe.tail (h : Safe (k :: x)) (e : x ≠ []) : Safe x := by
  cases h with
  | last => exact (e rfl).elim
  | cons h _ => exact h
  | two u => exact u.safe
  | zero u =>
    cases u with
    | nil => exact (e rfl).elim
    | cons h => exact h.safe

theorem Safe.two_one (h : Safe x) : Safe (2 :: 1 :: x) := by
  rcases Nat.eq_zero_or_pos (count x) with z | l
  · exact .two (h.units z)
  · exact .cons h.one (.inl (by simpa using l))

theorem Safe.long (h : Safe ((k+2) :: x)) : Safe (1 :: k :: x) := by
  apply Safe.one
  cases h with
  | two u => exact .zero (.cons u)
  | cons s l =>
    rcases l with lt | e
    · exact .cons s (.inl lt)
    · exfalso; omega

theorem Safe.shift (h : Safe (1 :: 0 :: (k+1) :: x)) (e : k % 2 = 0) :
    Safe (3 :: k :: x) := by
  have g : Safe (k :: x) := by
    cases h.tail (by simp) with
    | zero u =>
      cases u with
      | cons t => exact .zero t
    | cons s _ =>
      cases s with
      | two => exfalso; omega
      | last => exact .zero .nil
      | cons s l =>
        rcases l with lt | e
        · exact .cons s (.inl lt)
        · have : k = 0 := by omega
          subst k
          rcases Nat.eq_zero_or_pos (count x) with z | lt
          · exact .zero (s.units z)
          · exact .cons s (.inl lt)
  exact .cons g (.inl (by simp [count, e]; omega))

def Smaller (x w : Gaps) : Prop :=
  count x < count w ∨ count x = count w ∧ span x < span w

/-- At equal count either the scan preserves the span and protection,
    or it starts unprotected and leaves the end protected. -/
structure Bound (w x : Gaps) : Prop where
  le : count x ≤ count w
  size : count x = count w → span x ≤ span w + 2
  keep : count x = count w → Safe w → Safe x
  fixed : count x = count w → Safe w → span x ≤ span w
  grow : count x = count w → span w < span x → Safe x

theorem Bound.drop (h : count x < count w) : Bound w x := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩ <;> intro e <;> exfalso <;> omega

theorem Bound.same (h : count x = count w) (s : span x = span w) (k : Safe w → Safe x) :
    Bound w x := by
  exact ⟨Nat.le_of_eq h, by omega, fun _ => k, fun _ _ => by omega, fun _ l => by exfalso; omega⟩


theorem Safe.single (h : Safe [k]) : k ≤ 1 := by
  cases h with
  | last | zero => decide
  | cons s => cases s

theorem Bound.even (h : Bound w x) (j : Nat) :
    Bound (1 :: (2*j+2) :: w) (2 :: pref (j+1) x) := by
  have safe : Safe (1 :: (2*j+2) :: w) → Safe w := by
    intro s
    have g := s.tail (by simp)
    cases w with
    | nil => have := g.single; exfalso; omega
    | cons => exact g.tail (by simp)
  have out : Safe x → Safe (2 :: pref (j+1) x) := fun s => (s.pref j).two_one
  have := h.le
  constructor
  · simp; omega
  · intro e; simp at e; have := h.size e; simp only [span, span_pref]; omega
  · intro e s; simp at e; exact out (h.keep e (safe s))
  · intro e s; simp at e; have := h.fixed e (safe s); simp only [span, span_pref]; omega
  · intro e l; simp at e; exact out (h.grow e (by simp only [span, span_pref] at l; omega))

theorem Bound.next (h : Bound w x) (j : Nat) :
    Smaller (pref j x) (1 :: (2*j+1) :: w) := by
  simp only [Smaller, count_pref, count_one, count_odd, span_pref, span]
  exact (Nat.lt_or_eq_of_le h.le).imp_right fun e => ⟨e, by have := h.size e; omega⟩

/-- Only one of the nested calls can spend the allowance of two cells. -/
theorem Bound.odd (h : Bound w x) (ne : w ≠ []) (j : Nat) (g : Bound (pref j x) y) :
    Bound (1 :: (2*j+1) :: w) (1 :: 1 :: y) := by
  have s : Safe (1 :: (2*j+1) :: w) → Safe w := fun u => (u.tail (by simp)).tail ne
  have l := g.le
  rw [count_pref] at l
  have := h.le
  have hx : count y = count w → count x = count w := by omega
  have hy : count y = count w → count y = count (pref j x) := by rw [count_pref]; omega
  constructor
  · simp; omega
  · simp only [count_one, count_odd, span]
    intro e
    have a := h.size (hx e)
    have b := g.size (hy e)
    rw [span_pref] at b
    rcases Nat.lt_or_ge (span w) (span x) with lt | ge
    · have c := g.fixed (hy e) ((h.grow (hx e) lt).pref j)
      rw [span_pref] at c
      omega
    · omega
  · simp only [count_one, count_odd]
    intro e u
    exact (g.keep (hy e) ((h.keep (hx e) (s u)).pref j)).one.one
  · simp only [count_one, count_odd, span]
    intro e u
    have a := h.fixed (hx e) (s u)
    have b := g.fixed (hy e) ((h.keep (hx e) (s u)).pref j)
    rw [span_pref] at b
    omega
  · simp only [count_one, count_odd, span]
    intro e b
    apply Safe.one
    apply Safe.one
    rcases Nat.lt_or_ge (span w) (span x) with lt | ge
    · exact g.keep (hy e) ((h.grow (hx e) lt).pref j)
    · exact g.grow (hy e) (by rw [span_pref]; omega)

end Decidability.M4N2.Few2.F16
