import Decidability.M4N2.Narrow.N57.Data

/-!
# A fixed point of inverse images

The state at root n accepts exactly those words on which n passes
can finish. The checker verifies the inverse-image equation at each
root and equality of the last two roots. A word passing that last
test therefore admits another pass to a word passing the same test.
-/

namespace Decidability.M4N2.Narrow.N57

open Mode

namespace Table

structure Valid (t : Table) (k : Nat) : Prop where
  reject : ∀ w, t.accept t.dead w = false
  start : ∀ w, t.accept (t.root 0) w = true
  stable : t.root (k+1) = t.root k
  links : ∀ n, n ≤ k → ∃ i, t.link g i (t.root (n+1)) (t.root n) = true
  rows : ∀ m i, i < t.size m → t.checkRow m i = true

variable {t : Table} {k : Nat}

theorem valid (e : t.check k = true) : Valid t k := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, f⟩, h⟩, u⟩, v⟩, l⟩, g⟩, p⟩, r⟩ := e
  constructor
  · intro w
    induction w with
    | nil => exact a
    | cons j w ih =>
      rcases bit j with rfl | rfl
      · exact (congrArg (fun q => t.accept q w) b).trans ih
      · exact (congrArg (fun q => t.accept q w) c).trans ih
  · rw [u]
    intro w
    induction w with
    | nil => exact d
    | cons j w ih =>
      rcases bit j with rfl | rfl
      · exact (congrArg (fun q => t.accept q w) f).trans ih
      · exact (congrArg (fun q => t.accept q w) h).trans ih
  · exact v
  · intro n hn
    exact ⟨_, every_spec l (Nat.lt_succ_of_le hn)⟩
  · intro m i hi
    cases m with
    | g => exact every_spec g hi
    | p => exact every_spec p hi
    | l => exact every_spec r hi

theorem Valid.row {m i q b} (v : Valid t k) (s : t.link m i q b = true) :
    t.checkRow m i = true ∧ src (t.row m i) = q ∧ dst (t.row m i) = b := by
  simp only [link, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at s
  exact ⟨v.rows _ _ s.1.1, s.1.2, s.2⟩

theorem Valid.image (v : Valid t k) {m w x} (e : Eval m w x) {i q b}
    (s : t.link m i q b = true) : t.accept q w = t.value b x := by
  induction e generalizing i q b <;>
    (obtain ⟨r, rfl, rfl⟩ := v.row s
     simp only [checkRow, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at r)
  case gNil => exact r.1.1.1.1.1.1
  case gO => exact r.1.1.1.1.1.2
  case gOO => exact r.1.1.1.1.2
  case gOI w => exact (congrArg (fun q => t.accept q w) r.1.1.1.2).trans (v.reject w)
  case gI w => exact congrArg (fun q => t.accept q w) r.1.1.2
  case gOOI w x _ ih => have h := ih r.1.2; cases x <;> exact h
  case gOOO w x _ ih => have h := ih r.2; cases x <;> exact h
  case lNil => exact r.1.1
  case lO w x _ ih => have h := ih r.1.2; cases x <;> exact h
  case lI w x _ ih => have h := ih r.2; cases x <;> exact h
  case pNil => exact r.1.1.1.1.1.1.1.1
  case pO => exact r.1.1.1.1.1.1.1.2
  case pI => exact r.1.1.1.1.1.1.2
  case pOO => exact r.1.1.1.1.1.2
  case pOI w => exact (congrArg (fun q => t.accept q w) r.1.1.1.1.2).trans (v.reject w)
  case pII w x _ ih => have h := ih r.1.1.1.2; cases x <;> exact h
  case pIO w x _ ih => have h := ih r.1.1.2; cases x <;> exact h
  case pOOI w x _ ih => have h := ih r.1.2; cases x <;> exact h
  case pOOO w x _ ih => have h := ih r.2; cases x <;> exact h

theorem Valid.next (v : Valid t k) {n w x} (h : n ≤ k) (s : Eval g w x) :
    t.accept (t.root (n+1)) w = t.value (t.root n) x := by
  obtain ⟨_, e⟩ := v.links _ h
  exact v.image s e

end Table

def infinite (w : Word) : Bool := table.accept (table.root 84) w

/-- The pass count refers to completed returns, with no bound on
the number of individual tape steps in one pass. -/
def Completes : Nat → Word → Prop
  | 0, _ => True
  | n+1, w => ∃ x, Eval g w (some x) ∧ Completes n x

theorem domain {n} (hn : n ≤ 85) (w) :
    table.accept (table.root n) w = true ↔ Completes n w := by
  have v := Table.valid checked
  induction n generalizing w with
  | zero => exact ⟨fun _ => trivial, fun _ => v.start _⟩
  | succ n ih =>
    have b : n ≤ 84 := Nat.le_of_succ_le_succ hn
    have d := ih (Nat.le_of_succ_le hn)
    constructor
    · intro h
      obtain ⟨x, e⟩ := eval w g
      rw [v.next b e] at h
      cases x with
      | none => contradiction
      | some x => exact ⟨x, e, (d _).mp h⟩
    · rintro ⟨x, e, h⟩
      rw [v.next b e]
      exact (d _).mpr h

def witness : Word := [1,1,1,1,0,0,1,1,0,1,1,1,1,1,0,0,1,1,1,1,1,1,1,0,1]

theorem sharp : Completes 83 witness ∧ ¬ Completes 84 witness := by
  rw [← domain (by decide : 83 ≤ 85), ← domain (by decide : 84 ≤ 85)]
  decide +kernel

theorem infinite_step {w} (h : infinite w = true) :
    ∃ x, Eval g w (some x) ∧ infinite x = true := by
  have v := Table.valid checked
  obtain ⟨x, e⟩ := eval w g
  unfold infinite at h
  rw [← v.stable, v.next (Nat.le_refl _) e] at h
  cases x with
  | none => contradiction
  | some x => exact ⟨x, e, h⟩

end Decidability.M4N2.Narrow.N57
