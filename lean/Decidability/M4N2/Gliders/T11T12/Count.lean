import Decidability.M4N2.Gliders.T11T12.Check

/-! # Lifting the checked relation to every finite stack -/

namespace Decidability.M4N2.Gliders.T11T12

open Letter

namespace Table

variable {t : Table}

theorem image {i v a b} (ok : t.check = true) (h : t.link i v a b = true) :
    t.label v = t.count a ∧
    (∃ j, t.link j (t.U v) (a.push t.U t.triple) (.a (t.triple v)) = true) ∧
    (∃ j, t.link j (t.S v) b (a.turn t.pair) = true) := by
  simp only [link, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hi, rfl⟩, rfl⟩, rfl⟩ := h
  have g := row_ok ok hi
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at g
  exact ⟨g.1.1, ⟨_, g.1.2⟩, ⟨_, g.2⟩⟩

theorem read_pass (ok : t.check = true) (w : Stack) :
    ∃ i, t.link i (t.read w) ((pass w).1.map t.read) ((pass w).2.map t.read) = true := by
  induction w with
  | nil => exact ⟨0, (Bool.and_eq_true _ _ |>.mp ok).1⟩
  | cons k w ih =>
    obtain ⟨i, h⟩ := ih
    obtain ⟨_, a, b⟩ := image ok h
    cases k <;> simp only [pass, read] <;> cases e : (pass w).1 <;>
      rw [e] at a b
    all_goals first | exact b | exact a

def height (t : Table) (w) := t.label (t.read w)

theorem height_eq (ok : t.check = true) (w) : t.height w =
    match (pass w).1 with
    | .done => 0
    | .a v => bump (t.height (u :: v))
    | .b v => bump (t.height (V v)) := by
  obtain ⟨i, h⟩ := read_pass ok w
  have e := (image ok h).1
  cases g : (pass w).1 <;> rw [g] at e <;> exact e

end Table

end Decidability.M4N2.Gliders.T11T12
