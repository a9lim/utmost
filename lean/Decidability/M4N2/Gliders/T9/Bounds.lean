import Decidability.M4N2.Gliders.T9.Check

/-!
# Lifting the finite T9 checks to arbitrary words
-/

namespace Decidability.M4N2.Gliders.T9

open Mode Tag

def color (w) := pre w 0
def cost (w) := add w 0
def measure (m w) := cost w + bonus m (color w)

theorem color_append (v w) : color (v ++ w) = pre v (color w) := by
  induction v with
  | nil => rfl
  | cons i v ih => exact congrArg (next i) ih

theorem cost_append (v w) : cost (v ++ w) = cost w + add v (color w) := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    change cost (v ++ w) + weight i (color (v ++ w)) = _
    rw [ih, color_append, add, Nat.add_assoc]

theorem stamped (w x) (h : stamp (color w) = some x) : w = x := by
  induction w generalizing x with
  | nil => exact Option.some.inj h
  | cons s w ih =>
    change stamp (next s (color w)) = some x at h
    rcases stamp_check (color w) s with a | a
    · rw [a] at h; contradiction
    rw [a] at h
    cases b : stamp (color w) with
    | none => rw [b] at h; contradiction
    | some v =>
      rw [b] at h
      exact (congrArg (s :: ·) (ih v b)).trans (Option.some.inj h)

theorem cut_stop {w} (h : color w = cut) : Ends g w := by
  have a : stamp (color w) = some key := by rw [h]; rfl
  exact stamped w key a ▸ key_stop

def Bound (q w x) := Offer q (color w) (color x) (cost x) (cost w + 1024)

variable {v z w x y : Word} {m : Mode} {p q : Tag}

theorem first_lt (h : First v m (color w)) :
    measure c w < measure m (v ++ w) := by
  rw [measure, measure, cost_append, color_append]
  rw [Nat.add_assoc]
  exact Nat.add_lt_add_left h _

theorem base_bound (h : Base v z q (color w)) : Bound q (v ++ w) (z ++ w) := by
  unfold Bound
  rw [color_append, color_append, cost_append, cost_append]
  obtain ⟨e, he, hj, hm⟩ := h
  exact ⟨e, he, hj, by omega⟩

theorem Bound.direct (h : Bound p w x) (a : Simple v z p q (color w)) :
    Bound q (v ++ w) (z ++ x) := by
  unfold Bound
  rw [color_append, color_append, cost_append, cost_append]
  obtain ⟨e, he, hj, hm⟩ := h
  have b := a e he
  rw [hj] at b
  obtain ⟨d, hd, dk, dm⟩ := b
  exact ⟨d, hd, dk, by omega⟩

theorem Bound.inner (h : Bound p w x) (a : Nested v z m p q (color w))
    (nx : color x ≠ cut) : measure g x < measure m (v ++ w) := by
  rw [measure, measure, cost_append, color_append]
  obtain ⟨e, he, hj, hm⟩ := h
  have b := (a e he (hj ▸ nx)).1
  rw [hj] at b
  omega

theorem Bound.nest (h : Bound p w x) (a : Nested v z m p q (color w))
    (nx : color x ≠ cut) (b : Bound r x y) : Bound q (v ++ w) (z ++ y) := by
  unfold Bound
  rw [color_append, color_append, cost_append, cost_append]
  obtain ⟨e, he, hj, hm⟩ := h
  obtain ⟨d, hd, dk, dm⟩ := b
  have t := (a e he (hj ▸ nx)).2
  rw [hj] at t
  have u := t d hd
  rw [dk] at u
  obtain ⟨f, hf, fk, fm⟩ := u
  exact ⟨f, hf, fk, by omega⟩

end Decidability.M4N2.Gliders.T9
