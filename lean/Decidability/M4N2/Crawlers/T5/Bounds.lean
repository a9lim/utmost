import Decidability.M4N2.Crawlers.T5.Check

/-! # The finite T5 bounds on arbitrary right words -/

namespace Decidability.M4N2.Crawlers.T5

open Mode Tag

def color (w) := pre w 0
def cost (w) := add w 0
def measure (m w) := cost w + bonus m (color w)
def height (w) := (row (color w)).height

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

def Bound (m q w x) := Offer m q (color w) (color x) (cost x) (cost w + 32)

variable {v y w x u : Word} {m k h : Mode} {p q r : Tag}

theorem first_lt (e : First v m k (color w)) : measure k w < measure m (v ++ w) := by
  rw [measure, measure, cost_append, color_append, Nat.add_assoc]
  exact Nat.add_lt_add_left e _

theorem base_bound (e : Base v y m q (color w)) : Bound m q (v ++ w) (y ++ w) := by
  unfold Bound
  rw [color_append, color_append, cost_append, cost_append]
  obtain ⟨_, he, hj, hm⟩ := e
  exact ⟨_, he, hj, by omega⟩

theorem Bound.direct (e : Bound k p w x) (s : Simple v y m q k p (color w)) :
    Bound m q (v ++ w) (y ++ x) := by
  unfold Bound
  rw [color_append, color_append, cost_append, cost_append]
  obtain ⟨d, he, hj, hm⟩ := e
  have a := s d he
  rw [hj] at a
  obtain ⟨_, hd, dk, dm⟩ := a
  exact ⟨_, hd, dk, by omega⟩

theorem Bound.inner (e : Bound k p w x) (s : Inner v m k p h (color w)) :
    measure h x < measure m (v ++ w) := by
  rw [measure, measure, cost_append, color_append]
  obtain ⟨d, he, hj, hm⟩ := e
  have a := s d he
  rw [hj] at a
  omega

theorem Bound.nest (e : Bound k p w x) (s : Nested v y m q k p h r (color w))
    (d : Bound h r x u) : Bound m q (v ++ w) (y ++ u) := by
  unfold Bound
  rw [color_append, color_append, cost_append, cost_append]
  obtain ⟨j, he, hj, hm⟩ := e
  obtain ⟨l, hd, dk, dm⟩ := d
  have a := s j he
  rw [hj] at a
  have b := a l hd
  rw [dk] at b
  obtain ⟨_, hf, fk, fm⟩ := b
  exact ⟨_, hf, fk, by omega⟩

theorem Bound.drop {i} (e : Bound t p w x) (s : Drop p i (color w)) :
    height (i :: x) < height w := by
  obtain ⟨j, he, hj, _⟩ := e
  have a := s j he
  rw [hj] at a
  exact a

end Decidability.M4N2.Crawlers.T5
