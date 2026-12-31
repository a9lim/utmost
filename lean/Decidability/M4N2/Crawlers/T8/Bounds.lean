import Decidability.M4N2.Crawlers.T8.Check

/-! # The finite T8 bounds on arbitrary left words -/

namespace Decidability.M4N2.Crawlers.T8

open Mode Tag

def color (w) := pre w 0
def cost (w) := add w 0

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

def Bound (m q w x) := Offer m q (color w) (color x) (cost x) (cost w + 3)

variable {v y w x u : Word} {m k h : Mode} {p q r : Tag}

theorem smaller (w : Word) (i : Fin 2) : cost w < cost (i :: w) := by
  change cost w < cost w + weight i (color w)
  have pos : ∀ a j, 0 < weight a j := by decide +kernel
  exact Nat.lt_add_of_pos_right (pos _ _)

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

theorem Bound.inner (e : Bound k p w x) (s : Inner v k p (color w)) :
    cost x < cost (v ++ w) := by
  rw [cost_append]
  obtain ⟨d, he, _, hm⟩ := e
  have a := s d he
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

end Decidability.M4N2.Crawlers.T8
