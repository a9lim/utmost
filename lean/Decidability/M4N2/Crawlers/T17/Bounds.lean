import Decidability.M4N2.Crawlers.T17.Check

/-!
# Comparing nested scans and successive visits to the right end
-/

namespace Decidability.M4N2.Crawlers.T17

open Utmost Mode Tag Frame

variable {x y z u v w : Stack} {a b k : Mode} {q t : Tag} {l r : Word}

def color (w) := pre w 0
def cost (w) := add w 0
def rank (a w) := cost w + 5 * mass w + height a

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

theorem mass_append (v w) : mass (v ++ w) = mass w + mass v := by
  induction v with
  | nil => rfl
  | cons i v ih => cases i <;> simp only [List.cons_append, mass, ih, Nat.add_assoc]

structure Bound (a : Mode) (q : Tag) (w x : Stack) : Prop where
  size : mass x + kept q = mass w + width a
  offer : Offer a q (color w) (color x) (cost x) (cost w + 2)

theorem nR_bound (w) : Bound R bare (n :: w) (n :: m :: m :: w) := by
  constructor
  · simp only [mass, kept, width]
  · obtain ⟨e,h,j,c⟩ := nR_check (color w)
    refine ⟨e,h,j,?_⟩
    change cost ([n,m,m] ++ w) + e.2 ≤ cost w + weight n (color w) + 2
    rw [cost_append]
    omega

theorem rank_first (h : First v a k (color w)) : rank k w < rank a (v ++ w) := by
  unfold rank
  rw [cost_append, mass_append]
  omega

theorem Bound.direct (e : Bound k t w x) (h : Simple v y a q k t (color w)) :
    Bound a q (v ++ w) (y ++ x) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨s,j,hj,dj,c⟩ := e
  have g := h j hj
  rw [dj] at g
  obtain ⟨l,hl,dl,d⟩ := g
  constructor
  · rw [mass_append, mass_append]
    omega
  · rw [color_append, color_append, cost_append, cost_append]
    exact ⟨l,hl,dl,by omega⟩

theorem Bound.inner (e : Bound k t w x) (h : Nested v a k t b (color w)) :
    rank b x < rank a (v ++ w) := by
  obtain ⟨s,j,hj,_,c⟩ := e
  have g := (h.2 j hj).1
  unfold rank
  rw [cost_append, mass_append]
  omega

theorem Bound.nest (e : Bound k t w x) (h : Nested v a k t b (color w))
    (f : Bound b q x y) : Bound a q (v ++ w) y := by
  obtain ⟨p,h⟩ := h
  obtain ⟨s,j,hj,dj,c⟩ := e
  obtain ⟨r,l,hl,dl,d⟩ := f
  have g := (h j hj).2
  rw [dj] at g
  obtain ⟨i,hi,di,z⟩ := g q l hl
  constructor
  · rw [mass_append]
    omega
  · rw [color_append, cost_append]
    exact ⟨i,hi,di.trans dl,by omega⟩

theorem Bound.drop (h : Bound R1 q w x) (hq : q ≠ bare) (hx : color x ≠ 0) :
    cost x + 2 ≤ cost w := by
  obtain ⟨_,i,hi,d,c⟩ := h
  have a := frontier_check _ q hq i hi (d ▸ hx)
  omega

end Decidability.M4N2.Crawlers.T17
