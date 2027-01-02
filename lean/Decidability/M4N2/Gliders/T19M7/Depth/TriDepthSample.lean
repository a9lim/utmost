import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthDecision

/-!
# Exact sampling bound for short blocks from arbitrarily long words
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}

open Stack

def Free (x : W) := ∀ y, x≠t y
def Segment (d n x) := Blocked d n x ∧ ∃ y, Route Takes n x y ∧ Free y

theorem Free.of_prefix (p : Pre u x) (g : Free x) : Free u := by
  obtain ⟨_,rfl⟩ := p
  rintro _ rfl
  exact g _ rfl

theorem Blocked.guard_iff (d n x) : Blocked d n x ↔
    ∀ j, j<n → Small d (atK (d+1) x j) := by
  constructor
  · exact Blocked.guard
  · intro p j l y q
    have t : Test (d+1) j x := fun i b => (p i (by omega)).step
    exact (p _ l).extend (t.project q)

theorem Blocked.take (h : Blocked d n x) : Blocked d n (takeW (d+1) x) := by
  have v : atK (d+1) x 0=atK (d+1) (takeW (d+1) x) 0 :=
    (clipped _ _ 0).symm
  exact (Blocked.guard_iff _ _ _).mpr
    (fun j b => by rw [←atK_initial v]; exact h.guard _ b)

theorem Blocked.mono (h : Blocked d n x) (l : d≤k) : Blocked k n x :=
  fun j a y p => (h j a y p).widen l

theorem Blocked.initial (h : Blocked d n x) (l : j≤n) : Blocked d j x :=
  fun i b => h i (by omega)

theorem Segment.take (h : Segment d n x) : Segment d n (takeW (d+1) x) := by
  obtain ⟨p,y,f,l⟩ := h
  obtain ⟨_,g⟩ := p.take.runs
  exact ⟨p.take,_,g,l.of_prefix (prefix_route g (cut _ _).1 f)⟩

theorem sample (d n) :
    (∃ x, Segment d n x) ↔ ∃ x, width x≤d+3 ∧ Segment d n x := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(cut _ _).2.1,h.take⟩
  · rintro ⟨x,_,h⟩
    exact ⟨_,h⟩

theorem sample_hit (d n) :
    (∃ x, Blocked d n x ∧ Accept x) ↔ ∃ x, width x≤d+3 ∧ Blocked d n x ∧ Accept x := by
  constructor
  · rintro ⟨x,h,p⟩
    refine ⟨_,(cut _ _).2.1,h.take,?_⟩
    obtain ⟨_,a⟩ := (cut (d+1) x).1
    rw [a] at p
    exact prefix_closed p
  · rintro ⟨x,_,h⟩
    exact ⟨_,h⟩

theorem unknown (g : Through (d+3)) (p : Unknown x) (h : Blocked d n x) :
    ∃ u, width u≤d+3 ∧ Blocked d n u ∧ Accept u := by
  obtain ⟨a,l,_⟩ := cut (d+1) x
  exact ⟨_,l,h.take,short_hit g (fun b => p ⟨_,b⟩) a l⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
