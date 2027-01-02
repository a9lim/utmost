import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthPeel

/-!
# Every bounded-depth T19 orbit has a full-word witness

Either a literal cycle occurs or a prefix returns with maximum growth.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}

def Writes (q : Nat) (u s : W) := Route Takes q u (cat u s) ∧ width s=q

theorem Writes.suffix (p : Writes q u s) (r) :
    Route Takes q (cat u r) (cat u (cat s r)) := by
  obtain ⟨k,d,g⟩ := route_lift p.1
  rw [width_cat,p.2] at d
  rw [show k=0 by omega] at g
  rw [←assoc]
  exact g _

def Standard (x) := ∃ n j y, Route Takes n x y ∧
  (Route Takes (j+1) y y ∨ ∃ u s, Pre u y ∧ Writes (j+1) u s)

theorem Standard.before (p : Standard y) (a : Route Takes n x y) : Standard x := by
  obtain ⟨_,_,_,t,g⟩ := p
  exact ⟨_,_,_,a.join t,g⟩

theorem Standard.witness (p : Standard x) : Witness x := by
  obtain ⟨_,_,_,t,g⟩ := p
  rcases g with h|⟨_,_,⟨_,rfl⟩,f⟩
  · exact ⟨_,_,_,_,t,h,.inl rfl⟩
  exact ⟨_,_,_,_,t,f.suffix _,.inr ⟨_,_,_,rfl,rfl,f.2⟩⟩

theorem Writes.emits (p : Writes (q+1) u s) (f : Pre u x) : Standard x :=
  ⟨0,q,x,.done _,.inr ⟨_,_,f,p⟩⟩

theorem mark_advance (f : Route Takes (n+1) u (cat u s)) (p : Mark s) (r) :
    Standard (cat u r) := by
  obtain ⟨k,l,g⟩ := route_lift f
  have t : Writes (n+1) (cat u s) (asc e k s) := by
    refine ⟨g _,?_⟩
    rw [width_cat] at l
    rw [(p.ascended k).2]; omega
  exact (t.emits ⟨_,rfl⟩).before (g r)

theorem advance (f : Route Takes (n+1) u (cat u s)) (p : s≠e) (r) :
    Standard (cat u r) := by
  obtain ⟨k,l,g⟩ := route_lift f
  cases k with
  | zero =>
    rw [width_cat] at l
    exact (show Writes (n+1) u s from ⟨f,by omega⟩).emits ⟨_,rfl⟩
  | succ k =>
    have t : Mark (asc e (k+1) s) := by
      rw [Nat.add_comm k 1,asc_add]
      exact ((moved p).1.ascended k).1
    exact (mark_advance (g s) t _).before (g r)

theorem first (h : r≠e) (n) : (∃ z, asc e (n+1) r=i z) ∨ ∃ z, asc e (n+1) r=t z := by
  induction n with
  | zero =>
    cases r with
    | e => contradiction
    | o | t => exact .inl ⟨_,rfl⟩
    | i => exact .inr ⟨_,rfl⟩
  | succ n ih =>
    rw [asc]
    rcases ih with ⟨_,g⟩|⟨_,g⟩
    · rw [g]; exact .inr ⟨_,rfl⟩
    · rw [g]; exact .inl ⟨_,rfl⟩

theorem on_cycle (p : Route Takes (n+1) u u) (r) : Standard (cat u r) := by
  by_cases a : r=e
  · rw [a,cat_e]
    exact ⟨0,n,u,.done _,.inl p⟩
  obtain ⟨k,d,g⟩ := route_lift p
  rw [show k=n+1 by omega] at g
  apply Standard.before _ (g r)
  have f (x) : Route Takes (n+1+(n+1)) (cat u x) (cat u (asc e (2*(n+1)) x)) := by
    rw [Nat.two_mul,asc_add]
    exact (g x).join (g _)
  have l : width (Block.zeros (n+1) e)=n+1+(n+1) := by
    rw [Budget.width_zero,width]; omega
  rcases first a n with ⟨z,t⟩|⟨z,t⟩
  · rw [t]
    have b := f (i e)
    rw [Block.even_on_i] at b
    have w : Writes (n+1+n+1) (cat u (i e)) (Block.zeros (n+1) e) := by
      rw [Nat.add_assoc]
      exact ⟨by rw [assoc]; exact b,l⟩
    exact w.emits ⟨z,by rw [assoc]; rfl⟩
  · rw [t]
    have b := f (W.t e)
    rw [Block.even_on_t] at b
    have w : Writes (n+1+n+1) (cat u (W.t e)) (Block.zeros (n+1) e) := by
      rw [Nat.add_assoc]
      exact ⟨by rw [assoc]; exact b,l⟩
    exact w.emits ⟨z,by rw [assoc]; rfl⟩

theorem Key.standard (p : Key x) : Standard x := by
  obtain ⟨_,_,_,_,s,h,⟨r,rfl⟩,g⟩ := p
  apply Standard.before _ h
  by_cases a : s=e
  · rw [a,cat_e] at g
    exact on_cycle g _
  exact advance g a _

theorem witness_iff (x) : Witness x ↔ Key x :=
  ⟨Witness.key,fun t => t.standard.witness⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
