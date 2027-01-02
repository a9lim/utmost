import Decidability.M4N2.CDScan.Plain.Insert

/-!
# Two possible counts at the end of a run of down steps
-/

namespace Decidability.M4N2.CDScan.Plain

open Decidability.M4N2.CDScan Variant Utmost

open Kind

def Stop (n : Nat) (x y : Word) : Prop := ∃ t, Runs up n x t ∧ Down t y
def Follow (a : Nat) (x y : Word) : Prop := ∃ z, Runs down a x z ∧ Up z y
def Via (n : Nat) (x y : Word) : Prop := ∃ z, Stop n x z ∧ Insert z y

variable {x y z : Word} {n a : Nat}

theorem Stop.cons (p : Up x y) (q : Stop n y z) : Stop (n+1) x z := by
  obtain ⟨_,r,h⟩ := q
  exact ⟨_,.cons p r,h⟩

theorem Stop.front (p : Stop (n+1) x y) : ∃ t, Up x t ∧ Stop n t y := by
  obtain ⟨_,r,h⟩ := p
  cases r with
  | cons g u => exact ⟨_,g,_,u,h⟩

theorem via_front : Via (n+1) x y ↔ ∃ z, Up x z ∧ Via n z y := by
  constructor
  · rintro ⟨_,s,i⟩
    obtain ⟨_,u,f⟩ := s.front
    exact ⟨_,u,_,f,i⟩
  rintro ⟨_,u,_,s,i⟩
  exact ⟨_,s.cons u,i⟩

theorem follow_iff :
    Follow a (P x) y ↔ Stop (2*a+1) x y ∨
      ∃ n, a = n+1 ∧ Via (2*n) x y := by
  constructor
  · rintro ⟨w,d,u⟩
    cases a with
    | zero =>
      cases d
      obtain ⟨_,f,g⟩ := up_pair u
      exact Or.inl ⟨_,.cons f .nil,g⟩
    | succ a =>
      obtain ⟨_,f,g⟩ := tail_iff.mp d
      cases g with
      | wrap g h => exact Or.inr ⟨a,rfl,_,⟨_,f,g⟩,(insert_iff g.frame h).mpr u⟩
      | twice h k =>
        obtain ⟨_,r,s⟩ := up_pair u
        exact Or.inl ⟨_,((f.last h).last k).last r,s⟩
  · rintro (s | ⟨n,rfl,v,⟨t,f,g⟩,i⟩)
    · obtain ⟨_,r,h⟩ := s
      obtain ⟨_,t,u⟩ := r.pop
      exact ⟨_,double_iff.mpr t,.next u h⟩
    · obtain ⟨_,h⟩ := g.even.2.flip
      exact ⟨_,tail_iff.mpr ⟨_,f,.wrap g h⟩,insert_up i h⟩

theorem paired_iff : Runs up 2 (block a x) y ↔ ∃ z, Up (I :: I :: x) z ∧ Follow a z y := by
  constructor
  · intro p
    cases p with
    | cons h t =>
      cases t with
      | cons g r =>
        cases r
        obtain ⟨_,f,d⟩ := pairs_iff.mp h
        exact ⟨_,f,_,d,g⟩
  · rintro ⟨_,g,_,f,h⟩
    exact .cons (pairs_iff.mpr ⟨_,g,f⟩) (.cons h .nil)

theorem direct_iff (e : Even x) :
    Runs up 2 (block a x) y ↔ Stop (2*a+2) x y ∨
      ∃ n, a = n+1 ∧ Via (2*n+1) x y := by
  rw [paired_iff]
  constructor
  · rintro ⟨_,p,g⟩
    rcases up_ones_cases p with ⟨_,u,rfl⟩ | ⟨_,_,rfl,h,_⟩
    · rcases follow_iff.mp g with f | ⟨n,rfl,h⟩
      · exact Or.inl (f.cons u)
      exact Or.inr ⟨n,rfl,via_front.mpr ⟨_,u,h⟩⟩
    exact False.elim (h.even.1.disjoint e)
  · rintro (s | ⟨n,rfl,h⟩)
    · obtain ⟨_,u,f⟩ := Stop.front (n := 2*a+1) s
      exact ⟨_,up_ones u,follow_iff.mpr (.inl f)⟩
    obtain ⟨_,u,f⟩ := via_front.mp h
    exact ⟨_,up_ones u,follow_iff.mpr (.inr ⟨_,rfl,f⟩)⟩

end Decidability.M4N2.CDScan.Plain
