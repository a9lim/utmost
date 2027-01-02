import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthReg

/-!
# Plain trit words on the T19 orbit

Suffix closure of the obstruction. Once a marker is appended, even
one nontrivial insertion anywhere in an infinite orbit suffices.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}
open Glyph
variable {f g h b₀ l₀ : Text}

theorem Small.restrict (h : Small d x) (t : Pre u x) (p : Pass u) : Small d u := by
  obtain ⟨a,b,c,l,r⟩ := h
  by_cases g : width a≤width u
  · exact ⟨_,_,c.pair t g,l,r⟩
  obtain ⟨_,v⟩ := p
  exact ⟨_,_,Pre.self _,by omega,v⟩

theorem Blocked.restrict (h : Blocked d n x) (t : Pre u x) (p : Run n u) :
    Blocked d n u := by
  obtain ⟨_,a⟩ := p
  intro j l y g
  obtain ⟨v,q⟩ := h.runs
  obtain ⟨z,r⟩ := whole q (Nat.le_of_lt l)
  exact (h _ l _ r).restrict (prefix_route g t r) (short a l g).step

theorem Run.extend (h : Run n u) (t : Pre u x) : Run n x := by
  obtain ⟨v,p⟩ := h
  obtain ⟨z,rfl⟩ := t
  obtain ⟨_,_,q⟩ := route_lift p
  exact ⟨_,q z⟩

theorem Deep.extend (h : Deep u) (t : Pre u x) : Deep x := by
  refine ⟨fun n => (h.1 n).extend t,?_⟩
  intro k
  obtain ⟨d,f⟩ := k.depth
  exact h.2 ((key_iff u).mpr ⟨d,fun n => (f n).restrict t (h.1 _)⟩)

def Plain (x : W) (f : Text) := ∃ n y, Route Takes n x y ∧ f=raw y

def Full (x) := ∀ n y, Route Takes n x y → width y=width x+n

theorem marked_full (p : Forever x) (h : Mark z) : Full (cat x z) := by
  intro n y t
  obtain ⟨u,a⟩ := p n
  obtain ⟨k,d,b⟩ := route_lift a
  rw [Route.det (R:=Takes) uniqueTakes t (b z),width_cat,width_cat,(h.ascended k).2]
  omega

theorem full_in (p : Full x) (h : Plain x f) : Language x (f++[sep]) := by
  obtain ⟨_,_,q,rfl⟩ := h
  exact ⟨_,_,0,q,(p _ _ q).symm,rfl⟩

theorem full_key (p : Full x) (h : PairIn (Plain x)) : Key x := by
  obtain ⟨_,_,a,b,c⟩ := h
  exact (padded_witness ⟨_,_,full_in p a,full_in p b,c.append _⟩).key

def Sparse (x) := ∃ n, ∀ f, Plain x f → n<f.length → PairIn (Plain x)

theorem sparse (p : Reg (Plain x)) : Sparse x := p.pair

theorem Full.find (p : Full x) (g : Forever x) (s : Sparse x) : Key x := by
  obtain ⟨n,t⟩ := s
  obtain ⟨y,d⟩ := g (3*n+1)
  have := p _ _ d
  have := bound_raw y
  exact full_key p (t _ ⟨_,_,d,rfl⟩ (by omega))

theorem Deep.immune (p : Deep x) (h : Mark z) {L : Text → Prop}
    (l : Reg L) (b : ∀ f, L f → Plain (cat x z) f) : ∃ n, ∀ f, L f → f.length ≤ n := by
  obtain ⟨n,t⟩ := l.pair
  refine ⟨n,fun f a => Nat.le_of_not_gt fun d => ?_⟩
  exact (p.extend ⟨_,rfl⟩).2 (full_key (marked_full p.1 h) ((t _ a d).map b))

theorem Full.finish (p : Full x) (t : Sparse x) : Finishes x := by
  obtain ⟨n,h⟩ := t
  cases a : test x (3*n+1) with
  | some b => exact ⟨_,_,a⟩
  | none =>
    obtain ⟨y,d⟩ := ((absent _ _).mp a).1
    have := p _ _ d
    have := bound_raw y
    exact (full_key p (h _ ⟨_,_,d,rfl⟩ (by omega))).finishes

theorem marked_find (p : Run n x) (h : Mark z)
    (d : ∀ f, Plain (cat x z) f → m<f.length → PairIn (Plain (cat x z)))
    (l : 3*m<n) : PairIn (Plain (cat x z)) := by
  obtain ⟨u,a⟩ := p
  obtain ⟨k,c,b⟩ := route_lift a
  apply d _ ⟨_,_,b z,rfl⟩
  have t := bound_raw (cat u (asc e k z))
  rw [width_cat,(h.ascended k).2] at t
  omega

theorem sparse_mark (h : Mark z) (s : Sparse (cat x z)) : Finishes x := by
  obtain ⟨m,d⟩ := s
  cases a : test x (3*m+1) with
  | some b => exact ⟨_,_,a⟩
  | none =>
    obtain ⟨_,_,⟨j,u,e₁,rfl⟩,⟨l,v,e₂,rfl⟩,p⟩ :=
      marked_find ((absent _ _).mp a).1 h d (Nat.lt_succ_self _)
    cases b : test x (j+l) with
    | some c => exact ⟨_,_,b⟩
    | none =>
      obtain ⟨w,r⟩ := ((absent _ _).mp b).1
      have g : ∀ i y, i≤j+l → Route Takes i (cat x z) y → width y=width (cat x z)+i := by
        intro i y t q₁
        obtain ⟨_,c⟩ := whole r t
        obtain ⟨k,h₁,f⟩ := route_lift c
        rw [Route.det (R:=Takes) uniqueTakes q₁ (f z),width_cat,width_cat,(h.ascended k).2]
        omega
      have t₁ : Language (cat x z) (raw u++[sep]) :=
        ⟨j,u,0,e₁,(g j u (by omega) e₁).symm,rfl⟩
      have t₂ : Language (cat x z) (raw v++[sep]) :=
        ⟨l,v,0,e₂,(g l v (by omega) e₂).symm,rfl⟩
      obtain ⟨d₀,f⟩ := (padded_witness ⟨_,_,t₁,t₂,p.append _⟩).key.depth
      cases c : test x (capacity (d₀+1)) with
      | some v => exact ⟨_,_,c⟩
      | none =>
        have r₁ := ((absent _ _).mp c).1
        exact ((f _).restrict ⟨_,rfl⟩ r₁).upper.key.finishes

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
