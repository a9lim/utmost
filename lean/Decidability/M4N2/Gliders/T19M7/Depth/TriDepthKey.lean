import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthFinite

/-!
# Finite prefix returns are exact for bounded depth

A certificate may reuse a proper prefix of a later word.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}

theorem size (p : Route Takes n x y) : width y≤width x+n := by
  induction p with
  | done => exact Nat.le_refl _
  | more d _ ih =>
    have t := d.fits
    simp only [Fits] at t
    omega

theorem prefix_route (p : Route Takes n u v) (a : Pre u x) (q : Route Takes n x y) :
    Pre v y := by
  obtain ⟨r,rfl⟩ := a
  obtain ⟨_,_,f⟩ := route_lift p
  exact ⟨_,Route.det (R:=Takes) uniqueTakes q (f r)⟩

theorem short (p : Route Takes n x y) (l : j<n) (g : Route Takes j x u) :
    Small (width x+j) u := by
  have t := p
  rw [show n=j+(n-j-1+1) by omega] at t
  obtain ⟨_,a,_⟩ := (Route.cancel (R:=Takes) uniqueTakes t g).first
  exact ⟨_,_,Pre.self _,size g,a⟩

theorem whole (p : Route Takes n x y) (l : j≤n) : Run j x := by
  rw [show n=j+(n-j) by omega] at p
  obtain ⟨_,f,_⟩ := p.split
  exact ⟨_,f⟩

theorem prefix_repeat (p : Route Takes q u (cat u s)) (d : 0<q) (a : Pre u x) :
    Thin (width u+q) x := by
  suffices ∀ j y z, Pre u y → Route Takes j y z → Small (width u+q) z from
    fun _ j _ z t => this j _ _ a t
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro y z h t
    by_cases b : j<q
    · obtain ⟨w,g⟩ := whole p (Nat.le_of_lt b)
      exact ((short p b g).widen (by omega)).extend (prefix_route g h t)
    rw [show j=q+(j-q) by omega] at t
    obtain ⟨v,f,g⟩ := t.split
    exact ih (j-q) (by omega) v z
      ((show Pre u (cat u s) from ⟨_,rfl⟩).thenPre (prefix_route p h f)) g

theorem Thin.before (h : Thin d y) (p : Route Takes n x y) :
    Thin (max d (width x+n)) x := by
  intro l j a z g
  by_cases b : j<n
  · exact (short p b g).widen (by omega)
  rw [show j=n+(j-n) by omega] at g
  exact (h (j-n+1) _ (by omega) z (g.cancel uniqueTakes p)).widen (by omega)

theorem Thin.after (h : Thin d x) (p : Route Takes n x y) : Thin d y := by
  intro l j a z g
  exact h (n+l) (n+j) (by omega) z (p.join g)

theorem Key.depth (p : Key x) : ∃ d, Thin d x := by
  obtain ⟨_,_,_,_,_,h,t,g⟩ := p
  exact ⟨_,(prefix_repeat g (by omega) t).before h⟩

theorem Thin.key (h : Thin d x) : Key x := (h (capacity (d+1))).upper.key

theorem key_iff (x) : Key x ↔ ∃ d, Thin d x :=
  ⟨Key.depth,fun ⟨_,h⟩ => h.key⟩

theorem finite_iff (x) : Key x ↔ ∃ k, Test k (capacity k) x :=
  ⟨fun p => by obtain ⟨d,h⟩ := p.depth; exact ⟨d+1,(h _).upper⟩,
   fun ⟨_,h⟩ => h.key⟩

theorem Key.forever (p : Key x) : Forever x := by
  obtain ⟨_,h⟩ := p.depth
  exact h.forever

theorem Key.no (p : Key x) : ¬Accept x := p.forever.no

theorem Key.extend (p : Key x) (a : Pre x y) : Key y := by
  obtain ⟨n,j,v,u,s,r,g,h⟩ := p
  obtain ⟨b,rfl⟩ := a
  obtain ⟨_,_,f⟩ := route_lift r
  exact ⟨n,j,_,_,_,f b,g.thenPre ⟨_,rfl⟩,h⟩

theorem Key.tail (p : Key x) (a : Route Takes n x y) : Key y := by
  obtain ⟨_,h⟩ := p.depth
  exact (h.after a).key

theorem Key.before (p : Key y) (a : Route Takes n x y) : Key x := by
  obtain ⟨_,h⟩ := p.depth
  exact (h.before a).key

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
