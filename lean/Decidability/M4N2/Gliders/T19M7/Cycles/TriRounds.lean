import Decidability.M4N2.Gliders.T19M7.Cycles.TriRoute

/-!
# Periods on the two sections of T19

At a top call restart the total increases by one. At a spill site
it decreases by one. A closed trajectory meets each kind of event
the same number of times, even for the least period.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

def Linked (n : Nat) (w : Word) (x : W) :=
  ∃ a b, Ride a (Call x) (Lap.Site n w) ∧ Ride b (After n w) (Call x)

theorem plus (d : Ride k (After n w) (Call x)) : 0<k := by
  cases d with
  | plain t => cases t.no_empty
  | restart => omega

theorem Linked.periods (p : Linked n w x) (m) :
    Route Arrow (m+1) (index n w) (index n w) ↔ Route Takes (m+1) x x := by
  obtain ⟨a,b,t,r⟩ := p
  have v := plus r
  have u := rootSize n w
  have g : Route Arrow (a+b) (index n w) (index n w) := by
    rw [show a+b=(a+b-1)+1 by omega,siteLoop]
    rw [show a+b-1+1=b+a by omega]
    exact r.join t
  have h : Route Takes (a+b) x x :=
    (top _ _ _).mpr (t.join (r.before (Hop.marker _ _).trace))
  constructor
  · intro l
    apply Route.cancel (R:=Takes) uniqueTakes _ h
    rw [top,show a+b+(m+1)=a+(m+1)+b by omega]
    have d := (siteLoop _ _ _).mp l
    exact (t.join (d.before (Hop.marker _ _).trace)).join (r.before (Hop.marker _ _).trace)
  · intro l
    apply Route.cancel (R:=Arrow) uniqueArrow _ g
    rw [show a+b+(m+1)=a+b+m+1 by omega,siteLoop]
    rw [show a+b+m+1=b+(m+1)+a by omega]
    exact (r.join ((top _ _ _).mp l)).join t

theorem Linked.least (p : Linked n w x) (m) :
    Least Arrow (m+1) (index n w) ↔ Least Takes (m+1) x := by
  unfold Least
  simp only [p.periods]

theorem fromNumber (p : Route Arrow (m+1) a₁ a₁) :
    ∃ n w x, a₁=index n w ∧ Linked n w x := by
  obtain ⟨n,w,rfl⟩ := p.shaped
  have t := (siteLoop _ _ _).mp p
  cases t with
  | @restart _ x _ _ d h =>
    exact ⟨n,w,x,rfl,m,1,h,.restart d (.plain (.same _))⟩

theorem fromData (p : Route Takes (m+1) x x) :
    ∃ n w, Linked n w x := by
  have t := (top _ _ _).mp p
  obtain ⟨n,w,a,b,_,h,_,r⟩ := t.first trivial (by omega)
  exact ⟨n,w,a,b,h,r⟩

theorem periods (m) : (∃ n, Route Arrow (m+1) n n) ↔ (∃ x, Route Takes (m+1) x x) := by
  constructor
  · rintro ⟨_,p⟩
    obtain ⟨n,w,x,rfl,g⟩ := fromNumber p
    exact ⟨x,(g.periods _).mp p⟩
  · rintro ⟨x,p⟩
    obtain ⟨n,w,g⟩ := fromData p
    exact ⟨_,(g.periods _).mpr p⟩

theorem leastPeriods (m) :
    (∃ n, Least Arrow (m+1) n) ↔ (∃ x, Least Takes (m+1) x) := by
  constructor
  · rintro ⟨_,p⟩
    obtain ⟨n,w,x,rfl,g⟩ := fromNumber p.1
    exact ⟨x,(g.least _).mp p⟩
  · rintro ⟨x,p⟩
    obtain ⟨n,w,g⟩ := fromData p.1
    exact ⟨_,(g.least _).mpr p⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse
