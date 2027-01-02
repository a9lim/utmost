import Decidability.M4N2.Gliders.T19M7.Cycles.TriRide

/-!
# Comparing one arithmetic step with a variable number of trit restarts
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

theorem cpad (w : Word) (k) : Double.c (w++pad k)=Double.c w := by
  induction k with
  | zero => change Double.c (w++[])=_; rw [List.append_nil]
  | succ k ih => rw [pad_succ,←List.append_assoc,c0,ih]

theorem rootSize (n w) : total (Lap.Site n w)=total (After n w)+1 := by
  rw [(measures _ _).1,(measures _ _).2]

theorem index_size (n w) :
    2^(total (After n w)-1) < index n w ∧ index n w < 2^total (After n w) := by
  rw [(measures _ _).2,Nat.add_sub_cancel]
  exact bounds _ _

abbrev Arrow (n m : Nat) := Double.Gives n (4*m)
abbrev Takes (x y : W) := H x (nextW y)

theorem Arrow.le (p : Arrow (index n w) (index j s)) :
    total (After n w) ≤ total (Lap.Site j s) := by
  have a := Double.grows p
  have b := index_size n w
  have c := index_size j s
  rw [rootSize]
  by_cases d : total (After n w) ≤ total (After j s)+1
  · exact d
  · have t := Nat.pow_le_pow_right (by decide : 0<2)
      (show total (After j s)+1 ≤ total (After n w)-1 by omega)
    rw [Nat.pow_succ] at t
    omega

theorem between (h : total (Lap.Site j s) = total (After n w) + k) :
    Arrow (index n w) (index j s) ↔ Ride k (After n w) (Lap.Site j s) := by
  have a := site_iff (w:=Body n (w++extraBits k)) (n:=j) (s:=s++[I]) (by
    rw [(measures _ _).1,(measures _ _).2] at h
    simp only [Body,Form,extraBits,pad,length_put,List.length_append,List.length_cons,List.length_nil] at h ⊢
    omega)
  have f : Double.c (Form j (s++[I])) = 4*index j s := Double.twiceCode _
  have g : Double.c (Body n (w++extraBits k)) = index n w := by
    rw [index,Body,Body,←cpad (put I _ (O :: O :: (w++[I]))) k,Control.put_append]
    simp only [List.cons_append,List.append_assoc,List.nil_append,extraBits]
  rw [f,g] at a
  refine a.trans (Iff.trans ⟨fun d => read_after d ?_,(readBody _ _).join⟩ ride_iff.symm)
  rw [(measures _ _).1,(measures _ _).2] at h ⊢
  simp only [Body,extraBits,pad,length_put,List.length_append,List.length_cons,List.length_nil] at h ⊢
  omega

inductive Route {α : Type} (R : α → α → Prop) : Nat → α → α → Prop where
 | done (u : α) : Route R 0 u u
 | more {u v w : α} {k : Nat} : R u v → Route R k v w → Route R (k+1) u w

section
variable {α : Type} {R : α → α → Prop} {u₁ u₂ u₃ z₁ : α}

theorem Route.zero (r : Route R 0 u₁ u₂) : u₁=u₂ := by cases r; rfl

theorem Route.first (r : Route R (k+1) u₁ u₂) : ∃ v, R u₁ v ∧ Route R k v u₂ := by
  cases r; exact ⟨_,by assumption,by assumption⟩

theorem Route.one (h : R u₁ u₂) : Route R 1 u₁ u₂ := .more h (.done _)

theorem Route.join (p : Route R k u₁ u₂) (r : Route R j u₂ u₃) :
    Route R (k+j) u₁ u₃ := by
  induction p with
  | done => rw [Nat.zero_add]; exact r
  | more d _ ih => rw [Nat.succ_add]; exact .more d (ih r)

theorem Route.split (p : Route R (k+j) u₁ u₂) : ∃ z, Route R k u₁ z ∧ Route R j z u₂ := by
  induction k generalizing u₁ with
  | zero => rw [Nat.zero_add] at p; exact ⟨_,.done _,p⟩
  | succ k ih =>
    rw [Nat.succ_add] at p
    obtain ⟨v,a,b⟩ := p.first
    obtain ⟨z,h,t⟩ := ih b
    exact ⟨_,.more a h,t⟩

def Unique (R : α → α → Prop) := ∀ {a b c}, R a b → R a c → b=c

theorem Route.det (a : Unique R) (p : Route R k u₁ u₂) (q : Route R k u₁ u₃) :
    u₂=u₃ := by
  induction p with
  | done => exact q.zero
  | more d _ ih =>
    obtain ⟨z,b,t⟩ := q.first
    cases a d b
    exact ih t

theorem Route.cancel (a : Unique R) (p : Route R (k+j) u₁ u₂) (q : Route R k u₁ u₃) :
    Route R j u₃ u₂ := by
  obtain ⟨z,b,t⟩ := p.split
  cases Route.det (R:=R) (k:=k) (u₁:=u₁) a b q
  exact t

def Least (R : α → α → Prop) (n : Nat) (u : α) :=
  Route R n u u ∧ ∀ j, j+1<n → ¬Route R (j+1) u u
end

theorem uniqueArrow : Unique Arrow := by
  intro m n j p q
  have := uniqueA p q
  omega

theorem uniqueTakes : Unique Takes := by
  intro x y z p q
  exact Result.nextW.inj (p.unique q)

theorem top (k x y) : Route Takes k x y ↔ Ride k (Call x) (Call y) := by
  induction k generalizing x y with
  | zero =>
    constructor
    · intro p; cases p.zero; exact .plain (.same _)
    · intro p
      cases p with
      | plain t => cases t.no_empty; exact .done _
  | succ k ih =>
    constructor
    · intro p
      obtain ⟨z,t,h⟩ := p.first
      exact .restart (Trace.returned t (by simp) []) ((ih _ _).mp h)
    · intro p
      cases p with
      | restart t h =>
        obtain ⟨v,r,u⟩ := t.sameResult.run_iff.mpr (Suffix.Run.nil _)
        cases u
        exact .more r ((ih _ _).mpr h)

theorem Arrow.image (p : Arrow m k) : Double.Image k := by
  unfold Arrow at p
  exact Double.strip (Double.strip (x:=2*k) ⟨_,(show 4*k=2*(2*k) by omega) ▸ p⟩)

theorem Arrow.source (p : Arrow m k) : Double.E m := by
  rcases Double.casesG p with ⟨i,z,rfl,_⟩ | ⟨i,rfl,_,a⟩ | ⟨i,_,_,rfl,a,_⟩
  · exact .odd i
  · exfalso; omega
  · exact .four a

theorem Route.image (p : Route Arrow (k+1) m n) : Double.Image n := by
  induction k generalizing m with
  | zero =>
    obtain ⟨j,a,b⟩ := p.first
    cases b.zero; exact a.image
  | succ k ih => obtain ⟨_,_,a⟩ := p.first; exact ih a

theorem Route.shaped (p : Route Arrow (k+1) m m) : ∃ n w, m=index n w := by
  obtain ⟨j,a,_⟩ := p.first
  exact Reverse.shaped a.source p.image

theorem fromRide (p : Ride k (After n w) (Lap.Site j s))
    (h : total (Lap.Site j s) + m = total (After n w)+k) :
    Route Arrow (m+1) (index n w) (index j s) := by
  induction m generalizing n w k with
  | zero => exact .one ((between h).mpr p)
  | succ m ih =>
    obtain ⟨u,v,a,b,r,t,l,g⟩ := p.first (Nonzero.mark _) (by omega)
    have d := rootSize u v
    exact .more ((between l).mpr t) (ih g (by omega))

theorem toRide (p : Route Arrow (m+1) (index n w) (index j s)) :
    ∃ k, Ride k (After n w) (Lap.Site j s) ∧
      total (Lap.Site j s)+m=total (After n w)+k := by
  induction m generalizing n w with
  | zero =>
    obtain ⟨t,a,b⟩ := p.first
    cases b.zero
    have := a.le
    have d : total (Lap.Site j s)=total (After n w)+(total (Lap.Site j s)-total (After n w)) := by omega
    exact ⟨_,(between d).mp a,d⟩
  | succ m ih =>
    obtain ⟨i,a,b⟩ := p.first
    obtain ⟨_,d,_⟩ := b.first
    obtain ⟨u,v,rfl⟩ := shaped d.source a.image
    obtain ⟨k,g,l⟩ := ih b
    have := a.le
    have f : total (Lap.Site u v) = total (After n w) + (total (Lap.Site u v)-total (After n w)) := by omega
    have := rootSize u v
    exact ⟨_,((between f).mp a).join (g.before (Hop.marker _ _).trace),by omega⟩

theorem siteLoop (m n w) : Route Arrow (m+1) (index n w) (index n w) ↔
    Ride (m+1) (After n w) (Lap.Site n w) := by
  have := rootSize n w
  constructor
  · intro p
    obtain ⟨k,t,d⟩ := toRide p
    rwa [show m+1=k by omega]
  · intro t
    exact fromRide t (by omega)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse
