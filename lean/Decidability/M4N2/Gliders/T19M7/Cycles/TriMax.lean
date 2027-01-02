import Decidability.M4N2.Gliders.T19M7.Cycles.TriRounds

/-!
# Width and bit length on periodic T19 trajectories

A carry belongs to the trit call before it. Every trit call is
followed eventually by a carry. The width can only increase before
the first such carry and can only decrease since the last restart.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

theorem Route.transport {α : Type} {R : α → α → Prop} {u₁ u₂ : α}
    (d : Unique R) (p : Route R m u₁ u₁) (q : Route R k u₁ u₂) :
    Route R m u₂ u₂ := by
  have t := p.join q
  rw [Nat.add_comm] at t
  exact Route.cancel (R:=R) d t q

theorem Ride.toSite (d : Ride k (Call x) (Lap.Site n w)) :
    ∃ y, Route Takes k x y ∧ Trace e (Call y) (Lap.Site n w) := by
  induction k generalizing x with
  | zero =>
    cases d with | plain t => exact ⟨_,.done _,t⟩
  | succ k ih =>
    cases d with
    | restart t r =>
      obtain ⟨y,h,f⟩ := ih r
      obtain ⟨_,g,a⟩ := t.sameResult.run_iff.mpr (Suffix.Run.nil _)
      cases a; exact ⟨_,.more g h,f⟩

theorem Ride.toArrow (p : Ride k (After n w) (Lap.Site j s)) :
    ∃ m, Route Arrow (m+1) (index n w) (index j s) :=
  ⟨total (After n w)+k-total (Lap.Site j s),fromRide p (by have := p.bound; omega)⟩

theorem Linked.numbers (p : Linked n w x) :
    ∃ m, Route Arrow (m+1) (index n w) (index n w) := by
  obtain ⟨_,_,a,b⟩ := p
  exact (b.join a).toArrow

theorem Linked.trits (p : Linked n w x) :
    ∃ m, Route Takes (m+1) x x := by
  obtain ⟨m,a⟩ := p.numbers
  exact ⟨m,(p.periods _).mp a⟩

def BitsBound (l m : Nat) := ∀ j n, Route Arrow j m n → n < 2^l
def WidthBound (l : Nat) (x : W) := ∀ j y, Route Takes j x y → width y ≤ l

theorem of_trits (p : Linked n w x) (h : WidthBound d x) : BitsBound d (index n w) := by
  intro k a t
  obtain ⟨l,r⟩ := p.numbers
  obtain ⟨j,s,rfl⟩ := (Route.transport (R:=Arrow) uniqueArrow r t).shaped
  obtain ⟨u,v,b,f⟩ := p
  have q := r.join t
  rw [Nat.succ_add] at q
  obtain ⟨k',g,_⟩ := toRide q
  obtain ⟨y,z,c⟩ := (b.join (g.before (Hop.marker _ _).trace)).toSite
  have a : total (Lap.Site j s) ≤ width y+1 := decrease c
  rw [rootSize] at a
  exact Nat.lt_of_lt_of_le (index_size j s).2
    (Nat.pow_le_pow_right (by decide : 0<2) (by have := h _ _ z; omega))

theorem of_numbers (p : Linked n w x) (h : BitsBound d (index n w)) : WidthBound d x := by
  intro k y t
  obtain ⟨m,r⟩ := p.trits
  have g := (top _ _ _).mp (Route.transport (R:=Takes) uniqueTakes r t)
  obtain ⟨j,s,a,b,_,l,z,_⟩ := g.first trivial (by omega)
  obtain ⟨u,v,_,f⟩ := p
  obtain ⟨_,q⟩ := ((f.join ((top _ _ _).mp t)).join l).toArrow
  have := h _ _ q
  have := (index_size j s).1
  change total (Lap.Site j s) = width y+1+a at z
  rw [rootSize] at z
  by_cases e : width y ≤ d
  · exact e
  · have := Nat.pow_le_pow_right (by decide : 0<2) (show d ≤ total (After j s)-1 by omega)
    omega

theorem Linked.bounds (p : Linked n w x) (d : Nat) :
    BitsBound d (index n w) ↔ WidthBound d x :=
  ⟨of_numbers p,of_trits p⟩

theorem bounded (m d) :
    (∃ n, Least Arrow (m+1) n ∧ BitsBound d n) ↔
    (∃ x, Least Takes (m+1) x ∧ WidthBound d x) := by
  constructor
  · rintro ⟨_,p,h⟩
    obtain ⟨n,w,x,rfl,g⟩ := fromNumber p.1
    exact ⟨x,(g.least _).mp p,(g.bounds _).mp h⟩
  · rintro ⟨x,p,h⟩
    obtain ⟨n,w,g⟩ := fromData p.1
    exact ⟨_,(g.least _).mpr p,(g.bounds _).mpr h⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse
