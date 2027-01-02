import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthKey
import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedBudget

/-!
# Forced deep visits

An unresolved orbit cannot spend long with only short data prefixes.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}

open Stack

def Unknown (x : W) := ¬∃ b, Settled x b
def Deep (x) := Forever x ∧ ¬Key x

theorem Unknown.step (p : Unknown x) : ∃ y, Takes x y := by
  obtain ⟨v,h⟩ := solve x
  cases v with
  | hit => exact (p ⟨_,.yes h⟩).elim
  | exit => exact (p ⟨_,.no h⟩).elim
  | nextW => exact ⟨_,h⟩

theorem Unknown.tail (p : Unknown x) (t : Route Takes n x y) : Unknown y := by
  induction t with
  | done => exact p
  | more d _ ih =>
    refine ih ?_
    rintro ⟨_,g⟩
    exact p ⟨_,.more d g⟩

theorem Unknown.forever (p : Unknown x) : Forever x := by
  intro n
  induction n with
  | zero => exact ⟨_,.done _⟩
  | succ n ih =>
    obtain ⟨_,g⟩ := ih
    obtain ⟨_,t⟩ := (p.tail g).step
    exact ⟨_,g.join (.one t)⟩

theorem trap_key (x) : Key (t x) := by
  have p : Takes (t e) (t e) := .marker _
  have f : Route Takes 1 (t e) (cat (t e) e) := .one p
  exact ⟨0,0,t x,t e,e,.done _,⟨_,rfl⟩,f⟩

theorem Deep.tail (h : Deep x) (t : Route Takes n x y) : Deep y :=
  ⟨h.1.loop t,fun g => h.2 (g.before t)⟩

theorem Deep.unknown (h : Deep x) : Unknown x := by
  rintro ⟨_,g⟩
  induction g with
  | yes f => exact h.1.no (.done f)
  | no f =>
    obtain ⟨_,q⟩ := h.1 1
    obtain ⟨_,t,_⟩ := q.first
    cases t.unique f
  | trap => exact h.2 (trap_key _)
  | more f _ ih => exact ih (h.tail (.one f))

theorem Deep.high (h : Deep x) (d) : ¬Blocked d (capacity (d+1)) x :=
  fun p => h.2 p.upper.key

theorem to_chain (p : Route Takes n x y) : Chain x y n := by
  induction p with
  | done => exact .refl _
  | more d _ ih => exact .step d ih

theorem Test.runs (h : Test k n x) : Run n (takeW k x) := by
  have v : atK k x 0=atK k (takeW k x) 0 :=
    (clipped k x 0).symm
  have g : Test k n (takeW k x) :=
    fun i a => by rw [←atK_initial v]; exact h i a
  exact g.lower.runs

theorem true_hit (p : Settled x true) : Accept x := by
  generalize e : true=b at p
  induction p with
  | yes f => exact .done f
  | no | trap => contradiction
  | more f _ ih => exact .step f (ih e)

theorem short_hit (h : Through k) (p : ¬Settled x false) (f : Pre y x) (l : width y≤k) :
    Accept y := by
  obtain ⟨b,t⟩ := h y l
  cases b with
  | true => exact true_hit t
  | false =>
    obtain ⟨_,rfl⟩ := f
    exact (p (t.extend _)).elim

theorem visit (g : Through (d+3)) (b : Seed.Budget (d+3) n)
    (p : ¬Settled x false) : ¬Blocked d n x := by
  intro h
  obtain ⟨y,c⟩ := h.upper.runs
  obtain ⟨a,l,_⟩ := cut (d+1) x
  obtain ⟨j,f⟩ := (accept_iff _).mp (short_hit g p a l)
  have := (Seed.reach_iff _ _).mp b _ _ l f
  obtain ⟨_,e,q⟩ := (to_chain c).tail f
  have := q.pos
  omega

theorem every_nine (g : Through 50) (b : Seed.Budget 50 9)
    (p : Unknown x) (t : Route Takes j x y) : ¬Blocked 47 9 y :=
  visit g b (fun f => p.tail t ⟨_,f⟩)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
