import Decidability.M4N2.Gliders.T19M7.Programs.TriBufferJump

/-!
# One unary family suffices, with a precise two-event test

Odd loss at least three, with the suffix 0 followed by k ones,
tests survival of positive execution through 2k+2 units of growth.
The tests through k are required, not just the final one.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}
variable {f₀ g₀ : Engine.Pair} {l₀ : Nat}

def Deep (f : Engine.Pair) (k : Nat) :=
  ∃ j s, Record (load f k) (2*j+3) s

def Beyond (f : Engine.Pair) (m : Nat) := ∀ j, Done f j → m<j

theorem deep_first (p : Record f (k+1) s) :
    Deep f 0 ↔ Active (site k s) := by
  constructor
  · rintro ⟨j,w,g⟩; exact ⟨j,w,p.after.mp g⟩
  · rintro ⟨j,w,g⟩; exact ⟨j,w,p.after.mpr g⟩

theorem deep_next (p : Record f (k+1) s) (n) :
    Deep f (n+1) ↔ Deep (site k s) n := by
  constructor
  · rintro ⟨j,w,g⟩; exact ⟨j,w,(p.same n).mp g⟩
  · rintro ⟨j,w,g⟩; exact ⟨j,w,(p.same n).mpr g⟩

theorem Deep.no_data (p : Deep f n) (a : Trace e f (go v,[])) : False := by
  obtain ⟨_,_,u,_⟩ := p
  obtain ⟨_,_,t⟩ := a.lift
  have b := t e (pad n)
  have := End.join u b (.empty _) (.data _)
  cases this

theorem Deep.no_hit (p : Deep f n) (a : Trace e f (go hit,w)) : False := by
  obtain ⟨_,_,u,_⟩ := p
  obtain ⟨_,_,t⟩ := a.lift
  have b := t e (pad n)
  have := End.join u b (.empty _) (.hit _)
  cases this

theorem Deep.prior (p : Deep f 0) : ∃ k s, Record f (k+1) s := by
  obtain ⟨_,t,h⟩ := negative f
  cases h with
  | data => exact (p.no_data t).elim
  | hit => exact (p.no_hit t).elim
  | empty s =>
    obtain ⟨k,d,_⟩ := t.lift
    cases k with
    | zero =>
      have a : Record f 0 s := ⟨t,d⟩
      obtain ⟨_,_,t',b⟩ := p
      have := (at_end t' (.empty _)).mp a.zero.at_cost
      exfalso; omega
    | succ k => exact ⟨k,s,t,d⟩

theorem beyond_next (p : Record f (k+1) s) : Beyond f (n+1) ↔ Beyond (site k s) n := by
  constructor
  · intro a j d
    have := a (j+1) ((jump_cost p).mpr ⟨_,rfl,d⟩)
    omega
  · intro a j d
    obtain ⟨l,rfl,t⟩ := (jump_cost p).mp d
    exact Nat.succ_lt_succ (a l t)

theorem active (f) : Active f ↔ Beyond f 1 := by
  constructor
  · exact fun p _ h => twice p h
  · intro h
    rcases first_split f with p|p|p
    · have := h 0 p; exfalso; omega
    · have := h 1 p; exfalso; omega
    exact p

theorem deep_iff (f) : Deep f 0 ↔ Beyond f 2 := by
  constructor
  · intro p
    obtain ⟨k,s,t⟩ := p.prior
    exact (beyond_next t).mpr ((active _).mp ((deep_first t).mp p))
  · intro p
    obtain ⟨k,s,t⟩ := (active _).mpr (show Beyond f 1 from
      fun l b => Nat.lt_trans (by decide) (p l b))
    exact (deep_first t).mpr ((active _).mpr ((beyond_next t).mp p))

theorem Beyond.less (p : Beyond f n) (l : k≤n) : Beyond f k :=
  fun i q => Nat.lt_of_le_of_lt l (p i q)

theorem Beyond.start (p : Beyond f n) (l : 1≤n) : ∃ k s, Record f (k+1) s := by
  obtain ⟨k,s,t⟩ := (active _).mpr (p.less l)
  exact ⟨_,_,t⟩

theorem Beyond.scan (n) : Beyond f (n+2) → Deep f n := by
  induction n generalizing f with
  | zero => exact (deep_iff f).mpr
  | succ n ih =>
    intro h
    obtain ⟨_,_,p⟩ := h.start (by omega)
    exact (deep_next p _).mpr (ih ((beyond_next p).mp h))

theorem all_through (f m) :
    (∀ k, k≤m → Deep f (2*k)) ↔ Beyond f (2*m+2) := by
  constructor
  · intro p
    induction m generalizing f with
    | zero => exact (deep_iff _).mp (p 0 (Nat.le_refl 0))
    | succ m ih =>
      have a := (deep_iff _).mp (p 0 (Nat.zero_le _))
      obtain ⟨_,_,t⟩ := a.start (by decide)
      obtain ⟨_,_,g⟩ := ((beyond_next t).mp a).start (by decide)
      rw [Nat.mul_succ,beyond_next t,beyond_next g]
      apply ih
      intro k l
      have b := p (k+1) (by omega)
      rwa [Nat.mul_succ,deep_next t,deep_next g] at b
  · intro h k l
    exact Beyond.scan _ (h.less (by omega))

theorem single_family (f) : Blank f ↔ ∀ m, Deep f (2*m) := by
  constructor
  · intro h m
    apply Beyond.scan
    rintro j ⟨_,t,a,_⟩
    obtain ⟨_,p⟩ := Ends.result ⟨_,t,a⟩
    exact (h _ p).elim
  · intro p v g
    obtain ⟨r,t,e⟩ := ends g
    have d : Done f (total r-total f) :=
      ⟨_,t,e,by have := t.mono; omega⟩
    have := (all_through f (total r)).mp (fun k _ => p k) _ d
    omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer
