import Decidability.M4N2.Gliders.M7.Narrow

/-!
# Counting ordinary returns before an odd leading zero count

An odd leading count rules out a further R. Powers of J keep that
parity, so if the last output returns, every intermediate word in
the power has even leading zero count as well.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m i j : Nat} {x y z u v : Word}

def Off (w : Word) : Prop := ∃ k t, w = zeros (2*k+1) (I :: t)

theorem Off.stop (h : Off x) (q : R turn x y) : False := by
  obtain ⟨i,u,rfl⟩ := h
  obtain ⟨k,t,e⟩ := domain q
  have := (zeros_unique e).1
  omega

theorem Off.pass (h : Off x) (q : inner x y) : Off y := by
  cases q with
  | odd => exact ⟨0,_,rfl⟩
  | even p => exact False.elim (h.stop p)

theorem Off.power (h : Off x) (q : Power turn k x y) : Off y := by
  induction q with
  | refl => exact h
  | more p _ ih => exact ih (h.pass p)

theorem off_of_zero (q : R turn (O :: x) y) : Off x := by
  obtain ⟨k,t,e⟩ := domain q
  cases k with
  | zero => cases e
  | succ k => exact ⟨k,t,(List.cons.inj e).2⟩

theorem power_returns (p : Power turn k x y) (q : R turn y z) : ∃ t, R turn x t := by
  cases p with
  | refl => exact ⟨_,q⟩
  | more h s =>
    cases h with
    | even r => exact ⟨_,r⟩
    | odd => exact False.elim ((Off.power ⟨0,_,rfl⟩ s).stop q)

inductive Series : Nat → Word → Word → Prop where
  | nil {x : Word} : Series 0 x x
  | cons {x y z : Word} {k : Nat} : R turn x y → Series k y z → Series (k+1) x z

def Ends (n : Nat) (w : Word) := ∃ t, Series n w t ∧ Off t

theorem Ends.prepend (p : Ends n y) (r : R turn x y) : Ends (n+1) x := by
  obtain ⟨t,h,g⟩ := p
  exact ⟨_,.cons r h,g⟩

theorem Ends.next (p : Ends (n+1) x) (r : R turn x y) : Ends n y := by
  obtain ⟨t,h,g⟩ := p
  cases h with
  | cons f h =>
    obtain rfl := dest r f
    exact ⟨_,h,g⟩

theorem Ends.unique (p : Ends n x) (q : Ends m x) : n = m := by
  obtain ⟨w,h,g⟩ := p
  induction h generalizing m with
  | nil =>
    obtain ⟨_,h,_⟩ := q
    cases h with
    | nil => rfl
    | cons h => exact False.elim (g.stop h)
  | cons f s ih =>
    cases m with
    | zero =>
      obtain ⟨_,h,t⟩ := q
      cases h
      exact False.elim (t.stop f)
    | succ m => exact congrArg Nat.succ (ih (q.next f) g)

theorem Ends.not_glider (p : Ends n (key i x)) : False := by
  induction n generalizing x with
  | zero =>
    obtain ⟨_,h,g⟩ := p
    cases h
    exact g.stop (returns i x)
  | succ n ih => exact ih (p.next (returns _ _))

end Decidability.M4N2.Gliders.M7
