import Decidability.M4N2.Narrow.N43.Reduction

/-!
# Four operations on right words

A works at the left blank edge after two leading zeros.
S is the internal scan on the same form of word. F starts it on
an arbitrary word. D handles returns in B after one leading zero.
-/

namespace Decidability.M4N2.Narrow.N43

open Tag

inductive Op where
  | a | s | f | d

open Op

inductive Pass : Op → Word → Word → Prop where
  | aOne {x y z} : Pass f x y → Pass s y z → Pass a (I :: x) z
  | aPair {x y z} : Pass a x y → Pass s y z → Pass a (P x) z
  | sMore {x y} : Pass a x y → Pass s x (O :: y)
  | sEnd {x y} : Pass d x y → Pass s (O :: x) (I :: U y)
  | fOne {x y} : Pass f x y → Pass f (I :: x) (O :: y)
  | fEnd {x} : Pass f (U x) (J x)
  | fPair {x y} : Pass s x y → Pass f (P x) y
  | dEnd {x} : Pass d (I :: x) (I :: x)
  | dPair {x y} : Pass d x y → Pass d (P x) (U y)

inductive Mid : Word → Word → Prop where
  | one {x y} : Pass f x y → Mid (I :: x) y
  | pair {x y} : Pass a x y → Mid (P x) y

def Trace : Word → Tag → Word → Prop
  | x, b, y => ∃ v, x = O :: v ∧ Pass d v y
  | x, c, y => ∃ z, y = P z ∧ Mid x z

theorem Trace.raw {x q y} (g : Trace x q y) : ∃ z, wrap q y = P z ∧ Pass f x z := by
  cases q with
  | b =>
    obtain ⟨v,rfl,t⟩ := g
    cases t with
    | dEnd => exact ⟨_,rfl,.fEnd⟩
    | dPair h => exact ⟨_,rfl,.fPair (.sEnd h)⟩
  | c =>
    obtain ⟨z,rfl,t⟩ := g
    cases t with
    | one h => exact ⟨_,rfl,.fOne h⟩
    | pair h => exact ⟨_,rfl,.fPair (.sMore h)⟩

theorem fPair_inv {x y} (t : Pass f (P x) y) : Pass s x y := by
  cases t with
  | fPair h => exact h

theorem trace {x q y} (g : Eval x q y) : Trace x q y := by
  induction g with
  | hit => exact ⟨_,rfl,.dEnd⟩
  | one _ ih =>
    obtain ⟨z,h,t⟩ := ih.raw
    exact ⟨_,h,.one t⟩
  | pair _ ih =>
    obtain ⟨v,rfl,t⟩ := ih
    exact ⟨_,rfl,.dPair t⟩
  | nested _ _ ih jh =>
    obtain ⟨u,rfl,t⟩ := ih
    obtain ⟨z,h,r⟩ := jh.raw
    refine ⟨_,h,.pair ?_⟩
    cases t with
    | one g => exact .aOne g (fPair_inv r)
    | pair g => exact .aPair g (fPair_inv r)

theorem atPair {x y} (g : Next y (P x)) : ∃ z, y = P z ∧ Pass a x z := by
  obtain ⟨z,h,t⟩ := trace g
  cases t with
  | pair p => exact ⟨_,h,p⟩

def Step (y x : Word) : Prop := Pass a x y

theorem remaining_of_pass (h : ∀ x, Acc Step x) : Remaining := by
  have two : ∀ x, Acc Next (P x) := by
    intro x
    induction h x with
    | intro x _ ih =>
      constructor
      intro y p
      obtain ⟨z,rfl,t⟩ := atPair p
      exact ih z t
  intro x
  constructor
  intro y p
  obtain ⟨z,rfl,_⟩ := trace p
  exact two _

end Decidability.M4N2.Narrow.N43
