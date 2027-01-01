import Decidability.M4N2.Gliders.T24.Anchor

/-!
# Two successive T calls suffice at the blank frontier
-/

namespace Decidability.M4N2.Gliders.T24

open Utmost Exit Op

variable {x y z : Word} {e f g : Exit}

/-- Only use words returned with two pending pairs and a leading
zero to be scanned. The optional S is the last action of a nested T. -/
def Pending := ∀ {x e f g}, Digit (L (O :: x)) e → Digit (T e) f → Digit (T f) g →
    Acc Step g ∧ Acc Step (S g)

theorem atPair (h : Pending) (x : Word) : Acc Step (b (P x)) := by
  constructor
  intro f s
  cases s with
  | fromB _ p q =>
    cases p with
    | pair a b => exact (h a b q).1

theorem atOne (h : Pending) (l : Lead x) : Acc Step (b (I :: x)) := by
  constructor
  intro f s
  cases s with
  | fromB _ p q =>
    cases p with
    | triple a =>
      obtain ⟨_, rfl⟩ := a.onL.lead l
      cases q with
      | nested w t =>
        cases w with
        | pair u v => exact (h u v t).2

theorem anchor_of_pending (h : Pending) : Anchored := by
  intro e he
  cases e with
  | b x =>
    change Anchor x at he
    cases he with
    | pair => exact atPair h _
    | one a => exact atOne h (.inl a)
    | hit => exact atOne h (.inr ⟨_, rfl⟩)
  | d x =>
    constructor
    intro f s
    cases s with
    | fromD _ p =>
      obtain ⟨_, rfl⟩ := p.onL.lead (.inl he)
      exact atPair h _

theorem decided_of_pending (h : Pending) :
    MachineDecidedBy (TM.ofCode 4 2 4119685996)
      (decider (remaining_of_digits (termination_of_anchor (anchor_of_pending h)))) :=
  decided_of_anchor (anchor_of_pending h)

end Decidability.M4N2.Gliders.T24
