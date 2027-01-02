import Decidability.M4N2.Gliders.T24.Digits

/-!
# Two pending pairs force a pair of adjacent one digits
-/

namespace Decidability.M4N2.Gliders.T24

open Utmost Exit Op

variable {x y z : Word} {e f g : Exit}

/-- Digits 1 and 00 up to the first occurrence of 11. The
suffix after that occurrence is unrestricted. -/
inductive Anchor : Word → Prop where
  | hit {x : Word} : Anchor (I :: I :: x)
  | one {x : Word} : Anchor x → Anchor (I :: x)
  | pair {x : Word} : Anchor x → Anchor (P x)

def Exit.word : Exit → Word
  | d x | b x => x

def Firm (e : Exit) := Anchor e.word

def Lead (x : Word) := Anchor x ∨ ∃ y, x = I :: y
def Wide (x : Word) := Anchor x ∨ ∃ y, x = I :: P (P y)
def Feed (x : Word) := Wide x ∨ ∃ y, x = P y

def First : Exit → Prop
  | d x => Lead x
  | b x => Feed x

def Before (e : Exit) := First e ∨ ∃ x, e = d (P (P x))

def After : Exit → Prop
  | d x => Wide x
  | b x => Anchor x

theorem Firm.first (h : Firm e) : First e := by
  cases e with
  | d => exact .inl h
  | b => exact .inl (.inl h)

theorem Firm.after (h : Firm e) : After e := by
  cases e with
  | d => exact .inl h
  | b => exact h

theorem Firm.single (h : Firm e) : Firm (S e) := by
  cases e with
  | d => exact h
  | b => exact Anchor.pair h

theorem After.single (h : After e) : First (S e) := by
  cases e with
  | d => exact .inl h
  | b => exact .inl (.pair h)

theorem Lead.next (h : Lead x) : Anchor (I :: x) := by
  rcases h with h | ⟨y, rfl⟩
  · exact .one h
  exact .hit

theorem Feed.tail (h : Feed (I :: x)) : Lead x ∨ ∃ y, x = P (P y) := by
  rcases h with (h | ⟨y, h⟩) | ⟨y, h⟩
  · cases h with
    | hit => exact .inl (.inr ⟨_, rfl⟩)
    | one a => exact .inl (.inl a)
  · exact .inr ⟨y, (List.cons.inj h).2⟩
  cases h

theorem Lead.unpair (h : Lead (P x)) : Lead x := by
  rcases h with h | ⟨y, h⟩
  · cases h with | pair a => exact .inl a
  cases h

structure OnL (x : Word) (e : Exit) : Prop where
  lead : Lead x → ∃ y, e = d y
  first : ∀ {y}, x = P y → First e
  firm : ∀ {y}, x = P (P y) → Firm e
  zero : ∀ {y}, x = O :: y → Before e ∧ (Feed y → First e)

structure OnT (e f : Exit) : Prop where
  first : First f
  firm : First e → Firm f
  after : Before e → After f

def Spec : Op → Exit → Prop
  | L x, f => OnL x f
  | T e, f => OnT e f

theorem Digit.spec {o} (h : Digit o f) : Spec o f := by
  induction h with
  | one =>
    refine OnL.mk (fun _ => ⟨_, rfl⟩) ?_ ?_ ?_
    all_goals intro _ h; cases h
  | done =>
    refine OnT.mk (.inr ⟨_, rfl⟩) (fun h => Lead.next h) ?_
    rintro (h | ⟨x, h⟩)
    · exact .inl (Lead.next h)
    cases h
    exact .inr ⟨_, rfl⟩
  | @pair x e f _ ht ih jh =>
    change OnL x e at ih
    change OnT e f at jh
    refine OnL.mk ?_ (fun _ => jh.first) ?_ (fun _ => ⟨.inl jh.first, fun _ => jh.first⟩)
    · intro a
      obtain ⟨_, rfl⟩ := ih.lead a.unpair
      cases ht
      exact ⟨_, rfl⟩
    · intro y h
      exact jh.firm (ih.first (List.cons.inj (List.cons.inj h).2).2)
  | @triple x e _ ih =>
    change OnL x e at ih
    refine OnL.mk ?_ ?_ ?_ ?_
    · rintro (h | ⟨y, h⟩)
      · cases h
      cases h
    · intro y h
      cases h
    · intro y h
      cases h
    intro y h
    cases h
    constructor
    · cases e with
      | d => exact .inl (.inr ⟨_, rfl⟩)
      | b => exact .inr ⟨_, rfl⟩
    intro h
    rcases h.tail with a | ⟨y, rfl⟩
    · obtain ⟨_, rfl⟩ := ih.lead a
      exact .inr ⟨_, rfl⟩
    have a := ih.firm rfl
    cases e with
    | d => exact .inr ⟨_, rfl⟩
    | b => exact .inl (.pair (.pair a))
  | @nested x e f _ _ ih jh =>
    change OnL (O :: x) e at ih
    change OnT e f at jh
    obtain ⟨a, k⟩ := ih.zero rfl
    have t : First (b x) → Firm (S f) := fun h => (jh.firm (k h)).single
    refine OnT.mk (jh.after a).single t ?_
    rintro (h | ⟨_, h⟩)
    · exact (t h).after
    cases h


theorem Digit.onL (h : Digit (L x) e) : OnL x e := h.spec
theorem Digit.onT (h : Digit (T e) f) : OnT e f := h.spec

theorem two (p : Digit (T e) f) (q : Digit (T f) g) : Firm g :=
  q.onT.firm p.onT.first

/-- A successful return from b is anchored, except possibly at
d with a leading 10000. Starting with 00 also rules out this exception. -/
theorem Step.after (s : Step f (b x)) : After f ∧ (Feed x → Firm f) := by
  cases s with
  | fromB _ p q =>
    have h := p.onL.zero rfl
    exact ⟨q.onT.after h.1, fun a => q.onT.firm (h.2 a)⟩

theorem Step.fromPair (s : Step f (d (P (P x)))) : Firm f := by
  cases s with
  | @fromD _ e _ p =>
    have a := p.onL.firm rfl
    cases e with
    | d => exact Anchor.pair a
    | b => exact Anchor.pair (.pair a)

def Anchored := ∀ e, Firm e → Acc Step e

theorem fromV (h : Anchored) (e : Exit) : Acc Step (V e) := by
  cases e with
  | d x =>
    change Acc Step (b (P x))
    exact .intro _ fun _ s => h _ (s.after.2 (.inr ⟨_, rfl⟩))
  | b x =>
    change Acc Step (d (P (P x)))
    exact .intro _ fun _ s => h _ s.fromPair

theorem termination_of_anchor (h : Anchored) : DigitTermination := by
  intro e
  cases e with
  | d =>
    constructor
    intro f s
    cases s
    exact fromV h _
  | b =>
    constructor
    intro f s
    have a := s.after.1
    cases f with
    | b => exact h _ a
    | d =>
      constructor
      intro g r
      cases r
      exact fromV h _

theorem decided_of_anchor (h : Anchored) :
    MachineDecidedBy (TM.ofCode 4 2 4119685996)
      (decider (remaining_of_digits (termination_of_anchor h))) :=
  decided_of_digits (termination_of_anchor h)

end Decidability.M4N2.Gliders.T24
