import Decidability.M4N2.Heavy.H63.Digits

/-!
# Reading a digit through pending passes

A stack describes a predicate on the remaining word. Starting with
accessibility, we can ask about the word with an h prepended (`a`),
or about the result of a single main pass (`f`). Thus `f (a p)`
runs a pass *before* prepending h and testing p. A missing pass is
always a success. Tick and Jump remove i and j at the cost of changing
the stack. Carry does the same for an h with a tail pass pending.
-/

namespace Decidability.M4N2.Heavy.H63.Context

open Letter Mode

inductive Stack where
  | root
  | a (p : Stack)
  | f (p : Stack)

open Stack

def Test : Stack → Digits → Prop
  | root, v => Acc (fun x w => Move main w x) v
  | a p, v => Test p (h :: v)
  | f p, v => ∀ y, Move main v y → Test p y

/-- An even number of h's followed by an i or j. -/
inductive Even : Digits → Prop where
  | left : Even (i :: v)
  | right : Even (j :: v)
  | pair : Even v → Even (h :: h :: v)

variable {v y : Digits} {p q r s t : Stack}

theorem Even.odd (g : Even v) : Move tail (h :: v) y → False := by
  induction g generalizing y with
  | left | right => intro z; cases z
  | pair _ ih => intro z; cases z with | pair m => exact ih m

theorem Even.single (g : Even v) (m : Move main (h :: v) y) :
    ∃ x, Move tail v x ∧ y = i :: h :: x := by
  cases m with
  | one m => exact ⟨_, m, rfl⟩
  | two m => cases g with | pair g => exact False.elim (g.odd m)

theorem Even.double (g : Even v) (m : Move main (h :: h :: v) y) :
    ∃ x, Move tail v x ∧ y = j :: i :: i :: x := by
  cases m with
  | one m => exact False.elim (g.odd m)
  | two m => exact ⟨_, m, rfl⟩

def Tick (p q : Stack) : Prop := ∀ v, Test q v → Test p (i :: v)
def Jump (p q : Stack) : Prop := ∀ v, Test q v → Test p (j :: v)
def Carry (p q : Stack) : Prop :=
  ∀ v, Even v → (∀ y, Move tail v y → Test q y) → Test p (h :: v)

theorem tickRoot : Tick root (a root) := by
  intro v g
  apply Acc.intro
  intro y m
  cases m
  exact g

theorem tickF : Tick (f p) (a p) := by
  intro v g y m
  cases m
  exact g

theorem Carry.tick (c : Carry p q) : Tick (a p) (f q) := by
  intro v g
  apply c _ .left
  intro y m
  cases m with | left m => exact g _ m

theorem jumpRoot : Jump root root := by
  intro v g
  change Acc (fun x w => Move main w x) v at g
  induction g with
  | intro v _ ih =>
    apply Acc.intro
    intro y m
    cases m with | skip m => exact ih _ m

theorem Jump.pass (g : Jump p q) : Jump (f p) (f q) := by
  intro v z y m
  cases m with | skip m => exact g _ (z _ m)

theorem Carry.jump (c : Carry p q) (g : Tick q r) : Jump (a p) (f r) := by
  intro v z
  apply c _ .right
  intro y m
  cases m with | right m => exact g _ (z _ m)

theorem carryRoot : Carry root (a (a root)) := by
  intro v e g
  apply Acc.intro
  intro y m
  obtain ⟨x, b, rfl⟩ := e.single m
  exact tickRoot _ (g _ b)

theorem carryA : Carry (a root) (f (a (a root))) := by
  intro v e g
  apply Acc.intro
  intro y m
  obtain ⟨x, b, rfl⟩ := e.double m
  exact jumpRoot _ (tickRoot _ (carryRoot.tick _ (g _ b)))

theorem Tick.carry (u : Tick p q) : Carry (f p) (a q) := by
  intro v e g y m
  obtain ⟨x, b, rfl⟩ := e.single m
  exact u _ (g _ b)

theorem Jump.carry (u : Jump p q) (b : Tick q r) (c : Tick r s) :
    Carry (a (f p)) s := by
  intro v e g y m
  obtain ⟨x, z, rfl⟩ := e.double m
  exact u _ (b _ (c _ (g _ z)))

theorem Carry.pair (d : Carry p q) (b : Tick q r) (c : Tick r s) (l : Tick s t) :
    Carry (a (a p)) t := by
  intro v e g
  apply d _ (.pair e)
  intro y m
  cases m with | pair z => exact b _ (c _ (l _ (g _ z)))

/-- No pass can consume a word made solely of h's. -/
inductive End : Digits → Prop where
  | nil : End []
  | more : End u → End (h :: u)

theorem End.block (e : End v) {k : Mode} (m : Move k v y) : False := by
  induction m with
  | hit | left | right | skip => cases e
  | one _ ih => cases e with | more e => exact ih e
  | two _ ih | pair _ ih =>
    cases e with | more e => cases e with | more e => exact ih e

theorem End.test (e : End v) (p : Stack) : Test p v := by
  induction p generalizing v with
  | root => exact Acc.intro _ fun _ m => False.elim (e.block m)
  | a p ih => exact ih e.more
  | f p _ => exact fun _ m => False.elim (e.block m)

end Decidability.M4N2.Heavy.H63.Context
