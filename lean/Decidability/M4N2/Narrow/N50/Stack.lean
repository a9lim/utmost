import Decidability.M4N2.Narrow.N50.Rules

/-!
# Removing blocks from pending calls on #50

The bases A and B request termination of repeated F and T.
The four stack operations test the result of one call to F, T,
E or Q, where Q(w) = E(0w). The base any is used where a call
stops immediately. Removing a block only has to give a sufficient
test on the remaining input.
-/

namespace Decidability.M4N2.Narrow.N50

open DScan

inductive Stack where
  | any | A | B
  | f (p : Stack)
  | t (p : Stack)
  | e (p : Stack)
  | q (p : Stack)

open Stack

def Test : Stack → Pred
  | any => fun _ => True
  | A => Done I
  | B => Again
  | f p => Run (Test p)
  | t p => fun w => Run (Test p) (I :: w)
  | e p => Aux (Test p)
  | q p => fun w => Aux (Test p) (O :: w)

def cost : Stack → Nat
  | any | B => 0
  | A => 1
  | f p | q p => cost p + 1
  | t p => cost p + 2
  | e p => cost p

def Takes (p s : Stack) (v : Word → Word) : Prop :=
  ∀ w, Test s w → Test p (v w)

def Result (p : Stack) (v : Word → Word) (n : Nat) : Prop :=
  ∃ s, Takes p s v ∧ cost s ≤ n

abbrev z : Word → Word := (O :: ·)
abbrev one : Word → Word := (I :: ·)

/- In addition to 0 and 11, read 011 directly. Reading 0 then
11 with the two separate bounds would cost three units. The
combined operation costs just one, even for nested calls. -/
mutual
  theorem zeroCost (p) : Result p z (cost p + 1) := by
    cases p with
    | any => exact ⟨any, fun _ _ => trivial, by decide⟩
    | A => exact ⟨e B, fun _ h => .next passO (done_pair h), by decide⟩
    | B => exact ⟨B, fun _ h => Again.zero h, by decide⟩
    | f p =>
      obtain ⟨s, a, b⟩ := pairCost p
      exact ⟨s, fun w h => first (a w h), b⟩
    | t p =>
      obtain ⟨s, a, b⟩ := zeroCost p
      exact ⟨t s, fun _ h => skip a h, by simp only [cost]; omega⟩
    | e p => exact ⟨q p, fun _ h => h, Nat.le_refl _⟩
    | q p => exact ⟨f (f p), fun _ h => h, Nat.le_refl _⟩
  termination_by 2 * cost p
  decreasing_by all_goals simp only [cost]; omega

  theorem pairCost (p) : Result p pair (cost p + 2) := by
    cases p with
    | any => exact ⟨any, fun _ _ => trivial, by decide⟩
    | A => exact ⟨e B, fun _ => done_pair, by decide⟩
    | B => exact ⟨A, fun _ h => again_pair h 0, by decide⟩
    | f p =>
      obtain ⟨s, a, b⟩ := blockCost p
      exact ⟨e s, fun _ h => pairRun a h, by simp only [cost]; omega⟩
    | t p =>
      obtain ⟨s, a, b⟩ := blockCost p
      exact ⟨f s, fun _ h => triple a h, by simp only [cost]; omega⟩
    | e p => exact ⟨t p, fun _ h => h, Nat.le_refl _⟩
    | q p => exact ⟨any, fun _ _ => trivial, Nat.zero_le _⟩
  termination_by 2 * cost p
  decreasing_by all_goals simp only [cost]; omega

  theorem blockCost (p) : Result p block (cost p + 1) := by
    cases p with
    | any => exact ⟨any, fun _ _ => trivial, by decide⟩
    | A => exact ⟨B, fun _ => done_block, by decide⟩
    | B => exact ⟨A, fun _ h => again_pair h 1, by decide⟩
    | f p => exact blockPass p
    | t p =>
      obtain ⟨s, a, b⟩ := zeroCost p
      obtain ⟨u, h, c⟩ := blockCost s
      exact ⟨f u, fun _ g => skip a (triple h g), by simp only [cost]; omega⟩
    | e p => exact ⟨any, fun _ _ => trivial, Nat.zero_le _⟩
    | q p =>
      obtain ⟨s, a, b⟩ := blockPass p
      exact ⟨e s, fun _ h => pairRun a h, b⟩
  termination_by 2 * cost p
  decreasing_by all_goals simp only [cost]; omega

  theorem blockPass (p) : Result (f p) block (cost p + 2) := by
    cases p with
    | any => exact ⟨any, fun _ _ => first trivial, by decide⟩
    | A => exact ⟨B, fun _ h => first (four h), by decide⟩
    | B => exact ⟨e B, fun _ h => first (again_pair (done_pair h) 0), by decide⟩
    | f p =>
      obtain ⟨s, a, b⟩ := blockCost p
      exact ⟨t s, fun _ h => first (triple a h), by simp only [cost]; omega⟩
    | t p =>
      obtain ⟨s, a, b⟩ := blockCost p
      obtain ⟨u, h, c⟩ := blockCost s
      exact ⟨e u, fun _ g => first (triple a (pairRun h g)), by simp only [cost]; omega⟩
    | e p =>
      obtain ⟨s, a, b⟩ := blockCost p
      exact ⟨f s, fun _ h => first (triple a h), by simp only [cost]; omega⟩
    | q p => exact ⟨any, fun _ _ => first (p := Test (q p)) trivial, Nat.zero_le _⟩
  termination_by 2 * cost p + 1
  decreasing_by all_goals simp only [cost]; omega
end

end Decidability.M4N2.Narrow.N50
