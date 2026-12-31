import Decidability.M4N2.Gliders.T24.Reduction

/-!
# Removing all unpaired ones from T24

Count a 1 followed by another 1 or by the end of the word. No
successful scan increases this count. In the case of equality its
entire derivation projects to the prefix before the first unpaired
1. The projected rules below read digits 0 and 1 meaning 0 and 10
respectively. In particular every occurrence of the base rule in
the projection leaves a zero behind.
-/

namespace Decidability.M4N2.Gliders.T24

open Utmost Exit Op

def bad : Word → Nat
  | [] => 0
  | 0 :: w => bad w
  | 1 :: 0 :: w => bad w
  | _ :: w => bad w + 1

def digits : Word → Word
  | 0 :: w => O :: digits w
  | 1 :: 0 :: w => I :: digits w
  | _ => []

def Exit.cost : Exit → Nat
  | b x | d x => bad x

def Op.cost : Op → Nat
  | L x => bad x
  | T e => e.cost

def Exit.front : Exit → Exit
  | b x => b (digits x)
  | d x => d (digits x)

def Op.front : Op → Op
  | L x => L (digits x)
  | T e => T e.front

theorem costS (e : Exit) : (S e).cost = e.cost := by cases e <;> rfl
theorem costV (e : Exit) : (V e).cost = e.cost := by cases e <;> rfl
theorem frontS (e : Exit) : (S e).front = S e.front := by cases e <;> rfl
theorem frontV (e : Exit) : (V e).front = V e.front := by cases e <;> rfl

inductive Digit : Op → Exit → Prop where
  | one {x} : Digit (L (I :: x)) (d (O :: x))
  | pair {x e f} : Digit (L x) e → Digit (T e) f → Digit (L (P x)) f
  | triple {x e} : Digit (L x) e → Digit (L (U x)) (V e)
  | done {x} : Digit (T (d x)) (d (I :: x))
  | nested {x e f} : Digit (L (O :: x)) e → Digit (T e) f → Digit (T (b x)) (S f)

def drift : Exit → Bool
  | b (1 :: 1 :: 1 :: _) | d (1 :: 1 :: _) => true
  | _ => false

inductive Step : Exit → Exit → Prop where
  | fromB {x e f} : drift (b x) = false → Digit (L (O :: x)) e → Digit (T e) f →
      Step f (b x)
  | fromD {x e} : drift (d x) = false → Digit (L x) e → Step (V e) (d x)

def DigitTermination := ∀ e, Acc Step e

theorem project {o e} (h : Eval o e) :
    e.cost ≤ o.cost ∧ (e.cost = o.cost → Digit o.front e.front) := by
  induction h with
  | @one x =>
    match x with
    | [] => exact ⟨by decide, fun h => False.elim (Nat.ne_of_lt (show 0 < 1 by decide) h)⟩
    | i :: x =>
      rcases bit i with rfl | rfl
      · exact ⟨Nat.le_refl _, fun _ => .one⟩
      change bad (I :: x) ≤ bad (I :: x) + 1 ∧
        (bad (I :: x) = bad (I :: x) + 1 → _)
      exact ⟨Nat.le_succ _, fun h => False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) h)⟩
  | done => exact ⟨Nat.le_refl _, fun _ => .done⟩
  | triple _ ih =>
    rw [costV, frontV]
    exact ⟨ih.1, fun h => .triple (ih.2 h)⟩
  | @pair x e f _ _ ih jh =>
    have i : e.cost ≤ bad x := ih.1
    have j : f.cost ≤ e.cost := jh.1
    refine ⟨Nat.le_trans j i, fun h => ?_⟩
    change f.cost = bad x at h
    exact .pair (ih.2 (show e.cost = bad x by omega)) (jh.2 (show f.cost = e.cost by omega))
  | @nested x e f _ _ ih jh =>
    rw [costS, frontS]
    have i : e.cost ≤ bad x := ih.1
    have j : f.cost ≤ e.cost := jh.1
    refine ⟨Nat.le_trans j i, fun h => ?_⟩
    change f.cost = bad x at h
    exact .nested (ih.2 (show e.cost = bad x by omega)) (jh.2 (show f.cost = e.cost by omega))

theorem first {x y} (h : digits x = I :: y) : ∃ t, x = Y t ∧ digits t = y := by
  unfold digits at h
  split at h
  · exact False.elim ((by decide : O ≠ I) (List.cons.inj h).1)
  · exact ⟨_, rfl, (List.cons.inj h).2⟩
  · contradiction

theorem noDrift {e : Exit} (hg : glide e = false) : drift e.front = false := by
  cases e with
  | b x =>
    change drift (b (digits x)) = false
    unfold drift
    split
    · rename_i hq
      obtain ⟨u, rfl, h⟩ := first (b.inj hq)
      obtain ⟨v, rfl, hv⟩ := first h
      obtain ⟨w, rfl, _⟩ := first hv
      exact hg
    · contradiction
    · rfl
  | d x =>
    change drift (d (digits x)) = false
    unfold drift
    split
    · contradiction
    · rename_i hq
      obtain ⟨u, rfl, h⟩ := first (d.inj hq)
      obtain ⟨v, rfl, _⟩ := first h
      exact hg
    · rfl

theorem progress {e f} (h : Next f e) : f.cost < e.cost ∨
    (f.cost = e.cost ∧ Step f.front e.front) := by
  cases h with
  | @fromB x y _ g p q =>
    have hi := project p
    have hj := project q
    have i : y.cost ≤ bad x := hi.1
    have j : f.cost ≤ y.cost := hj.1
    rcases Nat.lt_or_eq_of_le (Nat.le_trans j i) with h | h
    · exact .inl h
    exact .inr ⟨h, .fromB (noDrift g) (hi.2 (show y.cost = bad x by omega))
      (hj.2 (show f.cost = y.cost by omega))⟩
  | fromD g p =>
    rw [costV, frontV]
    have hi := project p
    rcases Nat.lt_or_eq_of_le hi.1 with h | h
    · exact .inl h
    exact .inr ⟨h, .fromD (noDrift g) (hi.2 h)⟩

theorem remaining_of_digits (h : DigitTermination) : Remaining := by
  suffices ∀ n, ∀ e : Exit, e.cost < n → Acc Next e from
    fun e => this _ e (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    suffices ∀ a, Acc Step a → ∀ e : Exit, e.front = a → e.cost < n+1 → Acc Next e from
      fun e => this _ (h _) e rfl
    intro a ha
    induction ha with
    | intro a _ jh =>
      intro e he hn
      subst a
      constructor
      intro f hf
      rcases progress hf with p | ⟨p, q⟩
      · exact ih f (by omega)
      exact jh _ q f rfl (by omega)

theorem decided_of_digits (h : DigitTermination) :
    MachineDecidedBy (TM.ofCode 4 2 4119685996) (decider (remaining_of_digits h)) :=
  decided_of _

end Decidability.M4N2.Gliders.T24
