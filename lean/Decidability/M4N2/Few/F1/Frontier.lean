import Decidability.M4N2.Few.F1.Total
import Decidability.M4N2.Few.F1.Tape

/-!
# Repeated e scans of #1 at the right frontier

D on a blank with 11w left calls e on w. The residual word has
smaller mass, or fewer leading ones at that mass, except for the
closed zero-prefix case and mass one with 1 to 4 leading ones.
Check the latter by the same small evaluator and pure-run cutoff.
-/

namespace Decidability.M4N2.Few.F1

open Utmost Phase

def Front (w : Word) : Prop := Settles (enter (I :: I :: w) [])

variable {w y : Word} {n : Nat}

theorem Front.prev {v} (h : Scan e (some w) v)
    (p : ∀ y, v = some y → Front y) : Front w := by
  have g : Runs (enter (I :: I :: w) []) e [I] (some w) :=
    ⟨3, by cases w <;> rfl⟩
  have a := (h.sound g).one
  cases v with
  | none => exact a
  | some => exact Rank.reaches_of_reaches a (p _ rfl)

theorem Front.stop (h : Scan e (some w) none) : Front w :=
  Front.prev h (by intro y eq; contradiction)

theorem leftClass (l : Word) : machineClosed.classL l < 16 := by
  obtain ⟨h, _, d, _⟩ :=
    machineClosed.wellFormed_spec 2 (Mitm.wellFormed_of_check machineClosed_check)
  exact machineClosed.classL_lt h d l

theorem Front.zero (w) : Front (O :: w) := by
  let f := machineClosed.dL
  have b : ∀ i : Fin 16, machineClosed.nonhalt (f (f (f i.val 0) 1) 1) 3 0 0 = true :=
    by decide +kernel
  exact ⟨0, b ⟨_, leftClass w⟩⟩

theorem Front.nil : Front [] := ⟨0, by decide +kernel⟩

def test : Nat → Word → Bool
  | 0, _ => false
  | k+1, w =>
    if lead w = 0 then true else
    match run 32 e (some w) with
    | none => false
    | some ⟨none, _⟩ => true
    | some ⟨some y, _⟩ => test k y

theorem lead_zero (h : lead w = 0) : Front w := by
  cases w with
  | nil => exact Front.nil
  | cons i w =>
    rcases bit i with rfl | rfl
    · exact Front.zero _
    · have a : lead w + 1 = 0 := h
      contradiction

theorem test_sound (h : test n w = true) : Front w := by
  induction n generalizing w with
  | zero => contradiction
  | succ k ih =>
    rw [test] at h
    split at h
    · exact lead_zero ‹_›
    generalize run 32 e (some w) = out at h
    cases out with
    | none => contradiction
    | some z =>
      obtain ⟨r, p⟩ := z
      cases r with
      | none => exact Front.stop p
      | some x =>
        apply Front.prev p
        intro y eq
        cases eq
        exact ih h

theorem pure_small : ∀ i : Fin 5, test 8 (ones i.val) = true := by decide +kernel

theorem one_small : ∀ i : Fin 14, test 8 (I :: O :: ones i.val) = true :=
  by decide +kernel

theorem three_small : ∀ i : Fin 14, test 8 (I :: I :: I :: O :: ones i.val) = true :=
  by decide +kernel

theorem four_small : ∀ i : Fin 14, test 8 (I :: I :: I :: I :: O :: ones i.val) = true :=
  by decide +kernel


theorem one_stop (h : 14 ≤ n) : Scan e (some (I :: O :: ones n)) none := by
  match n with
  | 0 | 1 => exfalso; omega
  | k+2 => exact .long (.next (pure_stop k (by omega))) .skip .skip

theorem front_one (n) : Front (I :: O :: ones n) := by
  rcases Nat.lt_or_ge n 14 with h | h
  · exact test_sound (one_small ⟨n,h⟩)
  · exact Front.stop (one_stop h)

theorem low (k n) (h : k ≤ 4) : Front (ones k ++ O :: ones n) := by
  match k with
  | 0 => exact Front.zero _
  | 1 => exact front_one n
  | 2 =>
    apply Front.prev (.short .zero .zero)
    intro y eq
    cases eq
    exact front_one (n+2)
  | 3 =>
    rcases Nat.lt_or_ge n 14 with a | b
    · exact test_sound (three_small ⟨n,a⟩)
    · exact Front.stop (.short (.next .zero) (one_stop (n := n+1) (by omega)))
  | 4 =>
    rcases Nat.lt_or_ge n 14 with a | b
    · exact test_sound (four_small ⟨n,a⟩)
    · exact Front.stop (three (one_stop b))
  | _+5 => exfalso; omega

theorem at_most_one (w) (h : zeros w ≤ 1) :
    w = ones (lead w) ∨ ∃ n, w = ones (lead w) ++ O :: ones n := by
  induction w with
  | nil => exact Or.inl rfl
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · have h' : zeros w + 1 ≤ 1 := h
      exact Or.inr ⟨w.length, congrArg (O :: ·) (zeros_eq (by omega))⟩
    · rcases ih h with p | ⟨n, p⟩
      · exact Or.inl (congrArg (I :: ·) p)
      · exact Or.inr ⟨n, congrArg (I :: ·) p⟩

theorem low_front (a : mass w = 1) (b : lead w ≤ 4) : Front w := by
  have z : zeros w ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_eq a)
  rcases at_most_one w z with p | ⟨k, p⟩
  · rw [p]
    exact test_sound (pure_small ⟨_, Nat.lt_succ_of_le b⟩)
  · rw [p]
    exact low _ _ b

theorem front_step (h : ∀ t, mass t < mass w ∨
    (mass t = mass w ∧ lead t < lead w) → Front t) : Front w := by
  by_cases z : lead w = 0
  · exact lead_zero z
  have lim : limit (mass w) (lead w) < lead w ∨ Front w := by
    unfold limit
    split
    · rename_i eq
      split
      · exact Or.inr (low_front eq ‹_›)
      · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  rcases lim with l | p
  · obtain ⟨r, p, a⟩ := total w
    apply Front.prev p
    intro x g
    subst r
    change Bound w x at a
    apply h
    rcases a with t | ⟨t, k⟩
    · exact Or.inl t
    · exact Or.inr ⟨t, Nat.lt_of_le_of_lt k l⟩
  · exact p

theorem frontier (w) : Front w := by
  generalize he : mass w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    generalize hl : lead w = k
    induction k using Nat.strongRecOn generalizing w with
    | _ k ih =>
      apply front_step
      intro x lt
      rcases lt with a | ⟨a, b⟩
      · exact prev _ (he ▸ a) x rfl
      · exact ih _ (hl ▸ b) x (a.trans he) rfl

end Decidability.M4N2.Few.F1
