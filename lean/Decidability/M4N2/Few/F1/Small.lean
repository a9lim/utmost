import Decidability.M4N2.Few.F1.Scan

/-!
# The exceptional inputs for #1

Measure by the count of zeros, with a minimum of one, then by
the number of leading ones. The long rule consumes a zero. The
only exception to a strict drop in the first component is when
its suffix has no zeros at all. These long calls reduce to 13
small cases, since e on a run of at least 12 ones always stops.
-/

namespace Decidability.M4N2.Few.F1

open Phase

def zeros : Word → Nat
  | [] => 0
  | i :: w => if i = O then zeros w + 1 else zeros w

def lead : Word → Nat
  | [] => 0
  | i :: w => if i = O then 0 else lead w + 1

def mass (w : Word) : Nat := max 1 (zeros w)

/-- The only positive leading lengths that may fail to decrease
on a tie have mass one and at most four leading ones. -/
def limit (n k : Nat) : Nat :=
  if n = 1 then (if k = 0 then 0 else if k ≤ 4 then max 2 k else k - 1) else k - 1

def Bound (w y : Word) : Prop :=
  mass y < mass w ∨ (mass y = mass w ∧ lead y ≤ limit (mass w) (lead w))

instance (w y) : Decidable (Bound w y) := by unfold Bound; infer_instance

def Safe (w : Word) : Result → Prop
  | none => True
  | some y => Bound w y

def Total (w : Word) : Prop := ∃ r, Scan e (some w) r ∧ Safe w r

abbrev ones (n : Nat) : Word := List.replicate n I

def check (w : Word) (stop : Bool) : Bool :=
  match run 32 e (some w) with
  | none => false
  | some ⟨none, _⟩ => true
  | some ⟨some y, _⟩ => !stop && decide (Bound w y)

theorem check_total {w} (h : check w false = true) : Total w := by
  unfold check at h
  generalize run 32 e (some w) = out at h
  cases out with
  | none => contradiction
  | some out =>
    obtain ⟨r, p⟩ := out
    cases r with
    | none => exact ⟨_, p, trivial⟩
    | some y =>
      have d : decide (Bound w y) = true := h
      exact ⟨_, p, show Bound w y from of_decide_eq_true d⟩

theorem check_stop {w} (h : check w true = true) : Scan e (some w) none := by
  unfold check at h
  generalize run 32 e (some w) = out at h
  cases out with
  | none => contradiction
  | some out =>
    obtain ⟨r, p⟩ := out
    cases r with
    | none => exact p
    | some => contradiction

theorem pure_base : ∀ i : Fin 3, check (ones (i.val + 12)) true = true := by
  decide +kernel

theorem long_base : ∀ i : Fin 13, check (I :: O :: I :: ones i.val) false = true := by
  decide +kernel


theorem three {w} (p : Scan e (some w) none) :
    Scan e (some (I :: I :: I :: w)) none :=
  .short (.next p) .skip

theorem pure_stop (n) (hn : 12 ≤ n) : Scan e (some (ones n)) none := by
  induction n using Nat.strongRecOn with
  | _ n prev =>
    rcases Nat.lt_or_ge n 15 with h | h
    · have p := check_stop (pure_base ⟨n-12, by omega⟩)
      change Scan e (some (ones (n-12+12))) none at p
      rwa [Nat.sub_add_cancel hn] at p
    have p := three (prev (n-3) (by omega) (by omega))
    rw [show n = n-3+3 by omega]
    exact p

theorem long_pure (n) : Total (I :: O :: I :: ones n) := by
  rcases Nat.lt_or_ge n 13 with h | h
  · exact check_total (long_base ⟨n, h⟩)
  cases n with
  | zero => cases h
  | succ k =>
    have p := pure_stop k (by omega)
    exact ⟨none, .long (.next p) .skip .skip, trivial⟩

theorem zeros_eq {w} (h : zeros w = 0) : w = ones w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · have f : zeros w + 1 = 0 := h
      contradiction
    · exact congrArg (I :: ·) (ih h)

end Decidability.M4N2.Few.F1
