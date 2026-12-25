/-!
# Pigeonhole

`n + 1` values below `n` are not all different. Every argument in this
development that a deterministic walk on a finite set must repeat itself goes
through this one statement, in the form of an explicit pair of positions.
-/

namespace Utmost

/-- Among `f 0, …, f n`, all below `n`, two are equal. -/
theorem exists_repeat_nat : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i ≤ n → f i < n) →
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
    intro f h
    exact absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro f h
    by_cases hex : ∃ i, i ≤ n ∧ f i = f (n + 1)
    · obtain ⟨i, hi, he⟩ := hex
      exact ⟨i, n + 1, by omega, Nat.le_refl _, he⟩
    · have hne : ∀ i, i ≤ n → f i ≠ f (n + 1) := fun i hi he => hex ⟨i, hi, he⟩
      have hlast := h (n + 1) (Nat.le_refl _)
      -- Send the value `n` to the last value, which nothing earlier takes.
      have hg : ∀ i, i ≤ n → (if f i = n then f (n + 1) else f i) < n := by
        intro i hi
        have h1 := h i (by omega)
        have h2 := hne i hi
        split <;> omega
      obtain ⟨i, j, hij, hj, he⟩ :=
        ih (fun i => if f i = n then f (n + 1) else f i) hg
      refine ⟨i, j, hij, by omega, ?_⟩
      have h2i := hne i (by omega)
      have h2j := hne j hj
      split at he <;> split at he <;> omega

/-- Among the first `n + 1` values of a sequence in `Fin n`, two are equal. -/
theorem exists_repeat {n : Nat} (f : Nat → Fin n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  obtain ⟨i, j, hij, hj, he⟩ :=
    exists_repeat_nat n (fun i => (f i).val) (fun i _ => (f i).isLt)
  exact ⟨i, j, hij, hj, Fin.ext he⟩

end Utmost
