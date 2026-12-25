import Utmost.Decidability
import Utmost.Pigeonhole

/-!
# One symbol: every class `(m, 1)` is decidable

With the blank as the only symbol the tape never changes, so the sequence of
states does not depend on it: each state either halts or names its successor.
A machine that has not halted within `m` steps has been in some state twice,
and from the second visit on it repeats what it did after the first.

`decide` follows the states for `m` steps. `decidedBy` is the class theorem,
for every `m` at once.
-/

namespace Utmost
namespace OneSymbol

variable {m : Nat}

/-- The symbol. -/
def sym : Fin 1 := ⟨0, Nat.zero_lt_one⟩

/-- Follow the states for at most `k` steps: is a halting transition taken? -/
def haltsWithin (M : TM m 1) : Nat → Fin m → Bool
  | 0, _ => false
  | k + 1, q =>
    match M.trans q sym with
    | .halt => true
    | .step _ _ q' => haltsWithin M k q'

/-- The decider: `m` steps are enough. -/
def decide (M : TM m 1) (q : Fin m) (_ : Tape 1) : Bool :=
  haltsWithin M m q

/-- The state after one step, with a halting state left where it is. -/
def next (M : TM m 1) (q : Fin m) : Fin m :=
  match M.trans q sym with
  | .halt => q
  | .step _ _ q' => q'

/-- The state after `k` steps. -/
def stateAt (M : TM m 1) : Nat → Fin m → Fin m
  | 0, q => q
  | k + 1, q => stateAt M k (next M q)

/-- The run has halted after `k` steps exactly when the states say so. -/
theorem isHalted_run (M : TM m 1) :
    ∀ (k : Nat) (q : Fin m) (t : Tape 1),
      (run M k (.running q t)).isHalted = haltsWithin M k q := by
  intro k
  induction k with
  | zero => intro q t; rfl
  | succ k ih =>
    intro q t
    have ht : t.head = sym := Fin.ext (by have := t.head.isLt; show t.head.val = 0; omega)
    show (run M k (step M (.running q t))).isHalted = haltsWithin M (k + 1) q
    simp only [step, haltsWithin, ht]
    cases M.trans q sym with
    | halt => rw [run_halted]; rfl
    | step w d q' => exact ih q' _

theorem stateAt_add (M : TM m 1) (j k : Nat) (q : Fin m) :
    stateAt M (j + k) q = stateAt M k (stateAt M j q) := by
  induction j generalizing q with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih => rw [Nat.succ_add]; exact ih (next M q)

theorem haltsWithin_add (M : TM m 1) (j k : Nat) (q : Fin m) :
    haltsWithin M (j + k) q = (haltsWithin M j q || haltsWithin M k (stateAt M j q)) := by
  induction j generalizing q with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [haltsWithin, stateAt, next]
    cases M.trans q sym with
    | halt => rfl
    | step w d q' => exact ih q'

/-- A machine that has not halted within `m` steps never halts. -/
theorem haltsWithin_false (M : TM m 1) (q : Fin m) (h : haltsWithin M m q = false) :
    ∀ k, haltsWithin M k q = false := by
  obtain ⟨i, j, hij, hjm, hrep⟩ := exists_repeat (fun i => stateAt M i q)
  -- The state `x` at step `i` comes back after `p` steps without halting.
  have hj : haltsWithin M j q = false := by
    have := haltsWithin_add M j (m - j) q
    rw [Nat.add_sub_cancel' hjm, h] at this
    exact (Bool.or_eq_false_iff.mp this.symm).1
  have hsplit := haltsWithin_add M i (j - i) q
  rw [Nat.add_sub_cancel' (Nat.le_of_lt hij), hj] at hsplit
  obtain ⟨hi, hp⟩ := Bool.or_eq_false_iff.mp hsplit.symm
  have hloop : stateAt M (j - i) (stateAt M i q) = stateAt M i q := by
    rw [← stateAt_add, Nat.add_sub_cancel' (Nat.le_of_lt hij)]
    exact hrep.symm
  have hx : ∀ k, haltsWithin M k (stateAt M i q) = false := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      by_cases hk : k ≤ j - i
      · have := haltsWithin_add M k (j - i - k) (stateAt M i q)
        rw [Nat.add_sub_cancel' hk, hp] at this
        exact (Bool.or_eq_false_iff.mp this.symm).1
      · have := haltsWithin_add M (j - i) (k - (j - i)) (stateAt M i q)
        rw [Nat.add_sub_cancel' (by omega), hp, hloop, Bool.false_or] at this
        rw [this]
        exact ih _ (by omega)
  intro k
  have h1 := haltsWithin_add M i k q
  rw [hi, hx k, Bool.false_or] at h1
  have h2 := haltsWithin_add M k i q
  rw [Nat.add_comm k i, h1] at h2
  exact (Bool.or_eq_false_iff.mp h2.symm).1

/-- **Every class `(m, 1)` is decidable.** -/
theorem decidedBy : DecidedBy (decide (m := m)) := by
  intro M q t
  constructor
  · intro h
    exact ⟨m, by rw [isHalted_run]; exact h⟩
  · rintro ⟨k, hk⟩
    rw [isHalted_run] at hk
    cases hm : haltsWithin M m q with
    | true => exact hm
    | false =>
      rw [haltsWithin_false M q hm k] at hk
      exact absurd hk Bool.false_ne_true

end OneSymbol
end Utmost
