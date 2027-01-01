import Utmost.Halting
import Utmost.Sweep

/-!
# Orbits: a family of configurations the run keeps returning to

A machine that runs forever often does so by returning, again and again, to one shape of
configuration with a different parameter: a glider moving one block further, a counter one
higher. If `f a` is a running configuration for every `a`, and from every `f a` the run
arrives at `f (s a)` after a positive number of steps, no run from the family halts.

- `not_halted_of_orbit` is the statement about every finite prefix of the run, and
  `not_halts_of_orbit` the statement about halting.
- `not_halted_of_period` is the common case of a fixed period `p`.
- `not_halts_of_orbit'` asks for the return as a `Reaches` and for the two ends to differ,
  which makes the number of steps positive.
-/

namespace Utmost

variable {m n : Nat} [NeZero n]

/-- From a family of running configurations, each of which the run leaves and then arrives at
    the next after a positive number of steps, the run never halts. -/
theorem not_halted_of_orbit {α : Type} {M : TM m n} (f : α → Config m n) (s : α → α)
    (hf : ∀ a, (f a).isHalted = false)
    (next : ∀ a, ∃ k, 0 < k ∧ run M k (f a) = f (s a)) :
    ∀ (k : Nat) (a : α), (run M k (f a)).isHalted = false := by
  intro k
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro a
    obtain ⟨j, pos, hj⟩ := next a
    have h := ih (s a)
    cases e : run M (k + 1) (f a) with
    | running => rfl
    | halted =>
      rw [← hj, ← run_add, show j + k = k + 1 + (j - 1) by omega, run_add, e,
        run_halted] at h
      contradiction

/-- The same with one period `p` for the whole family. -/
theorem not_halted_of_period {α : Type} {M : TM m n} (f : α → Config m n) (s : α → α) (p : Nat)
    (pos : 0 < p) (hf : ∀ a, (f a).isHalted = false) (step : ∀ a, run M p (f a) = f (s a)) :
    ∀ (k : Nat) (a : α), (run M k (f a)).isHalted = false :=
  not_halted_of_orbit f s hf fun a => ⟨p, pos, step a⟩

/-- The same, as a statement about halting. -/
theorem not_halts_of_orbit {α : Type} {M : TM m n} (f : α → Config m n) (s : α → α)
    (hf : ∀ a, (f a).isHalted = false)
    (next : ∀ a, ∃ k, 0 < k ∧ run M k (f a) = f (s a)) (a : α) : ¬ Halts M (f a) := by
  rintro ⟨k, hk⟩
  rw [not_halted_of_orbit f s hf next k a] at hk
  exact Bool.false_ne_true hk

/-- The same with the return given as a `Reaches` to a different configuration. -/
theorem not_halts_of_orbit' {α : Type} {M : TM m n} (f : α → Config m n) (s : α → α)
    (hf : ∀ a, (f a).isHalted = false)
    (next : ∀ a, Reaches M (f a) (f (s a))) (ne : ∀ a, f a ≠ f (s a)) (a : α) :
    ¬ Halts M (f a) := by
  refine not_halts_of_orbit f s hf (fun a => ?_) a
  obtain ⟨k, hk⟩ := next a
  cases k with
  | zero => exact absurd hk (ne a)
  | succ k => exact ⟨k + 1, Nat.succ_pos k, hk⟩

end Utmost
