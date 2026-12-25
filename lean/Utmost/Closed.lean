import Utmost.Decidability

/-!
# The two generic halves of a halting decision

Deciding one machine means splitting its configurations into those that halt
and those that do not, and proving each half.

- `not_halts_of_invariant`: a property that every step preserves and that no
  halted configuration has. Nothing with the property ever halts.
- `halts_of_measure`: a property on which every step lowers a well-founded
  measure. Everything with the property halts.

Neither mentions how the property is described. `Utmost/Mitm.lean` supplies a
finite description for the first half.
-/

namespace Utmost

universe u

/-- A property of configurations that every step preserves and that no halted
    configuration has is never left, so nothing that has it halts. -/
theorem not_halts_of_invariant {m n : Nat} [NeZero n] (M : TM m n)
    (P : Config m n → Prop)
    (hstep : ∀ c, P c → P (step M c))
    (hrun : ∀ c, P c → c.isHalted = false)
    (c : Config m n) (hc : P c) : ¬ Halts M c := by
  have hinv : ∀ (k : Nat) (c : Config m n), P c → P (run M k c) := by
    intro k
    induction k with
    | zero => intro c hc; exact hc
    | succ k ih => intro c hc; exact ih (step M c) (hstep c hc)
  rintro ⟨k, hk⟩
  rw [hrun _ (hinv k c hc)] at hk
  exact Bool.false_ne_true hk

/-- A configuration halts if its successor does. -/
theorem halts_of_step {m n : Nat} [NeZero n] (M : TM m n) (c : Config m n)
    (h : Halts M (step M c)) : Halts M c := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, hk⟩

/-- If every step from a running configuration with property `P` keeps `P` and
    lowers a well-founded measure, then everything with `P` halts. -/
theorem halts_of_measure {m n : Nat} [NeZero n] (M : TM m n) {α : Sort u}
    (lt : α → α → Prop) (wf : WellFounded lt)
    (P : Config m n → Prop) (μ : Config m n → α)
    (hstep : ∀ c, P c → c.isHalted = false → P (step M c) ∧ lt (μ (step M c)) (μ c))
    (c : Config m n) (hc : P c) : Halts M c := by
  have key : ∀ (a : α) (c : Config m n), μ c = a → P c → Halts M c := by
    intro a
    refine wf.induction (C := fun a => ∀ c : Config m n, μ c = a → P c → Halts M c) a ?_
    intro a ih c hμ hc
    cases hh : c.isHalted with
    | true => exact ⟨0, hh⟩
    | false =>
      obtain ⟨hP, hlt⟩ := hstep c hc hh
      exact halts_of_step M c (ih (μ (step M c)) (hμ ▸ hlt) (step M c) rfl hP)
  exact key (μ c) c rfl hc

end Utmost
