import Decidability.M4N2.Heavy.H63.Atoms

/-!
# Termination of the three-letter process

The weight of a stack counts 3 for each a and 1 for each f
after a zero-cost prefix. Tick adds at most 2, Jump and Carry
at most 4. The phase offsets make every intermediate call
decrease even when we apply Tick three times in succession.
-/

namespace Decidability.M4N2.Heavy.H63.Context

open Stack Letter

mutual
  theorem tickCost {p n} (g : Cost p n) : ∃ q, Tick p q ∧ Cost q (n+2) := by
    cases g with
    | base z => exact (z.results _).1
    | add z =>
      obtain ⟨_, c, b⟩ := carryCost z
      exact ⟨_, c.tick, b.pass⟩
    | pass z => exact ⟨_, tickF, z.add⟩
  termination_by 2*n
  decreasing_by omega

  theorem jumpCost {p n} (g : Cost p n) : ∃ q, Jump p q ∧ Cost q (n+4) := by
    cases g with
    | base z => exact (z.results _).2.2.1
    | add z =>
      obtain ⟨_, c, b⟩ := carryCost z
      obtain ⟨_, t, d⟩ := tickCost b
      exact ⟨_, c.jump t, d.pass⟩
    | pass z =>
      obtain ⟨_, j, b⟩ := jumpCost z
      exact ⟨_, j.pass, b.pass⟩
  termination_by 2*n+4
  decreasing_by all_goals omega

  theorem carryCost {p n} (g : Cost p n) : ∃ q, Carry p q ∧ Cost q (n+4) := by
    cases g with
    | base z => exact (z.results _).2.1
    | pass z =>
      obtain ⟨_, t, b⟩ := tickCost z
      exact ⟨_, t.carry, b.add⟩
    | add z =>
      cases z with
      | base u => exact (u.results _).2.2.2
      | pass u =>
        obtain ⟨_, j, b⟩ := jumpCost u
        obtain ⟨_, t, d⟩ := tickCost b
        obtain ⟨_, t', e⟩ := tickCost d
        exact ⟨_, j.carry t t', e⟩
      | add u =>
        obtain ⟨_, c, b⟩ := carryCost u
        obtain ⟨_, t, d⟩ := tickCost b
        obtain ⟨_, t', e⟩ := tickCost d
        obtain ⟨_, t'', z⟩ := tickCost e
        exact ⟨_, c.pair t t' t'', z⟩
  termination_by 2*n+5
  decreasing_by all_goals omega
end

/-- All stacks can now be handled by induction on the word. -/
theorem total (v : Digits) {p n} (g : Cost p n) : Test p v := by
  induction v generalizing p n with
  | nil => exact End.nil.test p
  | cons l v ih =>
    cases l with
    | h => exact ih g.add
    | i =>
      obtain ⟨_, t, b⟩ := tickCost g
      exact t _ (ih b)
    | j =>
      obtain ⟨_, j, b⟩ := jumpCost g
      exact j _ (ih b)

theorem termination : DigitTermination := fun v => total v (p := root) (n := 0) (.base .nil)

end Decidability.M4N2.Heavy.H63.Context
