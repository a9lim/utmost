import Utmost.HeavyReturn

/-!
# An excursion that keeps within a depth comes back

`Heavy/Wall.lean` (`hret_of_exc`) needs, for every state a right move enters and every tape, that
the run reaches a halting instruction or a cell left of its start. When the machine also has a
step potential heavy at the right (`StepPotential.Valid C M.reflect`, here a potential on the
frontier side, the side the excursions go to), that liveness claim follows from a safety claim:
the excursion stays at cells `≤ z` for some `z` until it halts or comes back
(`exc_of_depth`). The potential caps the steps a run takes at cells `≥ P` while it stays at cells
`≤ z` (`HeavyReturn.stops_right`, with `P` the start cell), and an excursion takes all of its
steps there until it comes back.

So a hole of this shape (#21, #29: `decidability/targets/4x2-steppot.md` §9) is decided once its
excursions are shown to stay within a bounded depth, which is a statement about where the head
goes, with no claim that the run ends in it.

The theorems use `propext` and `Quot.sound` at most.
-/

namespace Decidability.M4N2.Heavy.Depth

open Utmost

variable {m n : Nat}

/-- **A bounded excursion ends.** With a step potential heavy at the right: a run from `c` that,
    while it neither halts nor steps left of its start, stays at cells `≤ z`, reaches a halting
    instruction or a cell left of its start. -/
theorem exc_of_depth {C : StepPotential.Cert m n} {M : TM m n}
    (hC : StepPotential.Valid C M.reflect) (c : PConf m n) (z : Int)
    (hd : ∀ s, (∀ j, j ≤ s → ¬ PConf.halting M (PConf.iter M j c) ∧
        c.p ≤ (PConf.iter M j c).p) → (PConf.iter M s c).p ≤ z) :
    ∃ k, PConf.halting M (PConf.iter M k c) ∨ (PConf.iter M k c).p < c.p :=
  HeavyReturn.stops_right hC (c := c) (z := z) (P := c.p)
    (fun k => PConf.halting M (PConf.iter M k c) ∨ (PConf.iter M k c).p < c.p)
    (fun i hi => ⟨i, Or.inl hi⟩)
    (fun i hnd => hd i fun j hj =>
      ⟨fun h => hnd j hj (Or.inl h), Int.not_lt.mp fun h => hnd j hj (Or.inr h)⟩)
    (fun i hnd hi => (hnd i (Nat.le_refl i) (Or.inr hi)).elim)

end Decidability.M4N2.Heavy.Depth
