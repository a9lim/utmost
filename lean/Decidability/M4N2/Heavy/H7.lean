import Decidability.M4N2.Extend.Kind2
import Utmost.HeavyReturn

/-!
# `---0LB_1LB0LC_1LA0RD_1RD1RC` (#7): its frontier, reduced to excursions that come back

The extend lane reduced #7 to its right frontier (`Extend/Kind2.lean`, `FrontierSettles`: `C` on
a blank with only blanks to its right, whatever lies to its left, halts or enters the closed
set). This module reduces `FrontierSettles` once more, with `Utmost.HeavyReturn`, to a statement
about positions only (`Returns`): from such a configuration, with the head on cell `0`, there is
a cell `P` such that whenever the head is right of `P` it is back at `≤ P` later, unless the run
has settled. Nothing about the tape's contents is left in the hypothesis.

The two other parts of `reaches_left_walk` are mechanical here:

- the step potential is the low-cell one (`#7` has `LowCell.Cond`: the states a move to the left
  enters, `A`, `B` and `C`, move right only from `C` on a 1, erasing it);
- the walkers off the left end settle: `A` on a blank halts, `C` on a blank writes a 1 and halts
  in `A`, and `B` on a blank with nothing to its left is the closed pattern `B:[0].*`.

`Returns` is open; `decidability/targets/4x2-steppot.md` §7 has the probes.
-/

namespace Decidability.M4N2.Heavy.H7

open Utmost
open Decidability.M4N2.Extend.Kind2

theorem cond : LowCell.Cond machine := by decide

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

/-- Off the left end, every state a move to the left enters settles. -/
theorem walkers (q : Fin 4) (r : List (Fin 2)) (h : StepPotential.Entered machine q) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q ⟨[], blank 2, r⟩) := by
  have hD : ¬ StepPotential.Entered machine sD := by decide
  match q, h with
  | ⟨0, _⟩, _ => exact ⟨1, rfl⟩
  | ⟨1, _⟩, _ =>
    refine ⟨0, ?_⟩
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR r < 5 := machineClosed.classR_lt hR hdR r
    have key : ∀ c : Fin 5, machineClosed.nonhalt 0 1 0 c.val = true := by decide +kernel
    exact key ⟨_, hr⟩
  | ⟨2, _⟩, _ => exact ⟨2, rfl⟩
  | ⟨3, _⟩, h => exact absurd h hD

/-- The frontier configuration `C:.*[0]` with the head on cell `0`. -/
abbrev start (L : List (Fin 2)) (k : Nat) : Config 4 2 := .running sC ⟨L, O, zeros k⟩

/-- **The open hypothesis, positions only.** From `C` on the frontier, with the head on cell
    `0`: some cell `P` such that, until the run settles or leaves the tape's left end, whenever
    the head is right of `P` it comes back to `≤ P`. -/
def Returns (L : List (Fin 2)) (k : Nat) : Prop :=
  ∃ P : Int, ∀ i,
    (∀ j, j ≤ i → Rank.settled machineClosed (run machine j (start L k)) = false) →
    (∀ j, j ≤ i → 0 - ((L.length : Nat) : Int) ≤
      (PConf.iter machine j (PConf.ofTape sC 0 ⟨L, O, zeros k⟩)).p) →
    P < (PConf.iter machine i (PConf.ofTape sC 0 ⟨L, O, zeros k⟩)).p →
    ∃ k', i < k' ∧ (Rank.settled machineClosed (run machine k' (start L k)) = true ∨
      (PConf.iter machine k' (PConf.ofTape sC 0 ⟨L, O, zeros k⟩)).p ≤ P)

theorem frontierSettles_of_returns (h : ∀ L k, Returns L k) : FrontierSettles := by
  intro L k
  obtain ⟨P, hP⟩ := h L k
  exact HeavyReturn.reaches_left_walk (StepPotential.valid_of_cond cond) hwf walkers hP

/-- If every excursion from #7's frontier comes back, running it until it halts or enters the
    closed set decides it. -/
theorem decided_of_returns (h : ∀ L k, Returns L k) :
    MachineDecidedBy machine
      (Rank.decideOfReaches machineClosed machine
        (Rank.reaches_of_check_exempt machineClosed_check machineRank_check
          (exempt_settles (frontierSettles_of_returns h)))) :=
  decided_of_frontier (frontierSettles_of_returns h)

end Decidability.M4N2.Heavy.H7
