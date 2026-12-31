import Decidability.M4N2.Extend.Kind2
import Utmost.HeavyReturn
import Utmost.WallReturn
import Utmost.Cell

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

`H7/Decided.lean` proves `FrontierSettles` directly, independently of `Returns` and the wall
lemmas below. See `decidability/targets/4x2-steppot.md` §11 for that proof and §7 for the probes.

**The same through `Utmost.WallReturn`** (`decided_of_wall`): the hypothesis becomes one lemma per
excursion past the tape's right end, from any word (`Wall`, the language being every word):
the run comes back to the wall, halts, or enters the closed set. This route skips the rank and
`FrontierSettles`. Probes (`4x2-steppot.md` §10): on every word up to 18 cells an excursion that
comes back or halts goes at most 2 cells past the word's last 1, but a 30-cell word with
`000000` gets 3; on words with no `000` before their last 1, the depth stays 2 (every word to
22 cells, 15,000 random ones to 250), and excursions keep that language. A later example
reached depth 3 even in that language (§10). `Wall000` is the lemma over those words only
(`decided_of_wall000`). The runs that
leave are the `D` glider and the cycler `C:.*111[0]`, both in the closed set. A proof would pair that depth
bound with the potential for the mirror image (`certR`, `validR`), which bounds the steps an
excursion confined to a window can take (`StepPotential.high_le`).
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

/-- #7's potential for the mirror image (weights growing rightwards): base 3, weight 3 on a
    blank and 0 on a 1, `kappa = (5, 3, -1, -2)`. -/
def certR : StepPotential.Cert 4 2 where
  b := 3
  phi s := if s.val = 0 then 3 else 0
  kappa q := [(5 : Int), 3, -1, -2].getD q.val 0
  phiMax := 3
  kMax := 5

theorem validR : StepPotential.Valid certR machine.reflect := by decide

/-- **The open hypothesis, as one lemma per excursion.** From `C` or `D` on the first cell of
    any region word right of a wall, the run stays right of the wall until it settles or comes
    back onto it. -/
def Wall : Prop := WallReturn.WallR machine machineClosed (fun _ => True)

/-- Given `Wall`, every configuration halts or enters the closed set. -/
theorem reaches_of_wall (h : Wall) :
    ∀ c, Rank.Reaches machine (Rank.settled machineClosed) c :=
  WallReturn.reaches_left_wall (StepPotential.valid_of_cond cond) hwf walkers trivial
    (fun _ _ _ _ => trivial) h

/-- Given `Wall`, running `machine` until it halts or enters the closed set decides it. -/
theorem decided_of_wall (h : Wall) :
    MachineDecidedBy machine (Rank.decideOfReaches machineClosed machine (reaches_of_wall h)) :=
  machineDecidedBy_of_reaches machineClosed_check _

/-- Words with no `000` before their last 1: any three blanks in a row are followed by blanks
    only. -/
def No000 (w : List (Fin 2)) : Prop :=
  ∀ i, w.getD i 0 = 0 → w.getD (i + 1) 0 = 0 → w.getD (i + 2) 0 = 0 → ∀ j, i ≤ j → w.getD j 0 = 0

theorem no000_nil : No000 [] := fun _ _ _ _ _ _ => List.getD_nil

theorem no000_stable : WallReturn.BlankStable No000 := by
  intro w w' hs h i h0 h1 h2 j hj
  have e : ∀ k, w.getD k 0 = w'.getD k 0 := hs
  rw [← e] at h0 h1 h2 ⊢
  exact h i h0 h1 h2 j hj

/-- **The open hypothesis over no-`000` words**: `Wall` with the region words restricted to
    `No000`, both going in and coming back. -/
def Wall000 : Prop := WallReturn.WallR machine machineClosed No000

theorem reaches_of_wall000 (h : Wall000) :
    ∀ c, Rank.Reaches machine (Rank.settled machineClosed) c :=
  WallReturn.reaches_left_wall (StepPotential.valid_of_cond cond) hwf walkers no000_nil
    no000_stable h

theorem decided_of_wall000 (h : Wall000) :
    MachineDecidedBy machine
      (Rank.decideOfReaches machineClosed machine (reaches_of_wall000 h)) :=
  machineDecidedBy_of_reaches machineClosed_check _

/-- `machine` is the table of code 62,771,087, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 62771087 := by decide +kernel

end Decidability.M4N2.Heavy.H7
