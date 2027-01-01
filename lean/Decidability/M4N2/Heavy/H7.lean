import Decidability.M4N2.Extend.Kind2
import Utmost.Cell

/-!
# `---0LB_1LB0LC_1LA0RD_1RD1RC` (#7): facts about the table shared by its proof

The extend lane reduced #7 to its right frontier (`Extend/Kind2.lean`, `FrontierSettles`: `C` on
a blank with only blanks to its right, whatever lies to its left, halts or enters the closed
set). `H7/Decided.lean` proves `FrontierSettles` by a weighted scan on three letters
(`decidability/targets/4x2-steppot.md` §11). This module holds the two facts about the table it
uses besides the scan: `B` on a blank with nothing to its left is the closed pattern `B:[0].*`
(`walkB`), and the code equality.
-/

namespace Decidability.M4N2.Heavy.H7

open Utmost
open Decidability.M4N2.Extend.Kind2

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

/-- `B` on a blank with nothing to its left is in the closed set, whatever lies to its right. -/
theorem walkB (r : List (Fin 2)) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running sB ⟨[], blank 2, r⟩) := by
  refine ⟨0, ?_⟩
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR r < 5 := machineClosed.classR_lt hR hdR r
  have key : ∀ c : Fin 5, machineClosed.nonhalt 0 1 0 c.val = true := by decide +kernel
  exact key ⟨_, hr⟩

/-- `machine` is the table of code 62,771,087, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 62771087 := by decide +kernel

end Decidability.M4N2.Heavy.H7
