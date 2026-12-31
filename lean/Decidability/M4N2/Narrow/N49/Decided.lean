import Decidability.M4N2.Narrow.DScan.Decided
import Decidability.M4N2.Narrow.DScan.Growing

/-!
# #49 by stripping a growing gap

A on 0 returns in D. These are the leftward realizations of
the word rules shared with #48 in `DScan/Growing.lean`.
-/

namespace Decidability.M4N2.Narrow.N49

open Utmost DScan DScan.Growing

/-- Standard-format TM (4, 2): `0LB---_0RC1LC_1RD1LD_1LA0RD`. -/
def machine := DScan.machine O

theorem code_eq : machine.code = 831617313 := by decide +kernel

variable {w x : Word}

theorem inner (w r) :
    Reaches machine (start (block 0 w) r) (start w (I :: I :: I :: O :: r)) :=
  ⟨4, rfl⟩

theorem returns (p : Returns w x) : Pass O w x := by
  induction p with
  | nil => exact passNil
  | zero => exact passO
  | gap _ ih => exact Pass.gap ih
  | triple => exact fun r => ⟨11, by cases r <;> rfl⟩
  | endNil | endO => exact fun r => ⟨15, by cases r <;> rfl⟩
  | nested _ ih => exact fun r => ((inner _ r).trans (ih _)).trans ⟨8, by cases r <;> rfl⟩

theorem ends (p : Ends w) : Stops O w := by
  induction p with
  | lone => exact stopI
  | gap _ ih => exact Stops.gap ih
  | halt => exact stopIIOI
  | nested _ ih => exact fun r => Rank.reaches_of_reaches (inner _ r) (ih _)

theorem realize (p : Finishes w) : Done O w := by
  induction p with
  | stop p => exact .stop (ends p)
  | next p _ ih => exact .next (returns p) ih

theorem total (w : Word) : Done O w ∧ ∀ n, Done O (lead n w) :=
  ⟨realize (Growing.total w).1, fun n => realize ((Growing.total w).2 n)⟩

def decider : Fin 4 → Tape 2 → Bool := decideWith (fun w => (total w).1)

theorem decided : MachineDecidedBy (TM.ofCode 4 2 831617313) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_of_done (fun w => (total w).1)

end Decidability.M4N2.Narrow.N49
