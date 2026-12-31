import Decidability.M4N2.Few2.F16
import Decidability.M4N2.GapScan.Scan

/-! # The right turn in #16 -/

namespace Decidability.M4N2.Few2.F16

open Decidability.M4N2.GapScan

abbrev lastAction : Utmost.Action 4 2 := .step 1 .R 0

scoped infix:55 " ⟹ " => GapScan.To lastAction

variable {w x : Gaps}

theorem S_011 (v) : S (O :: I :: I :: v) ⟹ T (T (S (O :: v))) :=
  fun _ => ⟨4, rfl⟩

theorem S_010 (v) : S (O :: I :: O :: v) ⟹ T (supply 3 (F v)) :=
  fun _ => ⟨8, by cases v <;> rfl⟩

theorem G_one : Stops lastAction (G [1]) := by
  have r : G [1] ⟹ T (supply 3 (F [])) := fun _ => ⟨8, rfl⟩
  exact r.stop (F_nil.supply 3).T

theorem G_ten : G [1, 0] ⟹ A [3] := fun l => ⟨11, by cases l <;> rfl⟩

theorem G_ten_zero (w) : G (1 :: 0 :: 0 :: w) ⟹ T (T (G (1 :: w))) :=
  S_011 (I :: bits w)

theorem G_ten_succ (k w) : G (1 :: 0 :: (k+1) :: w) ⟹ A (3 :: k :: w) := by
  simp only [G, bits, pad_succ]
  exact (S_011 _).trans ((((G_long k w).T.trans (T_A _ _)).T).trans (T_A _ _))

theorem G_pair (n w) : G (1 :: (n+1) :: w) ⟹ T (supply (n+3) (G w)) := by
  simp only [G, bits, pad_succ]
  exact (S_010 _).trans ((F_pad n _).supply 3).T

end Decidability.M4N2.Few2.F16
