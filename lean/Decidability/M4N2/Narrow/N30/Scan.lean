import Decidability.M4N2.GapScan.Scan

/-!
# Scans of #30

Here D on a 1 writes 0 and goes right in B, so B on `101` writes
three zeros and continues right. On the way back the three zeros
can cause up to two further scans. As in #16 a live scan G returns
in A with a blank and the new gap word on its right.
-/

namespace Decidability.M4N2.Narrow.N30

open Decidability.M4N2.GapScan

abbrev lastAction : Utmost.Action 4 2 := .step 0 .R 1

scoped infix:55 " ⟹ " => GapScan.To lastAction

abbrev Done (w) := Stops lastAction (G w)
abbrev Run (w x) := G w ⟹ A x
abbrev head3 (x : Gaps) := 3 :: 1 :: x

variable {w x y : Gaps}

theorem one_done : Done [1] := by
  have r : G [1] ⟹ T (T (T (F []))) := fun _ => ⟨3, rfl⟩
  exact r.stop F_nil.T.T.T

theorem pair (k w) : G (1 :: k :: w) ⟹ T (T (T (supply k (G w)))) := by
  have r : G (1 :: k :: w) ⟹ T (T (T (F (bits (k :: w))))) := by
    intro l
    exact ⟨3, by simp only [G, S, bits, F, T]; cases pad k (I :: bits w) <;> rfl⟩
  exact r.trans (F_pad k _).T.T.T

theorem pair_done (k) (s : Done w) : Done (1 :: k :: w) :=
  (pair k _).stop (s.supply k).T.T.T

theorem pair_zero {k} (r : Run w (k :: x)) : Run (1 :: 0 :: w) ((k+3) :: x) :=
  (pair _ _).trans (((r.T.trans (T_A _ _)).T.trans (T_A _ _)).T.trans (T_A _ _))

theorem pair_even (j : Nat) (r : Run w x) (p : Pos x) :
    Run (1 :: (2*j+2) :: w) (4 :: pref j x) := by
  have e := (r.supply _).trans (supply_even (j+1) p)
  rw [show 2*(j+1) = 2*j+2 by omega] at e
  exact (pair _ _).trans (((e.T.trans (T_A _ _)).T.trans (T_A _ _)).T.trans (T_A _ _))

theorem turn_odd (j : Nat) (r : Run w x) (p : Pos x) :
    G (1 :: (2*j+3) :: w) ⟹ T (T (supply 4 (G (pref j x)))) := by
  have e := (r.supply _).trans (supply_odd (j+1) p)
  rw [show 2*(j+1)+1 = 2*j+3 by omega] at e
  exact (pair _ _).trans (e.T.trans (T_B_one _)).T.T

theorem pair_odd (j : Nat) (r : Run w x) (p : Pos x) (s : Run (pref j x) y) (q : Pos y) :
    Run (1 :: (2*j+3) :: w) (head3 y) :=
  (turn_odd j r p).trans ((((s.supply _).trans (supply_even 2 q)).T.trans
    (T_A _ _)).T.trans (T_A _ _))

theorem turn_units {k} (r : Run w (k :: x)) :
    G (1 :: 1 :: w) ⟹ T (T (supply (k+3) (G x))) :=
  (pair _ _).trans ((r.U.trans (U_A _)).T.trans ((T_B _).trans ((F_pad k _).supply 3))).T.T

theorem units_done {k} (r : Run w (k :: x)) (s : Done x) : Done (1 :: 1 :: w) :=
  (turn_units r).stop (s.supply _).T.T

theorem units_odd (j : Nat) (r : Run w ((2*j+1) :: x)) (s : Run x y) (q : Pos y) :
    Run (1 :: 1 :: w) (head3 (pref j y)) := by
  have e := turn_units r
  rw [show 2*j+1+3 = 2*(j+2) by omega] at e
  exact e.trans ((((s.supply _).trans (supply_even (j+2) q)).T.trans (T_A _ _)).T.trans (T_A _ _))

theorem turn_even (j : Nat) (r : Run w ((2*j) :: x)) (s : Run x y) (q : Pos y) :
    G (1 :: 1 :: w) ⟹ T (supply 4 (G (pref j y))) := by
  have e := turn_units r
  rw [show 2*j+3 = 2*(j+1)+1 by omega] at e
  exact e.trans ((((s.supply _).trans (supply_odd (j+1) q)).T.trans (T_B_one _)).T)

theorem units_even (j : Nat) (r : Run w ((2*j) :: x)) (s : Run x y) (q : Pos y)
    {z} (u : Run (pref j y) z) (v : Pos z) : Run (1 :: 1 :: w) (2 :: 1 :: z) :=
  (turn_even j r s q).trans (((u.supply _).trans (supply_even 2 v)).T.trans (T_A _ _))

end Decidability.M4N2.Narrow.N30
