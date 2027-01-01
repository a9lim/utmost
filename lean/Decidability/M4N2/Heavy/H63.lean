import Utmost.Exempt
import Utmost.Cell

/-!
# `1LA1LB_0LC---_1LA0RD_0RC1RC` (#63): the table and its closed set

A hole of `(4, 2)` (group AT, long tier of `decidability/data/4x2-narrow-exempt.tsv`). `A`: 0 →
1LA, 1 → 1LB. `B`: 0 → 0LC, 1 halts. `C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 0RC, 1 → 1RC.

`H63/Decided.lean` decides #63 by left scans and a stack of pending passes
(`decidability/targets/4x2-steppot.md` §§14–15). An earlier route reduced it, through
`Utmost.HeavyReturn`, to excursions right of the tape's end that come back (`Returns`, §7.7);
the scans replaced it, and it was removed on 2026-12-31.

The definitions from `machine` to `machineClosed_check` are the output of
`utmost closed '1LA1LB_0LC---_1LA0RD_0RC1RC' --lean machine`, unchanged.
-/

namespace Decidability.M4N2.Heavy.H63

open Utmost

/-- Standard-format TM (4, 2): `1LA1LB_0LC---_1LA0RD_0RC1RC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 6 5
    [0, 1, 0, 2, 3, 4, 4, 5, 4, 4, 1, 2]
    [0, 1, 0, 2, 0, 3, 0, 4, 0, 1]
    0x67f3f0001f000000000098000003e0000c007c0067fff07c1ffffff07fff

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

/-- `A` on a blank with nothing to its left is in the closed set, whatever lies to its right. -/
theorem closed_A (r : List (Fin 2)) :
    Rank.settled machineClosed (.running sA ⟨[], blank 2, r⟩ : Config 4 2) = true := by
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR r < 5 := machineClosed.classR_lt hR hdR r
  have key : ∀ c : Fin 5, machineClosed.nonhalt 0 0 0 c.val = true := by decide +kernel
  exact key ⟨_, hr⟩

/-- `machine` is the table of code 3,938,729,981, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 3938729981 := by decide +kernel

end Decidability.M4N2.Heavy.H63
