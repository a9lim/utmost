import Utmost.Exempt
import Utmost.Cell

/-!
# `---0LB_1RC0LD_0RB1RB_1LB0LA` (#29): the reflected table

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 69,940,772), with its frontier on the
left. `machine` is the reflected table `---0RB_1LC0RD_0LB1LB_1RB0RA`; `H29/Tape.lean` turns it back
(`table := machine.reflect`), and `H29/Decided.lean` decides #29 by right scans of the original
table.

An earlier route reduced #29 to a bound on how far its excursions go past the tape's right
end (`Depth`, through `Utmost.HeavyReturn` and a frontier-side step potential). No constant bound
holds, and the depth grows slowly with the word (`decidability/targets/4x2-heavy-depth.md` §6).
The scans of the modules named above replaced it, and it was removed on 2026-12-31.
-/

namespace Decidability.M4N2.Heavy.H29

open Utmost

/-- Standard-format TM (4, 2): `---0RB_1LC0RD_0LB1LB_1RB0RA`, #29 reflected -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- `machine` turned around is the table of code 69,940,772, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.reflect.code = 69940772 := by decide +kernel

end Decidability.M4N2.Heavy.H29
