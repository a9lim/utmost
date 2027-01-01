import Utmost.Exempt
import Utmost.Cell

/-!
# `---0LB_1RC0LD_1RB0RB_0LA1LB` (#21): the reflected table

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 69,977,620), with its frontier on the
left. `machine` is the reflected table `---0RB_1LC0RD_1LB0LB_0RA1RB`; `H21/Tape.lean` turns it back
(`table := machine.reflect`) and reduces #21 to the first-return map of `H21/Rounds.lean`.

An earlier route reduced #21 to a bound on how far its excursions go past the tape's right
end (`Depth`, through `Utmost.HeavyReturn` and a frontier-side step potential). No constant bound
holds, and the depth grows slowly with the word (`decidability/targets/4x2-heavy-depth.md` §6).
The scans of the modules named above replaced it, and it was removed on 2026-12-31.
-/

namespace Decidability.M4N2.Heavy.H21

open Utmost

/-- Standard-format TM (4, 2): `---0RB_1LC0RD_1LB0LB_0RA1RB`, #21 reflected -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- `machine` turned around is the table of code 69,977,620, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.reflect.code = 69977620 := by decide +kernel

end Decidability.M4N2.Heavy.H21
