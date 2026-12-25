import Utmost.Cell
import Utmost.Frontier
import Utmost.Window
import Utmost.FirstVisit
import Utmost.Absorb
import Decidability.Reducible

/-!
# The structural families of the class (3, 2)

A machine that one of these families accepts needs no certificate in the
table of the class: the kernel evaluates the family's test on it, and the
family's decider answers for it (`Utmost.Cell.Row`, `Utmost.Cell.decide`).

`named` lists every family stated for the class, each with the name the tools
know it by. `reducible` is the family of `Decidability/Reducible.lean`: the
machines whose states do not all reach each other, decided through the class
`(2, 2)`. `lake exe routes 3 2` (`Routes.lean`) evaluates the tests of
`named` compiled and says which family first accepts a machine; that is how
the emitter of the table learns which rows need no certificate, with no copy
of a test in Rust.

`cost` is the kernel's time for one evaluation of the test on a machine the
family accepts, in microseconds, measured on this class over 20 machines a
family (8 for the two widest windows). A certificate costs about 100,000, and
every machine that only `window-2` or `window-3` accepts has one
(`decidability/targets/3x2.md`). So the table is checked against `family`,
the first six, and those machines pass by their certificates.
-/

namespace Decidability.M3N2

/-- A family with its name and the cost of its test. -/
structure Named where
  name : String
  cost : Nat
  family : Utmost.Family 3 2

/-- Every family stated for the class, cheapest first after `frontier`. -/
def named : List Named := [
  ⟨"frontier", 500, Utmost.Frontier.family⟩,
  ⟨"reducible", 2500, Utmost.Reducible.three.toFamily⟩,
  ⟨"absorb", 1000, Utmost.Absorb.family⟩,
  ⟨"first-visit", 1000, Utmost.FirstVisit.family⟩,
  ⟨"window-cell", 13000, Utmost.Window.cell⟩,
  ⟨"window-1", 35000, Utmost.Window.radius 1⟩,
  ⟨"window-2", 265000, Utmost.Window.radius 2⟩,
  ⟨"window-3", 1700000, Utmost.Window.radius 3⟩]

/-- The families the table of the class is checked against, in the order
    their tests are tried: those of `named` that cost the kernel less than a
    certificate does. -/
def families : List (Utmost.Family 3 2) :=
  [Utmost.Frontier.family, Utmost.Reducible.three.toFamily, Utmost.Absorb.family,
    Utmost.FirstVisit.family, Utmost.Window.cell, Utmost.Window.radius 1]

/-- The machines some family of `families` decides. -/
def family : Utmost.Family 3 2 :=
  Utmost.Cell.anyFamily families

end Decidability.M3N2
