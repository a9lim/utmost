import Utmost.Frontier
import Utmost.Window
import Utmost.FirstVisit
import Utmost.Absorb
import Decidability.Reducible

/-!
# The structural families of the class (3, 2)

The families a row of the `(3, 2)` table may pass by, in the order they are
tried, each with the name the tools know it by. `reducible` is the family of
`Decidability/Reducible.lean`: the machines whose states do not all reach
each other, decided through the class `(2, 2)`, and the machines with no
halting transition.

`cost` is the kernel's time for one evaluation of the test on a machine the
family accepts, in microseconds, measured on this class over 20 machines a
family (8 for the two widest windows). A certificate costs about 100,000, so
a machine that only `window-2` or `window-3` accepts is better served by a
certificate when it has one, and every such machine has
(`decidability/targets/3x2.md`).
-/

namespace Decidability.M3N2

/-- A family with its name and the cost of its test. -/
structure Named where
  name : String
  cost : Nat
  family : Utmost.Family 3 2

/-- The families of the class, in the order they are tried. -/
def named : List Named := [
  ⟨"frontier", 500, Utmost.Frontier.family⟩,
  ⟨"reducible", 2500, Utmost.Reducible.three.toFamily⟩,
  ⟨"absorb", 1000, Utmost.Absorb.family⟩,
  ⟨"first-visit", 1000, Utmost.FirstVisit.family⟩,
  ⟨"window-cell", 13000, Utmost.Window.cell⟩,
  ⟨"window-1", 35000, Utmost.Window.radius 1⟩,
  ⟨"window-2", 265000, Utmost.Window.radius 2⟩,
  ⟨"window-3", 1700000, Utmost.Window.radius 3⟩]

/-- The same families as a list, which a table's rows name by position. -/
def families : List (Utmost.Family 3 2) :=
  named.map (·.family)

end Decidability.M3N2
