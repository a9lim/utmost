import Decidability.M3N2.Families
import Utmost.CellRoute

/-!
# The families of the (3, 2) table as routes

`Decidability.M3N2.family` is what the table of the class is checked against.
Its families carry their soundness proofs, and four of those proofs use
`Classical.choice`, so a decider that mentions `family` lists that axiom.
`routes` is the same six tests and deciders with no proof attached
(`Utmost.Route`), written from the functions the families are made of, and
`routes_match` says they are the families of `families` in its order. The
decider of the class is stated over `routes` (`Decidability/M3N2.lean`).

The table and its chunks keep `family`: this module is not one they import.
-/

namespace Decidability.M3N2

open Utmost

/-- The tests and deciders of `families`, in its order. -/
def routes : List (Route 3 2) := [
  ⟨"frontier", fun M => Frontier.noTwoLeftB M || Frontier.noTwoLeftB M.reflect,
    Frontier.decideEither⟩,
  ⟨"reducible", Reducible.three.mem, Reducible.three.decide⟩,
  ⟨"absorb", fun M => Absorb.soaksB M && Absorb.soaksB M.reflect, Absorb.decide⟩,
  ⟨"first-visit", fun M => FirstVisit.freshB M || FirstVisit.freshB M.reflect,
    FirstVisit.decide⟩,
  ⟨"window-cell", fun M => Window.winTest M 0 0 || Window.winTest M.reflect 0 0,
    Window.decide 0 0⟩,
  ⟨"window-1", fun M => Window.winTest M 1 0 || Window.winTest M.reflect 1 0,
    Window.decide 1 0⟩]

/-- They are the families of the table. -/
theorem routes_match : Route.Matches routes families :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

end Decidability.M3N2
