import Decidability.M4N2.Core

/-!
# The routes a table of the core is checked against

`Decidability.M4N2.decidedBy_of_core` asks for a decider of the machines of
`Core`, the machines its `routes` reject. `Utmost/Enumerate.lean` supplies a
decider for every irreducible machine with a halting transition, from a walk
in which the kernel evaluates, for each table, the one test a hint names. The
list of routes of that walk need not be `routes`: any sound list gives a
decider, and a longer list gives the kernel cheaper tests to be pointed at.

`checkRoutes` is `routes` followed by tests that accept nothing new and cost
less where they pass:

- `dead-halt` at the depths 2, 3, 4, 5, 6, 8, 10, 13 and 16. The test at
  depth 20 follows every sequence of 20 instructions and costs the kernel
  more than a second on a machine it accepts, whatever the depth at which
  the machine's halting entry goes out of reach; most such machines pass at
  depth 2 or 3 (section 22 of `decidability/targets/4x2-structure.md`).
- `sustained` at the depths 1 and 2, which look at shorter windows than
  depth 3.

The places of the routes of `routes` are the same in both lists.
-/

namespace Decidability.M4N2

open Utmost

variable {m : Nat}

/-- Lists of sound routes joined are sound. -/
theorem allSound_append {n : Nat} [NeZero n] :
    ∀ {L L' : List (Route m n)}, Route.AllSound L → Route.AllSound L' → Route.AllSound (L ++ L')
  | [], _, _, h' => h'
  | _ :: _, _, h, h' => ⟨h.1, allSound_append h.2 h'⟩

/-- The tests added for the kernel's sake. -/
def extraRoutes : List (Route m 2) := [
  DeadHalt.route 2, DeadHalt.route 3, DeadHalt.route 4, DeadHalt.route 5, DeadHalt.route 6,
  DeadHalt.route 8, DeadHalt.route 10, DeadHalt.route 13, DeadHalt.route 16,
  ⟨"sustained-1", fun M => Sustained.sustainB M 1 || Sustained.sustainB M.reflect 1,
    Sustained.decide 1⟩,
  ⟨"sustained-2", fun M => Sustained.sustainB M 2 || Sustained.sustainB M.reflect 2,
    Sustained.decide 2⟩]

theorem extraRoutes_sound : Route.AllSound (extraRoutes : List (Route m 2)) :=
  ⟨DeadHalt.route_sound 2, DeadHalt.route_sound 3, DeadHalt.route_sound 4,
    DeadHalt.route_sound 5, DeadHalt.route_sound 6, DeadHalt.route_sound 8,
    DeadHalt.route_sound 10, DeadHalt.route_sound 13, DeadHalt.route_sound 16,
    sound_mk _ _ _ (Sustained.machineDecidedBy 1),
    sound_mk _ _ _ (Sustained.machineDecidedBy 2),
    trivial⟩

/-- The routes of the walk: those of the class theorem, then the cheaper
    tests. -/
def checkRoutes : List (Route m 2) :=
  routes ++ extraRoutes

/-- Every route of the walk decides the machines it accepts. -/
theorem checkRoutes_sound : Route.AllSound (checkRoutes : List (Route m 2)) :=
  allSound_append routes_sound extraRoutes_sound

end Decidability.M4N2
