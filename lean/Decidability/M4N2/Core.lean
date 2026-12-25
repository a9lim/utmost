import Utmost.Route
import Utmost.Frontier
import Utmost.Window
import Utmost.FirstVisit
import Utmost.Absorb
import Utmost.OneSided
import Utmost.Sustained
import Utmost.Fenced
import Utmost.Pushdown
import Utmost.OneInk
import Utmost.DeadHalt
import Decidability.M2N2

/-!
# The class (4, 2) down to its core

One statement for the case tree of `decidability/targets/4x2-structure.md`:
the class `(4, 2)` is decided once the class `(3, 2)` is and the machines of
the four-state core are (`decidedBy_of_core`).

**The routes.** `routes` lists every family that is read off the table and
proved for any number of states and symbols, each as a test and a decider
with no proof attached (`Utmost.Route`): the five of section 3 of the note,
in the order of its tree, then `Utmost/DeadHalt.lean` at depth 20, the family
of `Utmost/Frontier.lean`, those of `Utmost/Absorb.lean` and
`Utmost/FirstVisit.lean`, and four windows of `Utmost/Window.lean`. `routes_sound` is the list of their theorems.

**The core.** `Core M`: all states of `M` reach each other (`Irreducible`),
`M` has a halting transition, and no route accepts it. Nothing is proved
about these machines here.

**The decider.** `decide d3 h3 c4`, for a decider `d3` of `(3, 2)` and a
decider `c4` for the core: a machine with no halting transition does not
halt; a machine with a closed set of states is cut along it into machines
with fewer states, which `d3` and the classes below decide; otherwise the
first route that accepts the machine answers; `c4` answers for the rest. It
is built from the deciders of the families and not from `Family` values, so
it depends on no axiom beyond `propext` and `Quot.sound`.

`decidedBy_of_cores` is the same with nothing assumed about `(3, 2)` but its
own core, by the same routes: the class `(4, 2)` is decided once the cores
with three states and with four are.

`lake exe cores 4 2` (`Cores.lean`) runs the tests of `routes` compiled and
says which routes accept a machine; the count of the core in the note is made
with it. `windowed` is a machine that the case tree of the note leaves open
and the last route decides.
-/

namespace Decidability.M4N2

open Utmost

variable {m n : Nat} [NeZero n]

/-- The families read off the table, for any class: the five of the `(4, 2)`
    case tree in its order, then the others in Lean. -/
def routes : List (Route m n) := [
  ⟨"one-sided", fun M => OneSided.noLeftB M || OneSided.noLeftB M.reflect, OneSided.decide⟩,
  ⟨"fenced", fun M => Fenced.fenceB M && Fenced.fenceB M.reflect, Fenced.decide⟩,
  ⟨"one-ink", OneInk.test, OneInk.decide⟩,
  ⟨"pushdown", fun M => Pushdown.popsB M || Pushdown.popsB M.reflect, Pushdown.decide⟩,
  ⟨"sustained-3", fun M => Sustained.sustainB M 3 || Sustained.sustainB M.reflect 3,
    Sustained.decide 3⟩,
  ⟨"dead-halt-20", DeadHalt.deadB 20, DeadHalt.decide 20⟩,
  ⟨"frontier", fun M => Frontier.noTwoLeftB M || Frontier.noTwoLeftB M.reflect,
    Frontier.decideEither⟩,
  ⟨"absorb", fun M => Absorb.soaksB M && Absorb.soaksB M.reflect, Absorb.decide⟩,
  ⟨"first-visit", fun M => FirstVisit.freshB M || FirstVisit.freshB M.reflect,
    FirstVisit.decide⟩,
  ⟨"window-cell", fun M => Window.winTest M 0 0 || Window.winTest M.reflect 0 0,
    Window.decide 0 0⟩,
  ⟨"window-1", fun M => Window.winTest M 1 0 || Window.winTest M.reflect 1 0,
    Window.decide 1 0⟩,
  ⟨"window-2", fun M => Window.winTest M 2 1 || Window.winTest M.reflect 2 1,
    Window.decide 2 1⟩,
  ⟨"window-3", fun M => Window.winTest M 3 2 || Window.winTest M.reflect 3 2,
    Window.decide 3 2⟩]

/-- Every route decides the machines it accepts. -/
theorem routes_sound : Route.AllSound (routes : List (Route m n)) :=
  ⟨OneSided.machineDecidedBy, Fenced.machineDecidedBy, OneInk.machineDecidedBy,
    Pushdown.machineDecidedBy, Sustained.machineDecidedBy 3, DeadHalt.machineDecidedBy 20,
    Frontier.machineDecidedBy_either, Absorb.machineDecidedBy, FirstVisit.machineDecidedBy,
    Window.machineDecidedBy 0 0, Window.machineDecidedBy 1 0, Window.machineDecidedBy 2 1,
    Window.machineDecidedBy 3 2, trivial⟩

/-- **The four-state core:** the machines with four states and two symbols
    whose states all reach each other, with a halting transition, that no
    route accepts. -/
def Core (M : TM 4 2) : Prop :=
  Route.Core routes M

/-- The decider of `(4, 2)` from a decider of `(3, 2)` and a decider for the
    core. -/
def decide (d3 : TM 3 2 → Fin 3 → Tape 2 → Bool) (h3 : DecidedBy d3)
    (c4 : TM 4 2 → Fin 4 → Tape 2 → Bool) : TM 4 2 → Fin 4 → Tape 2 → Bool :=
  Route.classDecide d3 h3 routes c4

/-- **`(4, 2)` is decided once `(3, 2)` is and the machines of the four-state
    core are.** -/
theorem decidedBy_of_core (d3 : TM 3 2 → Fin 3 → Tape 2 → Bool) (h3 : DecidedBy d3)
    (c4 : TM 4 2 → Fin 4 → Tape 2 → Bool)
    (h4 : ∀ M : TM 4 2, Core M → MachineDecidedBy M (c4 M)) :
    DecidedBy (decide d3 h3 c4) :=
  Route.decidedBy_of_core d3 h3 routes routes_sound c4 h4

/-- The decider of `(3, 2)` from a decider for its core, by the same routes. -/
def decide3 (c3 : TM 3 2 → Fin 3 → Tape 2 → Bool) : TM 3 2 → Fin 3 → Tape 2 → Bool :=
  Route.classDecide Decidability.M2N2.decide Decidability.M2N2.decidedBy routes c3

/-- `(3, 2)` is decided once the machines of its core are. -/
theorem decidedBy3_of_core (c3 : TM 3 2 → Fin 3 → Tape 2 → Bool)
    (h3 : ∀ M : TM 3 2, Route.Core routes M → MachineDecidedBy M (c3 M)) :
    DecidedBy (decide3 c3) :=
  Route.decidedBy_of_core _ _ routes routes_sound c3 h3

/-- **`(4, 2)` is decided once the cores with three states and with four
    are,** with nothing else assumed. -/
theorem decidedBy_of_cores (c3 : TM 3 2 → Fin 3 → Tape 2 → Bool)
    (h3 : ∀ M : TM 3 2, Route.Core routes M → MachineDecidedBy M (c3 M))
    (c4 : TM 4 2 → Fin 4 → Tape 2 → Bool)
    (h4 : ∀ M : TM 4 2, Core M → MachineDecidedBy M (c4 M)) :
    DecidedBy (decide (decide3 c3) (decidedBy3_of_core c3 h3) c4) :=
  decidedBy_of_core _ _ c4 h4

/-! ## A machine the tree leaves and a route takes

`examples/structure.rs` puts `0LA0LB_1LC---_1RC0RD_0RC0RA` in its core, the
236,046 strongly connected machines that none of its cases B1 to B8 takes.
The window of three cells on each side accepts it, so it is decided, and it
is not in `Core`. -/

-- utmost lean 0LA0LB_1LC---_1RC0RD_0RC0RA --name windowed
/-- Standard-format TM (4, 2): `0LA0LB_1LC---_1RC0RD_0RC0RA` -/
def windowed : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

/-- `0LA0LB_1LC---_1RC0RD_0RC0RA` passes the window test of radius 3. -/
theorem windowed_test :
    (Window.winTest windowed 3 2 || Window.winTest windowed.reflect 3 2) = true := by
  decide +kernel

/-- Halting of `0LA0LB_1LC---_1RC0RD_0RC0RA` is decided from every state and
    every tape. -/
theorem windowed_decided : MachineDecidedBy windowed (Window.decide 3 2 windowed) :=
  Window.machineDecidedBy 3 2 windowed windowed_test

/-- No route before the last accepts it. -/
theorem windowed_late : Route.accepts (routes.take 12) windowed = false := by
  decide +kernel

/-- It is not in the core. -/
theorem windowed_not_core : ¬ Core windowed := by
  intro h
  have hacc : Route.accepts routes windowed = true :=
    Route.accepts_of_getElem? routes 12 "window-3"
      (fun M => Window.winTest M 3 2 || Window.winTest M.reflect 3 2) (Window.decide 3 2)
      windowed rfl windowed_test
  rw [h.2.2] at hacc
  exact Bool.false_ne_true hacc

end Decidability.M4N2
