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
import Utmost.Typed
import Utmost.Carry
import Utmost.Sweeper
import Utmost.OneTurn
import Decidability.M2N2

/-!
# The class (4, 2) down to its core

One statement for the case tree of `decidability/targets/4x2-structure.md`:
the class `(4, 2)` is decided once the class `(3, 2)` is and the machines of
the four-state core are (`decidedBy_of_core`).

**The routes.** `routes` lists every family that is a test on the table and
proved for any number of states, each as a test and a decider with no proof
attached (`Utmost.Route`). The list is for two symbols, since `one-turn` is
proved for two only; the others hold for any number. There are eighteen, in
the order that costs the kernel least for a machine the first of them to
accept decides:

1. the five of section 3 of the note, in the order of its tree, each read off
   the table: `one-sided`, `fenced`, `one-ink`, `pushdown`, `sustained-3`;
2. `dead-halt-20` (`Utmost/DeadHalt.lean`), then `frontier`, `absorb`,
   `first-visit` and `one-turn` (`Utmost/OneTurn.lean`: a single left
   instruction, or a single right one, unless it is the loop on a blank
   writing a 1 in a state whose other instruction writes a blank), also
   read off the table;
3. `typed`, `carry` and `sweep` (`Utmost/Typed.lean`, `Utmost/Carry.lean`,
   `Utmost/Sweeper.lean`, with the bounds of the tool), which search for a
   table and check it; `carry` is the family with blocks of one, two or
   three cells (`Carry.testB`), and `sweep` has a sweeper on one side;
4. the four windows of `Utmost/Window.lean`: on `(4, 2)` the two narrow
   ones accept nothing `typed` does not, the two wide ones next to nothing,
   and a wide window costs the kernel seconds where it fails;
5. `typed-wide`, last: `typed` again with four times the margin words, twice
   the cells and four times the steps (256, 64, 16,384), which accepts 1,012
   machines of `(4, 2)` that nothing before it does and costs about twenty
   times as much where it fails.

`margin` (`Utmost/Margin.lean`) was a route until 2026-12-25 and is not one
now. Its theorem stands, but its decider runs the machine for a number of
steps exponential in the longest margin word allowed, 32 cells, with no early
exit, and never returns in practice; `typed` accepts every machine it
accepted (by count over the connected `(4, 2)` and `(3, 2)` machines with a
halting transition, not by proof) and decides by following a finite system.

`routes_sound` is the list of their theorems.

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
and the last window decides.
-/

namespace Decidability.M4N2

open Utmost

variable {m : Nat}

/-- The routes, for any number of states and two symbols, in the order that
    costs least: the five of the `(4, 2)` case tree in its order, the other
    tests read off the table, then the three that search for a table, and the
    windows last. -/
def routes : List (Route m 2) := [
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
  ⟨"one-turn", fun M => OneTurn.oneB M || OneTurn.oneB M.reflect, OneTurn.decide⟩,
  ⟨"typed", Typed.test 64 32 4096, Typed.decide 64 32 4096⟩,
  ⟨"carry", Carry.testB, Carry.decideB⟩,
  ⟨"sweep", Sweeper.test Sweeper.periods 72 60000, Sweeper.decide Sweeper.periods 72 60000⟩,
  ⟨"window-cell", fun M => Window.winTest M 0 0 || Window.winTest M.reflect 0 0,
    Window.decide 0 0⟩,
  ⟨"window-1", fun M => Window.winTest M 1 0 || Window.winTest M.reflect 1 0,
    Window.decide 1 0⟩,
  ⟨"window-2", fun M => Window.winTest M 2 1 || Window.winTest M.reflect 2 1,
    Window.decide 2 1⟩,
  ⟨"window-3", fun M => Window.winTest M 3 2 || Window.winTest M.reflect 3 2,
    Window.decide 3 2⟩,
  ⟨"typed-wide", Typed.test 256 64 16384, Typed.decide 256 64 16384⟩]

/-- A route written out is sound if its decider is right where its test
    passes. Stating it so keeps the tests folded when the list is checked:
    the search of `Typed.test` unfolded is thousands of steps deep. -/
theorem sound_mk (name : String) (test : TM m 2 → Bool) (dec : TM m 2 → Fin m → Tape 2 → Bool)
    (h : ∀ M, test M = true → MachineDecidedBy M (dec M)) : (Route.mk name test dec).Sound :=
  h

/-- Every route decides the machines it accepts. -/
theorem routes_sound : Route.AllSound (routes : List (Route m 2)) :=
  ⟨sound_mk _ _ _ OneSided.machineDecidedBy,
    sound_mk _ _ _ Fenced.machineDecidedBy,
    sound_mk _ _ _ OneInk.machineDecidedBy,
    sound_mk _ _ _ Pushdown.machineDecidedBy,
    sound_mk _ _ _ (Sustained.machineDecidedBy 3),
    sound_mk _ _ _ (DeadHalt.machineDecidedBy 20),
    sound_mk _ _ _ Frontier.machineDecidedBy_either,
    sound_mk _ _ _ Absorb.machineDecidedBy,
    sound_mk _ _ _ FirstVisit.machineDecidedBy,
    sound_mk _ _ _ OneTurn.machineDecidedBy,
    sound_mk _ _ _ (Typed.machineDecidedBy 64 32 4096),
    sound_mk _ _ _ (fun _ h => Carry.machineDecidedByB h),
    sound_mk _ _ _ (Sweeper.machineDecidedBy Sweeper.periods 72 60000),
    sound_mk _ _ _ (Window.machineDecidedBy 0 0),
    sound_mk _ _ _ (Window.machineDecidedBy 1 0),
    sound_mk _ _ _ (Window.machineDecidedBy 2 1),
    sound_mk _ _ _ (Window.machineDecidedBy 3 2),
    sound_mk _ _ _ (Typed.machineDecidedBy 256 64 16384),
    trivial⟩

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

/-- None of the first eleven routes accepts it. `carry`, the twelfth, does,
    and so does the last window, which is the one used below. -/
theorem windowed_late : Route.accepts (routes.take 11) windowed = false := by
  decide +kernel

/-- It is not in the core. -/
theorem windowed_not_core : ¬ Core windowed := by
  intro h
  have hacc : Route.accepts routes windowed = true :=
    Route.accepts_of_getElem? routes 16 "window-3"
      (fun M => Window.winTest M 3 2 || Window.winTest M.reflect 3 2) (Window.decide 3 2)
      windowed rfl windowed_test
  rw [h.2.2] at hacc
  exact Bool.false_ne_true hacc

end Decidability.M4N2
