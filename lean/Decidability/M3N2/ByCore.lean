import Decidability.M4N2.Witness
import Generated.M3N2Core.Closed

/-!
# The class (3, 2) a second time, through its core

`Decidability/M3N2.lean` proves the class from a table with one row for every
one of its `13 ^ 6` tables. This module proves it again by the theorem the
class `(4, 2)` is to be proved by, `Decidability.M4N2.decidedBy3_of_core`:
the class is decided once the machines of its core are, the machines whose
states all reach each other, that have a halting transition, and that none of
the routes of `Decidability.M4N2.routes` accepts. The decider of that theorem
handles the rest by itself: a machine with no halting transition, a machine
with a closed set of states (through the class `(2, 2)`), and a machine a
route accepts.

What the theorem asks for comes from `Utmost/Enumerate.lean`. The kernel
walks the least normal forms of the irreducible machines with a halting
transition (`Utmost.Enum.sweep`), 34,904 of them, one for every orbit under
the twelve symmetries of the class, and for each evaluates the one check a
hint names: a route of `Decidability.M4N2.checkRoutes`, or the witness filed
for the table (`Decidability.M4N2.Witness`): the typings or tables a
searching route would find, written out, or a certificate, which may be one
made for another machine of the orbit. `Utmost.Enum.decided_of_closed` turns
the chunks of that walk into a decider for every irreducible machine with a
halting transition, which is more than the core.

This module is not part of the default build. It imports
`Generated.M3N2Core`, which is not in the repository;
`decidability/targets/4x2-enumeration.md` gives the commands that write it
and the command that builds this file, `lake build M3N2Core`.
-/

namespace Decidability.M3N2.ByCore

open Utmost

/-- The decider of the core of `(3, 2)`: take the machine to its least
    normal form, by exchanges of states and then by symmetries, and answer
    there by the first route that accepts it or by its witness. It is right
    on every irreducible machine with a halting transition. -/
def c3 : TM 3 2 → Fin 3 → Tape 2 → Bool :=
  Enum.coreDecide Generated.M3N2Core.syms Decidability.M4N2.checkRoutes
    (Enum.restOf Generated.M3N2Core.kind (Enum.witOf Generated.M3N2Core.chunks)
      (fun _ _ _ => false))

/-- `c3` decides every machine of the class whose states all reach each
    other and that has a halting transition. -/
theorem c3_correct (M : TM 3 2) (hirr : Irreducible M) (hh : hasHaltTransB M = true) :
    MachineDecidedBy M (c3 M) :=
  Enum.decided_of_closed Generated.M3N2Core.syms Generated.M3N2Core.dsyms
    Decidability.M4N2.checkRoutes Decidability.M4N2.checkRoutes_sound Generated.M3N2Core.kind
    (Decidability.M4N2.kind_sound Generated.M3N2Core.proved_ok) (fun _ _ _ => false)
    Generated.M3N2Core.chunks Generated.M3N2Core.dsyms_ok Generated.M3N2Core.covered
    Generated.M3N2Core.upTo_chunks Generated.M3N2Core.closed M hirr hh

/-- The decider of the class: `Decidability.M4N2.decide3` over `c3`. -/
def decide : TM 3 2 → Fin 3 → Tape 2 → Bool :=
  Decidability.M4N2.decide3 c3

/-- **Halting is decidable for the class (3, 2), by the route theorem.** -/
theorem decidedBy : DecidedBy (Decidability.M4N2.decide3 c3) :=
  Decidability.M4N2.decidedBy3_of_core c3 fun M h => c3_correct M h.1 h.2.1

/-! ## The decider runs

`decide` is an ordinary program, and `#guard` runs it. The answers are those
`utmost run` gives by simulation. The first machine is the champion of its
class, and a route answers for it. The second is in the core: no route
accepts it, and it is not a normal form, so `c3` takes it by an exchange of
states and a reflection to `---0LB_1LA1RC_0RC1RB`, whose certificate is the
one of the class that took the longest search
(`decidability/data/3x2-certs-docket.txt`). -/

/-- Standard-format TM (3, 2): `1RB---_1LB0RC_1LC1LA` -/
def champion : TM 3 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

/-- Standard-format TM (3, 2): `---0RC_0LB1LC_1RA1LB` -/
def image : TM 3 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

-- `utmost run 1RB---_1LB0RC_1LC1LA`: halts after 21 steps.
#guard decide champion 0 Tape.blank
-- No route accepts the second machine, and it is not a normal form.
#guard !Route.accepts Decidability.M4N2.routes image
#guard !Enum.normalB image
-- `utmost run ---0RC_0LB1LC_1RA1LB`: halts after 1 step.
#guard decide image 0 Tape.blank
-- `utmost run ---0RC_0LB1LC_1RA1LB --state C --tape 1`: runs to the left forever.
#guard !decide image 2 (Tape.ofList [1])
-- `utmost run ---0RC_0LB1LC_1RA1LB --state B`: runs to the left forever.
#guard !decide image 1 Tape.blank
-- `utmost run ---0RC_0LB1LC_1RA1LB --state B --tape 1`: halts after 5 steps.
#guard decide image 1 (Tape.ofList [1])
-- `utmost run ---0RC_0LB1LC_1RA1LB --state C --tape 011`: halts after 11 steps.
#guard decide image 2 (Tape.ofList [0, 1, 1])
-- `utmost run ---0RC_0LB1LC_1RA1LB --state A --tape 1101`: runs to the left forever.
#guard !decide image 0 (Tape.ofList [1, 1, 0, 1])

end Decidability.M3N2.ByCore

#print axioms Decidability.M3N2.ByCore.c3
#print axioms Decidability.M3N2.ByCore.decide
#print axioms Decidability.M3N2.ByCore.c3_correct
#print axioms Decidability.M3N2.ByCore.decidedBy
