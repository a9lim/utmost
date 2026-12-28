import Decidability.M4N2.Witness
import Decidability.M3N2.ByCore
import Generated.M4N2Core

/-!
# The class (4, 2) through its core, as far as the table goes

`Decidability.M4N2.decidedBy_of_core` decides the class once the machines of
its core are decided. This module supplies that from the emitted chunks of
`Generated.M4N2Core`, the walk of `Utmost/Enumerate.lean` over the least
normal forms of the irreducible machines with a halting transition, each
checked by the kernel against a route or the witness filed for it
(`Decidability.M4N2.Witness`).

The table may be unfinished. A chunk can be a gap, which checks nothing, and
a chunk can list holes, tables of the core with no certificate yet. What the
kernel has checked is then a theorem with a hypothesis: `OpenDecided`, that
the tables left open (`Utmost.Enum.Open`) are decided by `hd`, which answers
`false`. `decidedBy_of_open` is the class theorem under that hypothesis, for
any decider of `(3, 2)`, and `decidedBy_of_open3` is the same over the
second proof of `(3, 2)`, `Decidability.M3N2.ByCore`, which builds in
minutes. `decidedBy_of_closed` asks instead for one equation the kernel can
decide, that no chunk is a gap or lists a hole. When the emitter finds no gap
and no hole it writes `Generated.M4N2Core.Closed` with that equation, and the
class theorem is `decidedBy_of_closed Generated.M4N2Core.closed`; until then
there is no such module and the theorem is not stated anywhere.

This module is not part of the default build.
`decidability/targets/4x2-enumeration.md` gives the commands that write
`Generated.M4N2Core` and the command that builds this file,
`lake build M4N2Core`.
-/

namespace Decidability.M4N2.ByCore

open Utmost

/-- What answers for a table left open: nothing is known, so `false`. -/
def hd : TM 4 2 → Fin 4 → Tape 2 → Bool :=
  fun _ _ _ => false

/-- The decider of the core of `(4, 2)` with `h` answering for the tables
    left open: take the machine to its least normal form and answer there by
    the first route that accepts it, by its witness, or by `h`. -/
def c4With (h : TM 4 2 → Fin 4 → Tape 2 → Bool) : TM 4 2 → Fin 4 → Tape 2 → Bool :=
  Enum.coreDecide Generated.M4N2Core.syms Decidability.M4N2.checkRoutes
    (Enum.restOf Generated.M4N2Core.kind (Enum.witOf Generated.M4N2Core.chunks) h)

/-- The decider of the core of `(4, 2)`, with `hd` for the tables left open. -/
def c4 : TM 4 2 → Fin 4 → Tape 2 → Bool := c4With hd

/-- The tables the chunks leave open are decided by `h`. -/
def OpenDecidedBy (h : TM 4 2 → Fin 4 → Tape 2 → Bool) : Prop :=
  ∀ M : TM 4 2, Irreducible M → hasHaltTransB M = true → Enum.Normal M →
    Enum.Open 0 Generated.M4N2Core.chunks M → MachineDecidedBy M (h M)

/-- The tables the chunks leave open are decided by `hd`: true once the table
    has no gap and no hole. While it has one, `OpenDecidedBy` with a decider
    for those tables is the hypothesis to use (`decidedBy_of_openBy`), since a
    table with a halting transition halts from some configuration and `hd`
    says it never does. -/
def OpenDecided : Prop := OpenDecidedBy hd

/-- `c4With h` decides every machine of the class whose states all reach each
    other and that has a halting transition, given that `h` decides the
    tables left open. -/
theorem c4With_correct (h : TM 4 2 → Fin 4 → Tape 2 → Bool) (hopen : OpenDecidedBy h)
    (M : TM 4 2) (hirr : Irreducible M) (hh : hasHaltTransB M = true) :
    MachineDecidedBy M (c4With h M) :=
  Enum.decided_of_covered Generated.M4N2Core.syms Generated.M4N2Core.dsyms
    Decidability.M4N2.checkRoutes Decidability.M4N2.checkRoutes_sound Generated.M4N2Core.kind
    (Decidability.M4N2.kind_sound Generated.M4N2Core.proved_ok) h Generated.M4N2Core.chunks
    Generated.M4N2Core.dsyms_ok Generated.M4N2Core.covered Generated.M4N2Core.upTo_chunks hopen
    M hirr hh

theorem c4_correct (hopen : OpenDecided) (M : TM 4 2) (hirr : Irreducible M)
    (hh : hasHaltTransB M = true) : MachineDecidedBy M (c4 M) :=
  c4With_correct hd hopen M hirr hh

/-- **Halting is decidable for the class (4, 2), given a decider `h` for the
    tables the chunks leave open,** over any decider of `(3, 2)`. -/
theorem decidedBy_of_openBy (d3 : TM 3 2 → Fin 3 → Tape 2 → Bool) (h3 : DecidedBy d3)
    (h : TM 4 2 → Fin 4 → Tape 2 → Bool) (hopen : OpenDecidedBy h) :
    DecidedBy (Decidability.M4N2.decide d3 h3 (c4With h)) :=
  Decidability.M4N2.decidedBy_of_core d3 h3 (c4With h) fun M hM =>
    c4With_correct h hopen M hM.1 hM.2.1

/-- **Halting is decidable for the class (4, 2), given the tables the chunks
    leave open,** over any decider of `(3, 2)`. -/
theorem decidedBy_of_open (d3 : TM 3 2 → Fin 3 → Tape 2 → Bool) (h3 : DecidedBy d3)
    (hopen : OpenDecided) : DecidedBy (Decidability.M4N2.decide d3 h3 c4) :=
  decidedBy_of_openBy d3 h3 hd hopen

/-- The same over the proof of `(3, 2)` through its core. -/
theorem decidedBy_of_open3 (hopen : OpenDecided) :
    DecidedBy (Decidability.M4N2.decide Decidability.M3N2.ByCore.decide
      Decidability.M3N2.ByCore.decidedBy c4) :=
  decidedBy_of_open _ _ hopen

/-- Nothing is left open once no chunk is a gap or lists a hole. -/
theorem openDecided_of_closed
    (hclosed : Enum.closedB Generated.M4N2Core.chunks = true) : OpenDecided :=
  fun _ _ _ _ ho => absurd ho (Enum.not_open_of_closedB hclosed)

/-- **Halting is decidable for the class (4, 2), once the table has no gap
    and no hole.** -/
theorem decidedBy_of_closed (hclosed : Enum.closedB Generated.M4N2Core.chunks = true) :
    DecidedBy (Decidability.M4N2.decide Decidability.M3N2.ByCore.decide
      Decidability.M3N2.ByCore.decidedBy c4) :=
  decidedBy_of_open3 (openDecided_of_closed hclosed)

end Decidability.M4N2.ByCore

#print axioms Decidability.M4N2.ByCore.c4
#print axioms Decidability.M4N2.ByCore.c4With
#print axioms Decidability.M4N2.ByCore.decidedBy_of_openBy
#print axioms Decidability.M4N2.ByCore.decidedBy_of_open
#print axioms Decidability.M4N2.ByCore.decidedBy_of_open3
#print axioms Decidability.M4N2.ByCore.decidedBy_of_closed
