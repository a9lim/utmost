import Decidability.M3N2.Routes
import Generated.M3N2.Table

/-!
# The class (3, 2) is decidable

Halting from every start state and every finite-support tape is decidable for
every machine with three states and two symbols.

This module is not part of the default build. It imports
`Generated.M3N2.Table`, which is not in the repository: `lean/README.md` gives
the commands that write it and the command that builds this file.

The proof has the shape of `Decidability/M2N3.lean`. The kernel walks the
`13 ^ 6 = 4826809` tables of the class (`Utmost.Cell.Chunk.check`), and each
machine

- is taken to a smaller code by a symmetry, or
- has no halting transition, or
- is accepted by a structural family (`Decidability.M3N2.families`), whose
  theorem decides every machine it accepts, or
- has a certificate in the table: a closed regular set of configurations that
  never halt and a rank that falls at every step outside it, or
- has a decider and a theorem of its own, filed under its code in
  `Table.proved` (`Table.proved_ok`).

`Utmost.Cell.decidedBy_of_covered` turns that into a theorem for the decider
over `family`. The decider named here is the same function over `routes`,
the tests and deciders of the families with no proof attached
(`Utmost.Cell.decideRoutes`, `Utmost.Cell.decidedBy_routes`), so that its
axioms are not those of the families' proofs. The theorem is for it, and
`Utmost.M4N2.decidedBy_of_three` (`Decidability/Reducible.lean`) takes it as
its hypothesis: with it the class `(4, 2)` is decided once its four-state
machines whose states all reach each other are.
-/

namespace Decidability.M3N2

open Generated.M3N2

/-- The decider. A machine with no halting transition does not halt, and one
    that a family accepts is decided by that family. Any other machine is
    moved by symmetries to the least machine of its orbit, the start
    configuration with it, and that machine is run until it halts or enters
    its closed set; if it has no certificate, the decider filed for it
    answers. -/
def decide : Utmost.TM 3 2 → Fin 3 → Utmost.Tape 2 → Bool :=
  Utmost.Cell.decideRoutes Table.syms routes (Utmost.Cell.certOf Table.chunks)
    (Utmost.Cell.lookupP Table.proved)

/-- Halting is decidable for the class (3, 2): `decide M q t` is `true` exactly
    when `M` halts from state `q` on the tape `t`. -/
theorem decidedBy : Utmost.DecidedBy decide :=
  Utmost.Cell.decidedBy_routes routes_match
    (Utmost.Cell.decidedBy_of_covered Table.syms Table.dsyms family Table.proved Table.chunks
      Table.dsyms_ok Table.proved_ok Table.filed Table.covered Table.upTo_chunks)

/-- The class `(4, 2)` is decided once its machines with a halting transition
    whose states all reach each other are. -/
theorem four_of_irreducible (c4 : Utmost.TM 4 2 → Fin 4 → Utmost.Tape 2 → Bool)
    (h4 : ∀ M : Utmost.TM 4 2, Utmost.Irreducible M → Utmost.hasHaltTransB M = true →
      Utmost.MachineDecidedBy M (c4 M)) :
    Utmost.DecidedBy (Utmost.reduceDecide decide decidedBy c4) :=
  Utmost.M4N2.decidedBy_of_three decide decidedBy c4 h4

end Decidability.M3N2

#print axioms Decidability.M3N2.decide
#print axioms Decidability.M3N2.decidedBy
