import Decidability.M2N3.Families
import Generated.M2N3.Table

/-!
# The class (2, 3) is decidable

Halting from every start state and every finite-support tape is decidable for
every machine with two states and three symbols. Pavlotskaya claimed this in
1973 and no proof was published.

This module is not part of the default build. It imports
`Generated.M2N3.Table`, which is not in the repository: `lean/README.md` gives
the command that writes it and the command that builds this file.

The proof has the shape of `Decidability/M2N2.lean`, with one more way for a
machine to be settled. The kernel walks the `13 ^ 6 = 4826809` tables of the
class (`Utmost.Cell.Chunk.check`), and each machine

- is taken to a smaller code by a symmetry, or
- has no halting transition, or
- is accepted by a structural family (`Decidability.M2N3.families`), whose
  theorem decides every machine it accepts, or
- has a certificate in the table: a closed regular set of configurations that
  never halt and a rank that falls at every step outside it.

`Utmost.Cell.decidedBy_of_covered` turns that into the theorem.
-/

namespace Decidability.M2N3

open Generated.M2N3

/-- The decider. A machine with no halting transition does not halt, and one
    that a family accepts is decided by that family. Any other machine is
    moved by symmetries to the least machine of its orbit, the start
    configuration with it, and that machine is run until it halts or enters
    its closed set. -/
def decide : Utmost.TM 2 3 → Fin 2 → Utmost.Tape 3 → Bool :=
  Utmost.Cell.decide Table.syms family (Utmost.Cell.certOf Table.chunks)

/-- Halting is decidable for the class (2, 3): `decide M q t` is `true` exactly
    when `M` halts from state `q` on the tape `t`. -/
theorem decidedBy : Utmost.DecidedBy decide :=
  Utmost.Cell.decidedBy_of_covered Table.syms Table.dsyms family Table.chunks Table.dsyms_ok
    Table.covered Table.upTo_chunks

end Decidability.M2N3

#print axioms Decidability.M2N3.decide
#print axioms Decidability.M2N3.decidedBy
