import Utmost.Cell

/-!
# Symmetries of the class (2, 2)

Emitted by `utmost rank 2 2 --lean Decidability.M2N2.Table --lean-root lean --file-chunks 2`. Do not edit by hand.
-/

namespace Decidability.M2N2.Table

/-- The symmetries of the class other than the identity. -/
def syms : List (Utmost.Symmetry 2 2) := [
  Utmost.Cell.symmetryOfTables 2 2 [0, 1] [0, 1] [0, 1] [0, 1] true,
  Utmost.Cell.symmetryOfTables 2 2 [1, 0] [1, 0] [0, 1] [0, 1] false,
  Utmost.Cell.symmetryOfTables 2 2 [1, 0] [1, 0] [0, 1] [0, 1] true]

end Decidability.M2N2.Table
