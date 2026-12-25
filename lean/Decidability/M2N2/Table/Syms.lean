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

/-- The same symmetries on digits: where each cell of the image comes from, and
    what each digit becomes. -/
def dsyms : List Utmost.Cell.DSym := [
  ⟨[0, 1, 2, 3], [0, 3, 4, 1, 2, 7, 8, 5, 6]⟩,
  ⟨[2, 3, 0, 1], [0, 2, 1, 4, 3, 6, 5, 8, 7]⟩,
  ⟨[2, 3, 0, 1], [0, 4, 3, 2, 1, 8, 7, 6, 5]⟩]

theorem dsyms_ok : Utmost.Cell.dsymsOK syms dsyms = true := by decide +kernel

/-- The machines decided by a theorem of their own in place of a certificate,
    each code with its decider. -/
def proved : List (Nat × (Fin 2 → Utmost.Tape 2 → Bool)) := []

/-- Each of those deciders is right for its machine. -/
theorem proved_ok : Utmost.Cell.Proved proved :=
  .nil

end Decidability.M2N2.Table
