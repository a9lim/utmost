import Utmost.Cell

/-!
# Machines of the class (2, 2) decided by theorems of their own

Emitted with `Decidability.M2N2.Table`, which gives the command. Do not edit by hand.
-/

namespace Decidability.M2N2.Table

/-- The machines decided by a theorem of their own in place of a certificate,
    each code with its decider. -/
def proved : List (Nat × (Fin 2 → Utmost.Tape 2 → Bool)) := []

/-- Each of those deciders is right for its machine. -/
theorem proved_ok : Utmost.Cell.Proved proved :=
  .nil

end Decidability.M2N2.Table
