import Decidability.M2N2.Table.Syms

/-!
# Certificate table of the class (2, 2), chunks 12 to 13

Emitted by `utmost rank 2 2 --lean Decidability.M2N2.Table --lean-root lean --file-chunks 2`. Do not edit by hand.
-/

namespace Decidability.M2N2.Table

set_option maxRecDepth 100000 in
/-- Codes 5464 to 6487, 0 certificates of weight 0. -/
def chunk12 : Utmost.Cell.Chunk := ⟨6488, []⟩

theorem chunk12_check :
    Utmost.Cell.Chunk.check dsyms (Utmost.Cell.noFamily 2 2) proved 5464 chunk12 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Codes 6488 to 6560, 0 certificates of weight 0. -/
def chunk13 : Utmost.Cell.Chunk := ⟨6561, []⟩

theorem chunk13_check :
    Utmost.Cell.Chunk.check dsyms (Utmost.Cell.noFamily 2 2) proved 6488 chunk13 = true := by
  decide +kernel

end Decidability.M2N2.Table
