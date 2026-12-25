import Decidability.M2N2.Table.Part0
import Decidability.M2N2.Table.Part1
import Decidability.M2N2.Table.Part2
import Decidability.M2N2.Table.Part3
import Decidability.M2N2.Table.Part4
import Decidability.M2N2.Table.Part5
import Decidability.M2N2.Table.Part6
import Decidability.M2N2.Table.Proved

/-!
# Certificate table of the class (2, 2)

Emitted by `utmost rank 2 2 --lean Decidability.M2N2.Table --lean-root lean --file-chunks 2`. Do not edit by hand.

`syms` is the symmetry group of the class without the identity, `dsyms` the
same symmetries as they act on the digits of a code, and `proved` the
deciders of the machines that have a theorem of their own. The chunks hold
one certificate, a closed set and a rank, for each machine that needs one:
the least machine of every symmetry orbit with a halting transition,
625 in all, filed under its code (`Utmost.TM.code`). A chunk covers a range
of codes, and its `_check` theorem is the kernel walking the tables of that
range (`Utmost.Cell.Chunk.check`).
-/

namespace Decidability.M2N2.Table

/-- The whole table, in code order. -/
def chunks : List Utmost.Cell.Chunk := [
  chunk0,
  chunk1,
  chunk2,
  chunk3,
  chunk4,
  chunk5,
  chunk6,
  chunk7,
  chunk8,
  chunk9,
  chunk10,
  chunk11,
  chunk12,
  chunk13]

/-- Every code a chunk lists as passing by a theorem has its decider in `proved`. -/
theorem filed : Utmost.Cell.filedB proved chunks = true := by decide +kernel

theorem covered : Utmost.Cell.Covered dsyms (Utmost.Cell.noFamily 2 2) 0 chunks :=
  .cons chunk0_check <|
  .cons chunk1_check <|
  .cons chunk2_check <|
  .cons chunk3_check <|
  .cons chunk4_check <|
  .cons chunk5_check <|
  .cons chunk6_check <|
  .cons chunk7_check <|
  .cons chunk8_check <|
  .cons chunk9_check <|
  .cons chunk10_check <|
  .cons chunk11_check <|
  .cons chunk12_check <|
  .cons chunk13_check <|
  .nil

theorem upTo_chunks :
    Utmost.Cell.upTo 0 chunks = Utmost.Cell.radix 2 2 ^ (2 * 2) := by decide +kernel

end Decidability.M2N2.Table
