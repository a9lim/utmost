import Utmost.Cell
import Utmost.Frontier
import Decidability.NeverLeft

/-!
# The structural families of the class (2, 3)

A machine that one of these families accepts needs no certificate in the
table of the class: the kernel evaluates the family's test on it, and the
family's decider answers for it (`Utmost.Cell.rowOK`, `Utmost.Cell.decide`).

To add a family, add it to `families` and add its test, under the same
position, to `FAMILIES` in `src/family.rs` and to the `--families` list of the
emitter command in `lean/README.md`. The Rust test only tells the emitter
which rows to leave without a certificate. It proves nothing, and if it
accepts a machine the Lean test rejects, that row fails its check.
-/

namespace Decidability.M2N3

/-- The families, in the order their tests are tried.

- `Utmost.Frontier.family`: never two left moves in a row, or never two right
  moves in a row (`frontier` in `src/family.rs`).
- `Utmost.NeverLeft.family`: one state cannot reach the other (`never-left`). -/
def families : List (Utmost.Family 2 3) :=
  [Utmost.Frontier.family, Utmost.NeverLeft.family]

/-- The machines some family of the class decides. -/
def family : Utmost.Family 2 3 :=
  Utmost.Cell.anyFamily families

end Decidability.M2N3
