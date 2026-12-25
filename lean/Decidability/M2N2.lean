import Utmost.Cell
import Decidability.M2N2.Table

/-!
# The class (2, 2) is decidable

Halting from every start state and every finite-support tape is decidable for
every machine with two states and two symbols.

The proof is a table. `Decidability/M2N2/Table.lean` is emitted by
`utmost rank 2 2 --lean Decidability.M2N2.Table` and holds, for the least
machine of each of the 625 symmetry orbits with a halting transition, a closed
regular set of configurations that never halt and a rank that falls at every
step outside it. The kernel walks the `9 ^ 4 = 6561` tables of the class there
(`Utmost.Cell.Chunk.check`): each machine is taken to a smaller code by a
symmetry, or has no halting transition, or its certificate passes both
checks. `Utmost.Cell.decidedBy_of_covered` turns that into the theorem. No
structural family is used and no machine has a theorem of its own
(`Table.proved` is empty), so this class rests on certificates alone.
-/

namespace Decidability.M2N2

/-- The decider. A machine with no halting transition does not halt. Any other
    machine is moved by symmetries to the least machine of its orbit, the
    start configuration with it, and that machine is run until it halts or
    enters its closed set. -/
def decide : Utmost.TM 2 2 → Fin 2 → Utmost.Tape 2 → Bool :=
  Utmost.Cell.decide Table.syms (Utmost.Cell.noFamily 2 2) (Utmost.Cell.certOf Table.chunks)
    (Utmost.Cell.lookupP Table.proved)

/-- Halting is decidable for the class (2, 2): `decide M q t` is `true` exactly
    when `M` halts from state `q` on the tape `t`. -/
theorem decidedBy : Utmost.DecidedBy decide :=
  Utmost.Cell.decidedBy_of_covered Table.syms Table.dsyms _ Table.proved Table.chunks
    Table.dsyms_ok Table.proved_ok Table.filed Table.covered Table.upTo_chunks

/-! ## The decider runs

`decide` is an ordinary program, and `#guard` runs it. The answers below are
the ones `utmost run` gives by simulation. The first machine is not the least
of its orbit, so it is decided through a symmetry; the second is, and its
closed set is the largest in the table. -/

/-- Standard-format TM (2, 2): `1RB1LB_1LA---` -/
def champion : Utmost.TM 2 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .halt
  | _, _ => .halt

/-- Standard-format TM (2, 2): `---1LB_1RB0LA` -/
def slider : Utmost.TM 2 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

-- `utmost run 1RB1LB_1LA---`: halts after 6 steps.
#guard decide champion 0 Utmost.Tape.blank
-- `utmost run ---1LB_1RB0LA --state A --tape 1`: runs to the left forever.
#guard !decide slider 0 (Utmost.Tape.ofList [1])
-- `utmost run ---1LB_1RB0LA --state B --tape 11`: halts after 2 steps.
#guard decide slider 1 (Utmost.Tape.ofList [1, 1])
-- `utmost run ---1LB_1RB0LA --state B`: runs to the right forever.
#guard !decide slider 1 Utmost.Tape.blank

end Decidability.M2N2
