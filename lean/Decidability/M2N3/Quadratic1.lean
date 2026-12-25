import Utmost.Exempt

/-!
# `1LB1LA---_2LA0RB1RB` is decided

`A`: `0 → 1LB`, `1 → 1LA`, `2` halts. `B`: `0 → 2LA`, `1 → 0RB`, `2 → 1RB`.

State `B` runs right over nonzero cells, taking one from each, to the first
`0`; there it writes `2` and turns. The machine then walks left: `A` passes a
`1`, and on a `0` writes `1` and hands over to `B`; `B` on a `0` writes `2` and
hands back; `B` on a nonzero cell takes one from it and runs right again; `A`
on a `2` halts. Running back, `B` takes one from every cell the walk wrote. So
a *round*, from `B` on the blank at the right end of the tape to `B` on the
next blank, does this to the cells left of the head, read from the head
outwards in phase `A` (`cell`):

| phase, value | value after the round | phase out |
|---|---|---|
| `A`, 1 | 0 | `A` |
| `A`, 0 | 0 | `B` |
| `B`, 0 | 1 | `A` |
| `B`, 1 or 2 | one less | the walk ends here |
| `A`, 2 | | halt |

and it puts a `1` in front of them. A walk that reaches the end of the left
half-tape runs over blanks for ever.

No closed set and rank were found for this machine: which cell a walk turns
at depends on the parities of the zeros right of it, and those change with
every round (`decidability/targets/2x3-docket.md`). It is decided here by a
three-part certificate (`Utmost/Exempt.lean`):

- `machineClosed`, a closed set of configurations that never halt. It holds
  every configuration with no `2` at or left of the head.
- `machineExempt`, the configurations `B:L[0]` with nothing but blanks to the
  right, for every left word `L`: the start of a round. `exempt_settles`
  proves that each of them halts or enters the closed set.
- `machineRank`, a rank that falls at every step between configurations
  outside both: it follows a run to the next start of a round, through the
  cells right of the head that have not been swept yet.

`exempt_settles` is an induction on a potential (`pot`). The *lookahead* of a
cell is the phases in which the next three walks reach it; for the cell next
to the head that is `A`, `A`, `B`, and it is passed down the word by `cell`.
The potential is the sum over the cells of a weight of (lookahead, value).
A round is walk 1, so the potential after it is the same sum with walks 2 to
4 over the new values, and both sums run along one path of the automaton of
four walks. The weights `wt` and a function `hh` on the states of that
automaton satisfy one inequality on each of its edges (`edge_ok`), which
summed along the word (`drop`) says that a round lowers the potential by at
least 1 (`pot_round`). The weights come from an integer programme
(`decidability/docket2x3/quadpot.py`); only `edge_ok` and `turn_ok`, which
the kernel evaluates, are trusted.

`decided` is the result: halting of the machine from every state and every
finite tape is decided by running it until it halts or enters
`machineClosed`.
-/

namespace Decidability.M2N3.Quadratic1

open Utmost

/-! ## The certificate -/

-- utmost rank 1LB1LA---_2LA0RB1RB --exempt 'B:.*[0]' --splits 1 --lean machine
/-- Standard-format TM (2, 3): `1LB1LA---_2LA0RB1RB` -/
def machine : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 2 => .halt
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 2 3 4 2
    [0, 0, 1, 2, 3, 3, 1, 2, 3, 3, 3, 3]
    [0, 1, 1, 1, 1, 1]
    0xcc003fcf

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `B:.*[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 2 3 2 0x40040040040

def machineRank : List Utmost.Level := [
  .ofPacked 2 3 4 2 1 2 0x1 0x1 0x555555 0x555 0x444066440006444060000000,
  .ofPacked 2 3 4 2 2 1 0x1 0x1 0x799b59799999 0x99d999 0xa0a0e000e0e0a0a000000060a0a060006000000000000000,
  .ofPacked 2 3 4 2 1 3 0x1 0x1 0x249249249 0x9249 0xa00a28410000018210600800000000000,
  .ofPacked 2 3 4 2 2 1 0x1 0x1 0x9bb91b99b999 0xdd9999 0x303040004040202000000040002040000000000000000000]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-- Halting of `machine` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `machineExempt` does one
    of the two. -/
theorem machine_decided_of_exempt
    (hE : ∀ q t, (machineClosed.mark machineExempt).inN q t = true →
      Utmost.Rank.Reaches machine (Utmost.Rank.settled machineClosed) (.running q t)) :
    Utmost.MachineDecidedBy machine
      (Utmost.Rank.decideOfReaches machineClosed machine
        (Utmost.Rank.reaches_of_check_exempt machineClosed_check machineRank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check hE

end Decidability.M2N3.Quadratic1
