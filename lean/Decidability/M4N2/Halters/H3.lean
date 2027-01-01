import Utmost.ExemptGlue
import Utmost.Cell

/-!
# `---1LB_1RC0LD_1LD0RB_0LA0LC`: a rank with one step of the left frontier exempt

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 263,068,339) that halts from
every start (`decidability/targets/4x2-halters.md`, H3). `A`: 0 halts, 1 → 1LB.
`B`: 0 → 1RC, 1 → 0LD. `C`: 0 → 1LD, 1 → 0RB. `D`: 0 → 0LA, 1 → 0LC.

In coordinates where each cell is XORed with the parity of its position, the machine sweeps
runs back and forth and flips each run it sweeps (`decidability/targets/4x2-defects.md`,
section 1). No rank falls at every step: the obstruction is one step at the left end of the
tape, `C` on a blank with only blanks to its left, which writes a `1` there. Every
configuration of that kind halts two steps later (`C:[0]` → `D:[0]1` → `A:[0]01` → halt),
whatever the right half-tape holds, and with those configurations exempt the search finds a
rank of seven levels over side automata of two states by one. So every run halts or enters
the closed set, which is empty here, and simulation until it halts decides the machine.

The definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '---1LB_1RC0LD_1LD0RB_0LA0LC' --sweep --exempt 'C:[0].*' --lean machine
```

unchanged; the sweep rank comes out as an ordinary rank, `Rank.frontier_level` appended. The
rest proves the exempt configurations halt.
-/

namespace Decidability.M4N2.Halters.H3

/-- Standard-format TM (4, 2): `---1LB_1RC0LD_1LD0RB_0LA0LC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 2 1
    [0, 1, 1, 1]
    [0, 0]
    0x0

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `C:[0].*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 1 0x10

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 2 1 1 2 0x1 0x1 0x55 0x5 0xfffc1cbc,
  .ofPacked 4 2 2 1 2 2 0x5 0xa 0x11110505 0x4141 0x555555455555550000000a00000a0a00,
  .ofPacked 4 2 2 1 3 2 0x1 0x1 0x209054401041250101 0x209048401 0x41109144228408910224509048228a080000000000000082180000000002092082280000,
  .ofPacked 4 2 2 1 1 2 0x1 0x1 0x55 0x5 0x818,
  .ofPacked 4 2 2 1 3 2 0x1 0x1 0x520448505404050101 0x209048801 0x8a086186120a288289249262822289280000000000000000000000000000000000000000,
  .ofPacked 4 2 2 1 2 1 0x1 0x1 0x1199 0xd9 0x20020000000000,
  .ofPacked 4 2 2 1 3 1 0x1 0x1 0x83c1e0f31 0x29391 0x209040a41208188200209200a48208188200]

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

open Utmost

/-- The blank. -/
abbrev O : Fin 2 := 0

/-- `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 2) := List.replicate k O

/-- `C` on a blank with only blanks to its left halts in three steps. -/
theorem halts_C (k : Nat) (r : List (Fin 2)) : HaltsFrom machine 2 ⟨zeros k, O, r⟩ := by
  refine ⟨3, ?_⟩
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => rfl

/-- Every configuration in a class of `machineExempt` (`C:[0].*`) halts. -/
theorem exempt_halts : ∀ (q : Fin 4) (t : Tape 2),
    (machineClosed.mark machineExempt).inN q t = true → HaltsFrom machine q t :=
  Mitm.exempt_frontierL_at (P := HaltsFrom machine) 2 []
    (Mitm.wellFormed_of_check machineClosed_check) (fun q _ _ e h => (haltsFrom_congr _ q e).2 h)
    (by decide +kernel) fun r => halts_C 0 r

/-- Run `machine` until it halts. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_halting machineClosed_check machineRank_check exempt_halts)

/-- `---1LB_1RC0LD_1LD0RB_0LA0LC` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_halting machineClosed_check machineRank_check exempt_halts

/-- `machine` is the table of code 263,068,339, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 263068339 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 263068339) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Halters.H3

#print axioms Decidability.M4N2.Halters.H3.decided
