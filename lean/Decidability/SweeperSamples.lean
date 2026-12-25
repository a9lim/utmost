import Utmost.Sweeper

/-!
# The `Sweep` family on four machines

`Utmost.Sweeper` decides the machines one of whose margins holds finitely
many words while the other holds a block `x uᴸ y` that every visit changes by
a bounded amount (section 23.3 of `decidability/targets/4x2-structure.md`).
This file runs its test in the kernel on four `(4, 2)` machines of the core
of the class, drawn from the 12,670 that the tool `examples/multipliers.rs`
gives to `Sweep`, one for each way a rule of a block ends, and concludes that
each is decided. With the tool's period of 12 cells the search finds, on
each, 36 words and 12 blocks for one side and the empty word alone for the
other. The family tries shorter periods first, and what it checks here is
smaller: 12 words and 4 blocks with period 4 for `plain` and `shrinking`,
6 words and 2 blocks with period 2 for `beyond` and `before`. The tests are
stated with `Sweeper.test` and not through `Family.test`, so that they depend
on no more than `propext` and `Quot.sound`. No frontier cell rests on this
file.
-/

namespace Decidability.SweeperSamples

open Utmost

-- utmost lean ---1LB_1LC---_1RD0LA_1RC0LD --name plain
/-- Standard-format TM (4, 2): `---1LB_1LC---_1RD0LA_1RC0LD` -/
def plain : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-- The left margin holds a block of ones. A visit in state `D` sweeps to its end
    and back and leaves it one cell longer; in the other states it halts on the
    first cell. The right margin stays blank. -/
theorem plain_test : Sweeper.test Sweeper.periods 72 60000 plain = true := by
  decide +kernel

/-- Halting of `---1LB_1LC---_1RD0LA_1RC0LD` is decided from every state and
    every tape. -/
theorem plain_decided :
    MachineDecidedBy plain (Sweeper.decide Sweeper.periods 72 60000 plain) :=
  Sweeper.machineDecidedBy Sweeper.periods 72 60000 plain plain_test

-- utmost lean 0LB0LC_1RB0LD_1LB---_1RA0LB --name beyond
/-- Standard-format TM (4, 2): `0LB0LC_1RB0LD_1LB---_1RA0LB` -/
def beyond : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

/-- The left margin holds a block of ones. In the states `B` and `D` a visit
    either comes back with the block one cell longer or never comes back,
    according to the parity of the number of cells of the block: it runs off the
    end of the block for ever, and the rule's certificate is a stretch of the
    visit that comes round beyond the repeated stretch (`End.beyond`). -/
theorem beyond_test : Sweeper.test Sweeper.periods 72 60000 beyond = true := by
  decide +kernel

/-- Halting of `0LB0LC_1RB0LD_1LB---_1RA0LB` is decided from every state and
    every tape. -/
theorem beyond_decided :
    MachineDecidedBy beyond (Sweeper.decide Sweeper.periods 72 60000 beyond) :=
  Sweeper.machineDecidedBy Sweeper.periods 72 60000 beyond beyond_test

-- utmost lean ---1LB_1LC1RA_1RC0LD_0LA0LC --name before
/-- Standard-format TM (4, 2): `---1LB_1LC1RA_1RC0LD_0LA0LC` -/
def before : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | _, _ => .halt

/-- The left margin holds a block of ones. A visit in state `A` never comes
    back: the head goes round on the first cells of the block, and the rule's
    certificate is a configuration that repeats before the repeated stretch
    (`End.before`). -/
theorem before_test : Sweeper.test Sweeper.periods 72 60000 before = true := by
  decide +kernel

/-- Halting of `---1LB_1LC1RA_1RC0LD_0LA0LC` is decided from every state and
    every tape. -/
theorem before_decided :
    MachineDecidedBy before (Sweeper.decide Sweeper.periods 72 60000 before) :=
  Sweeper.machineDecidedBy Sweeper.periods 72 60000 before before_test

-- utmost lean 0LB---_1LC0RD_1LD1LB_0LA1RB --name shrinking
/-- Standard-format TM (4, 2): `0LB---_1LC0RD_1LD1LB_0LA1RB` -/
def shrinking : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-- The right margin holds a block of ones, which a visit leaves one cell
    longer or two cells shorter. Where the answer by the rule would be a word
    too short for a block, the visit is followed directly: these rows have a
    hint for the counter `1` and use the rule from the counter `2` on. -/
theorem shrinking_test : Sweeper.test Sweeper.periods 72 60000 shrinking = true := by
  decide +kernel

/-- Halting of `0LB---_1LC0RD_1LD1LB_0LA1RB` is decided from every state and
    every tape. -/
theorem shrinking_decided :
    MachineDecidedBy shrinking (Sweeper.decide Sweeper.periods 72 60000 shrinking) :=
  Sweeper.machineDecidedBy Sweeper.periods 72 60000 shrinking shrinking_test

end Decidability.SweeperSamples
