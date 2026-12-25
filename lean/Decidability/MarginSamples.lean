import Utmost.Margin

/-!
# The `Margin` family on three machines

`Utmost.Margin` decides the machines whose margins, the cells beyond the
cells a tape is given on, hold one of finitely many words (section 10 of
`decidability/targets/4x2-structure.md`). This file runs its test in the
kernel on three `(4, 2)` machines of that case, none of them in an earlier
family of the tree, and concludes that each is decided. The tests are stated
with `Margin.test` and not through `Family.test`, so that they depend on no
more than `propext` and `Quot.sound`. No frontier cell rests on this file.
-/

namespace Decidability.MarginSamples

open Utmost

-- utmost lean ---0LB_0LA0RD_1RB1RA_1LC0RD --name small
/-- Standard-format TM (4, 2): `---0LB_0LA0RD_1RB1RA_1LC0RD` -/
def small : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

/-- Two words on each side, the empty one and `1`. On the right the visits of
    `1` in the states `B` and `D` never end, by the certificate `loopB _ 1 3 1`:
    three steps bring the same zipper back one cell further out. -/
theorem small_test : Margin.test 64 32 4096 small = true := by
  decide +kernel

/-- Halting of `---0LB_0LA0RD_1RB1RA_1LC0RD` is decided from every state and
    every tape. -/
theorem small_decided : MachineDecidedBy small (Margin.decide 4096 32 small) :=
  Margin.machineDecidedBy 64 32 4096 small small_test

-- utmost lean ---0LB_1RB0RD_1LA---_1LC1RC --name medium
/-- Standard-format TM (4, 2): `---0LB_1RB0RD_1LA---_1LC1RC` -/
def medium : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

/-- Nine words on the right and ten on the left, of up to five cells. -/
theorem medium_test : Margin.test 64 32 4096 medium = true := by
  decide +kernel

/-- Halting of `---0LB_1RB0RD_1LA---_1LC1RC` is decided from every state and
    every tape. -/
theorem medium_decided : MachineDecidedBy medium (Margin.decide 4096 32 medium) :=
  Margin.machineDecidedBy 64 32 4096 medium medium_test

-- utmost lean 1RB---_1RD0RA_0LD0LC_1LC0LA --name large
/-- Standard-format TM (4, 2): `1RB---_1RD0RA_0LD0LC_1LC0LA` -/
def large : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

/-- Sixty words on the right, three on the left: the largest table among 1,918
    machines of the case in a random sample of `(4, 2)`. -/
theorem large_test : Margin.test 64 32 4096 large = true := by
  decide +kernel

/-- Halting of `1RB---_1RD0RA_0LD0LC_1LC0LA` is decided from every state and
    every tape. -/
theorem large_decided : MachineDecidedBy large (Margin.decide 4096 32 large) :=
  Margin.machineDecidedBy 64 32 4096 large large_test

end Decidability.MarginSamples
