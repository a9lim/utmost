import Utmost

/-!
# `OneTurn` on eleven `(4, 2)` machines

`Utmost.OneTurn` decides every two-symbol machine with a single instruction
moving left, unless that instruction is a loop `δ(q, 0) = (1, L, q)` and
`δ(q, 1)` writes `0`, and every mirror image of one (section 3.6 of
`decidability/targets/4x2-structure.md`). Two shapes have an argument of
their own: the loop `δ(q, 1) = (1, L, q)`, in `Utmost/OneTurn.lean`, and the
loop `δ(q, 0) = (1, L, q)` whose turn `δ(q, 1)` halts or writes `1`, in
`Utmost/TurnLoop.lean`. This file runs the test in the kernel on six `(4, 2)`
machines of the first shape and five of the second, and concludes that each
is decided from every state and every tape.

**The loop on `1`.** The first three are among the 4,230 orbits of this shape
that the first eleven routes of the `(4, 2)` class theorem leave; in all of
them the walk from a turn does not come back to the looping state. In the
fourth and the fifth it does, after one step and after three. The sixth,
`wallLeft`, is the mirror image of `wall`, so that the test passes on the
machine itself and not on its reflection.

**The loop on `0`.** `turnZeros` and `turnTail` are among the 264 orbits of
this shape that were in the core of the `(4, 2)` class theorem, under its
seventeen routes, before `one-turn` took the shape. In the first the walk
from the turn writes zeros only; in the second it writes one more `1` and
then zeros. In `turnOnes` the walk writes a `1` in every period, and in
`turnHalt` it halts. `turnLeft` is the mirror image of `turnZeros`.

Each machine has two tests: that it has the shape (`leftB` or `turnB`), on
the mirror image where the loop moves left; and `oneB`, the test of the
family. They are stated with the booleans of the module and not through
`Family.test`, so that they depend on no more than `propext` and
`Quot.sound`. The decider is a simulation for a number of steps too large to
carry out, so it is not run here. No frontier cell rests on this file.
-/

namespace Decidability.OneTurnSamples

open Utmost

-- utmost lean ---0LB_---0LC_---0LD_1LA1RD --name wall
/-- Standard-format TM (4, 2): `---0LB_---0LC_---0LD_1LA1RD` -/
def wall : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .halt
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .halt
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

/-- The only instruction of `---0LB_---0LC_---0LD_1LA1RD` moving right is the
    loop `δ(D, 1) = (1, R, D)`; its turn `δ(D, 0) = (1, L, A)` leads to `A`,
    which writes `0` on a `1`. -/
theorem wall_loop : OneTurn.leftB wall.reflect = true := by
  decide +kernel

theorem wall_test : (OneTurn.oneB wall || OneTurn.oneB wall.reflect) = true := by
  decide +kernel

/-- Halting of `---0LB_---0LC_---0LD_1LA1RD` is decided from every state and every tape. -/
theorem wall_decided : MachineDecidedBy wall (OneTurn.decide wall) :=
  OneTurn.machineDecidedBy wall wall_test

-- utmost lean ---0LB_1LC1LA_1LD1RC_1LA0LB --name open1
/-- Standard-format TM (4, 2): `---0LB_1LC1LA_1LD1RC_1LA0LB` -/
def open1 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

/-- The only instruction of `---0LB_1LC1LA_1LD1RC_1LA0LB` moving right is the
    loop `δ(C, 1) = (1, R, C)`. -/
theorem open1_loop : OneTurn.leftB open1.reflect = true := by
  decide +kernel

theorem open1_test : (OneTurn.oneB open1 || OneTurn.oneB open1.reflect) = true := by
  decide +kernel

/-- Halting of `---0LB_1LC1LA_1LD1RC_1LA0LB` is decided from every state and every tape. -/
theorem open1_decided : MachineDecidedBy open1 (OneTurn.decide open1) :=
  OneTurn.machineDecidedBy open1 open1_test

-- utmost lean ---1LB_1LC1RB_0LD0LD_1LA0LB --name open2
/-- Standard-format TM (4, 2): `---1LB_1LC1RB_0LD0LD_1LA0LB` -/
def open2 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

/-- The only instruction of `---1LB_1LC1RB_0LD0LD_1LA0LB` moving right is the
    loop `δ(B, 1) = (1, R, B)`. -/
theorem open2_loop : OneTurn.leftB open2.reflect = true := by
  decide +kernel

theorem open2_test : (OneTurn.oneB open2 || OneTurn.oneB open2.reflect) = true := by
  decide +kernel

/-- Halting of `---1LB_1LC1RB_0LD0LD_1LA0LB` is decided from every state and every tape. -/
theorem open2_decided : MachineDecidedBy open2 (OneTurn.decide open2) :=
  OneTurn.machineDecidedBy open2 open2_test

-- utmost lean 0LB0LA_0LC1LD_1LA---_1LB1RD --name eatOne
/-- Standard-format TM (4, 2): `0LB0LA_0LC1LD_1LA---_1LB1RD` -/
def eatOne : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

/-- The only instruction of `0LB0LA_0LC1LD_1LA---_1LB1RD` moving right is the
    loop `δ(D, 1) = (1, R, D)`; the walk from its turn, `B` then `D`, is back
    in the loop after one step. -/
theorem eatOne_loop : OneTurn.leftB eatOne.reflect = true := by
  decide +kernel

theorem eatOne_test : (OneTurn.oneB eatOne || OneTurn.oneB eatOne.reflect) = true := by
  decide +kernel

/-- Halting of `0LB0LA_0LC1LD_1LA---_1LB1RD` is decided from every state and every tape. -/
theorem eatOne_decided : MachineDecidedBy eatOne (OneTurn.decide eatOne) :=
  OneTurn.machineDecidedBy eatOne eatOne_test

-- utmost lean ---1LB_---1LC_0LA1LD_1LA1RD --name eatThree
/-- Standard-format TM (4, 2): `---1LB_---1LC_0LA1LD_1LA1RD` -/
def eatThree : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .halt
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

/-- The only instruction of `---1LB_---1LC_0LA1LD_1LA1RD` moving right is the
    loop `δ(D, 1) = (1, R, D)`; the walk from its turn, `A`, `B`, `C`, `D`, is
    back in the loop after three steps. -/
theorem eatThree_loop : OneTurn.leftB eatThree.reflect = true := by
  decide +kernel

theorem eatThree_test : (OneTurn.oneB eatThree || OneTurn.oneB eatThree.reflect) = true := by
  decide +kernel

/-- Halting of `---1LB_---1LC_0LA1LD_1LA1RD` is decided from every state and every tape. -/
theorem eatThree_decided : MachineDecidedBy eatThree (OneTurn.decide eatThree) :=
  OneTurn.machineDecidedBy eatThree eatThree_test

-- utmost lean ---0RB_---0RC_---0RD_1RA1LD --name wallLeft
/-- Standard-format TM (4, 2): `---0RB_---0RC_---0RD_1RA1LD` -/
def wallLeft : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .halt
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .halt
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-- The only instruction of `---0RB_---0RC_---0RD_1RA1LD` moving left is the
    loop `δ(D, 1) = (1, L, D)`. -/
theorem wallLeft_loop : OneTurn.leftB wallLeft = true := by
  decide +kernel

theorem wallLeft_test : OneTurn.oneB wallLeft = true :=
  OneTurn.oneB_of_leftB wallLeft_loop

/-- Halting of `---0RB_---0RC_---0RD_1RA1LD` is decided from every state and
    every tape, by a decider run on the machine itself. -/
theorem wallLeft_decided : MachineDecidedBy wallLeft (OneTurn.decideLeft wallLeft) :=
  OneTurn.machineDecidedBy_left wallLeft wallLeft_test

/-! ## The loop on `0` with a turn that writes `1` -/

-- utmost lean ---0LB_---0LC_0LD0LB_1RD1LA --name turnZeros
/-- Standard-format TM (4, 2): `---0LB_---0LC_0LD0LB_1RD1LA` -/
def turnZeros : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .halt
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

/-- The only instruction of `---0LB_---0LC_0LD0LB_1RD1LA` moving right is the
    loop `δ(D, 0) = (1, R, D)`; its turn `δ(D, 1) = (1, L, A)` writes `1`, and
    the walk from it, `A`, `B`, `C`, `B`, …, writes zeros only, so each round
    leaves the nearest `1` one cell further. -/
theorem turnZeros_shape : OneTurn.turnB turnZeros.reflect = true := by
  decide +kernel

theorem turnZeros_test : (OneTurn.oneB turnZeros || OneTurn.oneB turnZeros.reflect) = true := by
  decide +kernel

/-- Halting of `---0LB_---0LC_0LD0LB_1RD1LA` is decided from every state and every tape. -/
theorem turnZeros_decided : MachineDecidedBy turnZeros (OneTurn.decide turnZeros) :=
  OneTurn.machineDecidedBy turnZeros turnZeros_test

-- utmost lean ---0LB_0LA1LC_0LD0LC_1RD1LB --name turnTail
/-- Standard-format TM (4, 2): `---0LB_0LA1LC_0LD0LC_1RD1LB` -/
def turnTail : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

/-- The only instruction of `---0LB_0LA1LC_0LD0LC_1RD1LB` moving right is the
    loop `δ(D, 0) = (1, R, D)`; its turn `δ(D, 1) = (1, L, B)` writes `1`, and
    the walk from it writes `1` once more, in `B`, and then zeros for ever, in
    `C`. -/
theorem turnTail_shape : OneTurn.turnB turnTail.reflect = true := by
  decide +kernel

theorem turnTail_test : (OneTurn.oneB turnTail || OneTurn.oneB turnTail.reflect) = true := by
  decide +kernel

/-- Halting of `---0LB_0LA1LC_0LD0LC_1RD1LB` is decided from every state and every tape. -/
theorem turnTail_decided : MachineDecidedBy turnTail (OneTurn.decide turnTail) :=
  OneTurn.machineDecidedBy turnTail turnTail_test

-- utmost lean ---0LB_---0LC_---1LD_1RD1LA --name turnOnes
/-- Standard-format TM (4, 2): `---0LB_---0LC_---1LD_1RD1LA` -/
def turnOnes : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .halt
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .halt
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

/-- The only instruction of `---0LB_---0LC_---1LD_1RD1LA` moving right is the
    loop `δ(D, 0) = (1, R, D)`; its turn `δ(D, 1) = (1, L, A)` writes `1`, and
    the walk from it, `A`, `B`, `C`, `D`, `A`, …, writes a `1` in every period,
    so every round leaves the nearest `1` close by. -/
theorem turnOnes_shape : OneTurn.turnB turnOnes.reflect = true := by
  decide +kernel

theorem turnOnes_test : (OneTurn.oneB turnOnes || OneTurn.oneB turnOnes.reflect) = true := by
  decide +kernel

/-- Halting of `---0LB_---0LC_---1LD_1RD1LA` is decided from every state and every tape. -/
theorem turnOnes_decided : MachineDecidedBy turnOnes (OneTurn.decide turnOnes) :=
  OneTurn.machineDecidedBy turnOnes turnOnes_test

-- utmost lean ---0LB_1RB1LC_0LD---_0LA1LD --name turnHalt
/-- Standard-format TM (4, 2): `---0LB_1RB1LC_0LD---_0LA1LD` -/
def turnHalt : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-- The only instruction of `---0LB_1RB1LC_0LD---_0LA1LD` moving right is the
    loop `δ(B, 0) = (1, R, B)`; its turn `δ(B, 1) = (1, L, C)` writes `1`, and
    the walk from it halts at once, `C` on a `1`. -/
theorem turnHalt_shape : OneTurn.turnB turnHalt.reflect = true := by
  decide +kernel

theorem turnHalt_test : (OneTurn.oneB turnHalt || OneTurn.oneB turnHalt.reflect) = true := by
  decide +kernel

/-- Halting of `---0LB_1RB1LC_0LD---_0LA1LD` is decided from every state and every tape. -/
theorem turnHalt_decided : MachineDecidedBy turnHalt (OneTurn.decide turnHalt) :=
  OneTurn.machineDecidedBy turnHalt turnHalt_test

-- utmost lean ---0RB_---0RC_0RD0RB_1LD1RA --name turnLeft
/-- Standard-format TM (4, 2): `---0RB_---0RC_0RD0RB_1LD1RA` -/
def turnLeft : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .halt
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

/-- The only instruction of `---0RB_---0RC_0RD0RB_1LD1RA` moving left is the
    loop `δ(D, 0) = (1, L, D)`, and its turn `δ(D, 1) = (1, R, A)` writes
    `1`. -/
theorem turnLeft_shape : OneTurn.turnB turnLeft = true := by
  decide +kernel

theorem turnLeft_test : OneTurn.oneB turnLeft = true :=
  OneTurn.oneB_of_turnB turnLeft_shape

/-- Halting of `---0RB_---0RC_0RD0RB_1LD1RA` is decided from every state and
    every tape, by a decider run on the machine itself. -/
theorem turnLeft_decided : MachineDecidedBy turnLeft (OneTurn.decideLeft turnLeft) :=
  OneTurn.machineDecidedBy_left turnLeft turnLeft_test

end Decidability.OneTurnSamples
