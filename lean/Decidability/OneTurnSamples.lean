import Utmost

/-!
# `OneTurn` on six `(4, 2)` machines

`Utmost.OneTurn` decides every two-symbol machine with a single instruction
moving left that is not a loop `δ(q, 0) = (1, L, q)`, and every mirror image
of one (section 3.6 of `decidability/targets/4x2-structure.md`). The shape
with an argument of its own is the loop `δ(q, 1) = (1, L, q)`. This file runs
the test in the kernel on six `(4, 2)` machines of that shape and concludes
that each is decided from every state and every tape.

The first three are among the 4,230 orbits of this shape that the first
eleven routes of the `(4, 2)` class theorem leave; in all of them the walk
from a turn does not come back to the looping state. In the fourth and the
fifth it does, after one step and after three. The sixth,
`wallLeft`, is the mirror image of `wall`, so that the test passes on the
machine itself and not on its reflection.

Each machine has two tests: `leftB`, that it has the shape, on the mirror
image where the loop moves left; and `oneB`, the test of the family. They are
stated with the booleans of the module and not through `Family.test`, so that they depend on no more than `propext` and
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

end Decidability.OneTurnSamples
