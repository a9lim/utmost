import Utmost

/-!
# The window test on three machines

`Utmost.Window` decides every machine that passes a window test, for a window
of any size, or whose mirror image does. This file runs the test in the kernel
on three `(2, 3)` machines, one for each of the three smallest windows, and
states what follows for each. No frontier cell rests on this file.

The deciders are `Crossing.decide` with the bound the lemma gives, which is
far too large to run; nothing here evaluates one.
-/

namespace Decidability.WindowSamples

open Utmost

-- utmost lean 1LA1RA0RB_2LA---2RB --name oneCell
/-- Standard-format TM (2, 3): `1LA1RA0RB_2LA---2RB` -/
def oneCell : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .halt
  | 1, 2 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-- `1LA1RA0RB_2LA---2RB` passes the one-cell test. -/
theorem oneCell_test : Window.cell.test oneCell = true := by decide +kernel

/-- Halting of `1LA1RA0RB_2LA---2RB` is decided from every state and every tape. -/
theorem oneCell_decided : MachineDecidedBy oneCell (Window.cell.decide oneCell) :=
  Window.cell.sound oneCell oneCell_test

-- utmost lean 0LA---1RB_2RA1LB0LB --name radius1
/-- Standard-format TM (2, 3): `0LA---1RB_2RA1LB0LB` -/
def radius1 : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .halt
  | 0, 2 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 2 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

/-- `0LA---1RB_2RA1LB0LB` passes the window test at radius 1. It does not pass
    the one-cell test in either direction. -/
theorem radius1_test : (Window.radius 1).test radius1 = true := by decide +kernel

theorem radius1_not_oneCell : Window.cell.test radius1 = false := by decide +kernel

/-- Halting of `0LA---1RB_2RA1LB0LB` is decided from every state and every tape. -/
theorem radius1_decided : MachineDecidedBy radius1 ((Window.radius 1).decide radius1) :=
  (Window.radius 1).sound radius1 radius1_test

-- utmost lean ---0LB1LA_1RA1RB0RB --name radius2
/-- Standard-format TM (2, 3): `---0LB1LA_1RA1RB0RB` -/
def radius2 : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 2 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-- `---0LB1LA_1RA1RB0RB` passes the window test at radius 2. It does not pass
    at radius 1 in either direction. -/
theorem radius2_test : (Window.radius 2).test radius2 = true := by decide +kernel

theorem radius2_not_radius1 : (Window.radius 1).test radius2 = false := by decide +kernel

/-- Halting of `---0LB1LA_1RA1RB0RB` is decided from every state and every tape. -/
theorem radius2_decided : MachineDecidedBy radius2 ((Window.radius 2).decide radius2) :=
  (Window.radius 2).sound radius2 radius2_test

end Decidability.WindowSamples
