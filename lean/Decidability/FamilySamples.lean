import Utmost

/-!
# The five families of the `(4, 2)` case tree, on one machine each

`Utmost.OneSided`, `Utmost.Sustained`, `Utmost.Fenced`, `Utmost.Pushdown` and
`Utmost.OneInk` each decide a family of machines read off the table
(section 3 of `decidability/targets/4x2-structure.md`). This file runs each
test in the kernel on one `(4, 2)` machine and concludes that the machine is
decided, and runs the three deciders that are not a count of steps too large
to carry out. The tests are stated with the booleans of the modules and not
through `Family.test`, so that they depend on no more than `propext` and
`Quot.sound`. No frontier cell rests on this file.
-/

namespace Decidability.FamilySamples

open Utmost

-- utmost lean 1RB---_1RC0RB_1RD1RC_1LA0RD --name oneSided
/-- Standard-format TM (4, 2): `1RB---_1RC0RB_1RD1RC_1LA0RD` -/
def oneSided : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

/-- No cycle of states of `1RB---_1RC0RB_1RD1RC_1LA0RD` moves the head left on
    balance. -/
theorem oneSided_test :
    (OneSided.noLeftB oneSided || OneSided.noLeftB oneSided.reflect) = true := by
  decide +kernel

/-- Halting of `1RB---_1RC0RB_1RD1RC_1LA0RD` is decided from every state and
    every tape. -/
theorem oneSided_decided : MachineDecidedBy oneSided (OneSided.decide oneSided) :=
  OneSided.machineDecidedBy oneSided oneSided_test

-- utmost lean 0RD1RB_0LD1LC_1RA1RD_0LB1LC --name sustained
/-- Standard-format TM (4, 2): `0RD1RB_0LD1LC_1RA1RD_0LB1LC` -/
def sustained : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | _, _ => .halt

/-- `0RD1RB_0LD1LC_1RA1RD_0LB1LC` is in no other family of the five. Over
    cells it has visited, no cycle of windows of three instructions moves the
    head right on balance. -/
theorem sustained_test :
    (Sustained.sustainB sustained 3 || Sustained.sustainB sustained.reflect 3) = true := by
  decide +kernel

/-- Halting of `0RD1RB_0LD1LC_1RA1RD_0LB1LC` is decided from every state and
    every tape. -/
theorem sustained_decided : MachineDecidedBy sustained (Sustained.decide 3 sustained) :=
  Sustained.machineDecidedBy 3 sustained sustained_test

-- utmost lean 0RD0LB_0LA0RD_---1RC_0LD0LD --name fenced
/-- Standard-format TM (4, 2): `0RD0LB_0LA0RD_---1RC_0LD0LD` -/
def fenced : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .halt
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-- `0RD0LB_0LA0RD_---1RC_0LD0LD` cannot write beyond the tape it was given,
    on either side. -/
theorem fenced_test :
    (Fenced.fenceB fenced && Fenced.fenceB fenced.reflect) = true := by
  decide +kernel

/-- Halting of `0RD0LB_0LA0RD_---1RC_0LD0LD` is decided from every state and
    every tape. -/
theorem fenced_decided : MachineDecidedBy fenced (Fenced.decide fenced) :=
  Fenced.machineDecidedBy fenced fenced_test

-- utmost lean 0RB0RC_1RD0LB_1RB0LD_1RC0RA --name pushdown
/-- Standard-format TM (4, 2): `0RB0RC_1RD0LB_1RB0LD_1RC0RA` -/
def pushdown : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

/-- Every instruction of `0RB0RC_1RD0LB_1RB0LD_1RC0RA` that moves left writes
    a blank. -/
theorem pushdown_test :
    (Pushdown.popsB pushdown || Pushdown.popsB pushdown.reflect) = true := by
  decide +kernel

/-- Halting of `0RB0RC_1RD0LB_1RB0LD_1RC0RA` is decided from every state and
    every tape. -/
theorem pushdown_decided : MachineDecidedBy pushdown (Pushdown.decide pushdown) :=
  Pushdown.machineDecidedBy pushdown pushdown_test

-- utmost lean 1RB1RA_1RB---_1RD1RC_1LC1LD --name oneInk
/-- Standard-format TM (4, 2): `1RB1RA_1RB---_1RD1RC_1LC1LD` -/
def oneInk : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-- Every instruction of `1RB1RA_1RB---_1RD1RC_1LC1LD` writes `1`. -/
theorem oneInk_test : OneInk.test oneInk = true := by decide +kernel

/-- Halting of `1RB1RA_1RB---_1RD1RC_1LC1LD` is decided from every state and
    every tape. -/
theorem oneInk_decided : MachineDecidedBy oneInk (OneInk.decide oneInk) :=
  OneInk.machineDecidedBy oneInk oneInk_test

/-- From `A` on the blank tape `1RB1RA_1RB---_1RD1RC_1LC1LD` never halts. -/
theorem oneInk_blank : ¬ HaltsFrom oneInk ⟨0, by omega⟩ Tape.blank := by
  intro h
  have := (oneInk_decided ⟨0, by omega⟩ Tape.blank).mpr h
  revert this
  decide +kernel

end Decidability.FamilySamples
