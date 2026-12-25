import Utmost

/-!
# Two families read off the table, on one machine each

`Utmost.FirstVisit` decides the machines that turn only on cells they have
not visited, and `Utmost.Absorb` those whose head the blank tape never gives
back. This file runs each test in the kernel on one `(2, 3)` machine and, for
the second, the decider on two starts. No frontier cell rests on this file.
-/

namespace Decidability.StructureSamples

open Utmost

-- utmost lean 1LA---1LB_2LB2RB2LA --name turns
/-- Standard-format TM (2, 3): `1LA---1LB_2LB2RB2LA` -/
def turns : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .halt
  | 0, 2 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

/-- In `1LA---1LB_2LB2RB2LA` no instruction that moves right is in a state a
    move left leads to and on a blank or a symbol a move right writes: the
    mirror image of the machine passes the first-visit test. -/
theorem turns_test : FirstVisit.family.test turns = true := by decide +kernel

/-- Halting of `1LA---1LB_2LB2RB2LA` is decided from every state and every tape. -/
theorem turns_decided : MachineDecidedBy turns (FirstVisit.decide turns) :=
  FirstVisit.family.sound turns turns_test

-- utmost lean 1LA---2RB_1RB2RB2LA --name soaked
/-- Standard-format TM (2, 3): `1LA---2RB_1RB2RB2LA` -/
def soaked : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .halt
  | 0, 2 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

/-- Both sides of `1LA---2RB_1RB2RB2LA` soak up the head: `A` runs left over
    blanks for ever and `B` runs right. -/
theorem soaked_test : Absorb.family.test soaked = true := by decide +kernel

/-- Halting of `1LA---2RB_1RB2RB2LA` is decided from every state and every tape. -/
theorem soaked_decided : MachineDecidedBy soaked (Absorb.decide soaked) :=
  Absorb.family.sound soaked soaked_test

/-- `1LA---2RB_1RB2RB2LA` halts from `B:[0]2` (after 3 steps). -/
theorem soaked_halts : HaltsFrom soaked ⟨1, by omega⟩ (Tape.ofList [0, 2]) :=
  (soaked_decided _ _).1 (by decide +kernel)

/-- `1LA---2RB_1RB2RB2LA` never halts from the blank tape. -/
theorem soaked_not_halts_blank : ¬ HaltsBlank soaked := by
  intro h
  have hd : Absorb.decide soaked ⟨0, by omega⟩ Tape.blank = false := by decide +kernel
  have ht := (soaked_decided _ _).2 h
  rw [hd] at ht
  exact Bool.false_ne_true ht

end Decidability.StructureSamples
