import Utmost

/-!
# The frontier decider on one machine

`Utmost.Frontier` decides every machine that never moves left twice in a row,
or never moves right twice in a row. This file runs it in the kernel on one
`(2, 3)` machine: the test that the machine qualifies, the decider's
correctness for it, one start that halts and one that does not. No frontier
cell rests on this file.
-/

namespace Decidability.FrontierSamples

open Utmost

-- utmost lean 1LB0LB---_2RA2RB1RA --name sample
/-- Standard-format TM (2, 3): `1LB0LB---_2RA2RB1RA` -/
def sample : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 2 => .halt
  | 1, 0 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

/-- Both instructions of `sample` that move left lead to `B`, which only moves right. -/
theorem sample_check : Frontier.noTwoLeftB sample = true := by decide +kernel

/-- Halting of `sample` is decided from every state and every tape. -/
theorem sample_decided : MachineDecidedBy sample (Frontier.decide sample) :=
  Frontier.machineDecidedBy sample (Frontier.noTwoLeft_of_check sample sample_check)

/-- `1LB0LB---_2RA2RB1RA` halts from `A:[1]000002` (after 33 steps). -/
theorem sample_halts :
    HaltsFrom sample ⟨0, by omega⟩ (Tape.ofList [1, 0, 0, 0, 0, 0, 2]) :=
  (sample_decided _ _).1 (by decide +kernel)

/-- `1LB0LB---_2RA2RB1RA` never halts from the blank tape. -/
theorem sample_not_halts_blank : ¬ HaltsBlank sample := by
  intro h
  have hd : Frontier.decide sample ⟨0, by omega⟩ Tape.blank = false := by decide +kernel
  have ht := (sample_decided _ _).2 h
  rw [hd] at ht
  exact Bool.false_ne_true ht

end Decidability.FrontierSamples
