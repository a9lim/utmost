import Utmost.Typed

/-!
# `---0LB_0LC1RC_1LA0RD_1RD1RC` is decided

One of the eight "zigzag" machines that the `(4, 2)` docket left open
(`decidability/targets/4x2-docket.md`, "The zigzags"). `A`: 0 halts,
1 → 0LB. `B`: 0 → 0LC, 1 → 1RC. `C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 1RD,
1 → 1RC.

**What it does.** Nothing of the machine's own making is ever left on the
left: every visit the head pays to a blank left margin halts or never ends,
so the margin stays blank. On the right the head leaves one of 77 words,
the longest of 11 cells, and every visit to one of them halts, never ends or
leaves another of the 77. So the machine is in the case of `Utmost.Typed`,
with margins of finitely many words on both sides. The family did not take
it at the bounds of the `(4, 2)` routes because those allow 64 words: the
test below is the same test with 128.

The certificates are what `Typed.find` gives. `decider` follows the tape
given with the margins replaced by their words.
-/

namespace Decidability.M4N2.Docket.Zigzag8

open Utmost

-- utmost lean ---0LB_0LC1RC_1LA0RD_1RD1RC --name machine
/-- Standard-format TM (4, 2): `---0LB_0LC1RC_1LA0RD_1RD1RC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

/-- The left margin: the empty word alone. -/
def left : Typed.Cert 4 2 := Typed.find 128 32 4096 machine.reflect

/-- The right margin: 77 words. -/
def right : Typed.Cert 4 2 := Typed.find 128 32 4096 machine

/-- The decider: follow the system whose margins are the two lists of
    words. -/
def decider : Fin 4 → Tape 2 → Bool := Typed.decideC 4096 left right machine

set_option maxRecDepth 100000 in
/-- Both lists are closed and their visits are what the lists say. -/
theorem test : Typed.testC 32 4096 left right machine = true := by
  decide +kernel

/-- Halting of `---0LB_0LC1RC_1LA0RD_1RD1RC` is decided from every state and
    every tape. -/
theorem decided : MachineDecidedBy machine decider :=
  Typed.decided_of_certs test

end Decidability.M4N2.Docket.Zigzag8
