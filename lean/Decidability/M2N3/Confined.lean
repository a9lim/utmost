import Utmost.Typed

/-!
Two `(2, 3)` machines decided by their margins (`Utmost/Margin.lean`,
`Utmost/Typed.lean`).

`1LB0LB---_2LA1RB0RB` and `1LB---0LB_2LA2RB0RB` sweep right to the first
blank, write a 2 and turn, and walk back reading cells in pairs. No closed set
with a rank was found for either: the number of turns grows with the input.
But both keep to their input: beyond it the tape only ever holds one of
finitely many words, and a visit out there returns to one of them, halts, or
is certified never to return. The test of `Typed`, which the kernel evaluates
here on each table, finds such a table of words for each side and checks it.

The decider is `Typed`'s and not `Margin`'s. Both are sound for these
machines, but `Margin.decide` runs the machine for a number of steps
exponential in the longest word allowed, 32 cells here, and so never returns
in practice, while `Typed.decide` follows the finite system that the two
tables and the input span, and answers at once. It agrees with a plain run of
20,000 steps on every tape of at most six cells from either state (2,186
configurations a machine, 364 of them halting; an evaluation, not a
theorem). The analysis that pointed here is in
`decidability/targets/2x3-docket.md`, "The three zigzags".
-/

namespace Decidability.M2N3.Confined

open Utmost

/-- Standard-format TM (2, 3): `1LB0LB---_2LA1RB0RB` -/
def zigzag2 : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 2 => .halt
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-- Standard-format TM (2, 3): `1LB---0LB_2LA2RB0RB` -/
def zigzag3 : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 0, 2 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

theorem zigzag2_test : Typed.test 64 32 4096 zigzag2 = true := by decide +kernel

/-- The decider the class table files for `1LB0LB---_2LA1RB0RB`. -/
def zigzag2Decider : Fin 2 → Tape 3 → Bool := Typed.decide 64 32 4096 zigzag2

theorem zigzag2_decided : MachineDecidedBy zigzag2 zigzag2Decider :=
  Typed.machineDecidedBy 64 32 4096 zigzag2 zigzag2_test

theorem zigzag3_test : Typed.test 64 32 4096 zigzag3 = true := by decide +kernel

/-- The decider the class table files for `1LB---0LB_2LA2RB0RB`. -/
def zigzag3Decider : Fin 2 → Tape 3 → Bool := Typed.decide 64 32 4096 zigzag3

theorem zigzag3_decided : MachineDecidedBy zigzag3 zigzag3Decider :=
  Typed.machineDecidedBy 64 32 4096 zigzag3 zigzag3_test

end Decidability.M2N3.Confined
