import Utmost.Margin

/-!
Two `(2, 3)` machines decided by the margin family (`Utmost/Margin.lean`).

`1LB0LB---_2LA1RB0RB` and `1LB---0LB_2LA2RB0RB` sweep right to the first
blank, write a 2 and turn, and walk back reading cells in pairs. No closed set
with a rank was found for either: the number of turns grows with the input.
But both keep to their input: beyond it the tape only ever holds one of
finitely many words, and a visit out there returns to one of them, halts, or
is certified never to return. That is the test of `Margin`, which the kernel
evaluates here on each table, and the family's theorem then decides the
machine by a bounded simulation. The analysis that pointed here is in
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

theorem zigzag2_test : Margin.test 64 32 4096 zigzag2 = true := by decide +kernel

/-- The decider the class table files for `1LB0LB---_2LA1RB0RB`. -/
def zigzag2Decider : Fin 2 → Tape 3 → Bool := Margin.decide 4096 32 zigzag2

theorem zigzag2_decided : MachineDecidedBy zigzag2 zigzag2Decider :=
  Margin.machineDecidedBy 64 32 4096 zigzag2 zigzag2_test

theorem zigzag3_test : Margin.test 64 32 4096 zigzag3 = true := by decide +kernel

/-- The decider the class table files for `1LB---0LB_2LA2RB0RB`. -/
def zigzag3Decider : Fin 2 → Tape 3 → Bool := Margin.decide 4096 32 zigzag3

theorem zigzag3_decided : MachineDecidedBy zigzag3 zigzag3Decider :=
  Margin.machineDecidedBy 64 32 4096 zigzag3 zigzag3_test

end Decidability.M2N3.Confined
