import Utmost.Typed

/-!
# The `Typed` family on three machines

`Utmost.Typed` decides the machines each of whose margins, the cells beyond
the cells a tape is given on, holds one of finitely many words or words of
finitely many types that fix how they answer the head (section 11 of
`decidability/targets/4x2-structure.md`). This file runs its test in the
kernel on three `(4, 2)` machines of that case, none of them in an earlier
family of the tree, and concludes that each is decided. For the first the
test is run a second time on a table and a typing written out, which is the
check alone, without the search. The tests are stated with `Typed.test` and
`Typed.testC`, not through `Family.test`, so that they depend on no more than
`propext` and `Quot.sound`. No frontier cell rests on this file.
-/

namespace Decidability.TypedSamples

open Utmost

-- utmost lean ---0LB_1LB0LC_0LD0RC_0RB1RA --name small
/-- Standard-format TM (4, 2): `---0LB_1LB0LC_0LD0RC_0RB1RA` -/
def small : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

/-- On the left one word, the empty one. On the right a typing with two types:
    the type of a word is its first cell. -/
theorem small_test : Typed.test 64 32 4096 small = true := by
  decide +kernel

/-- Halting of `---0LB_1LB0LC_0LD0RC_0RB1RA` is decided from every state and every tape. -/
theorem small_decided : MachineDecidedBy small (Typed.decide 64 32 4096 small) :=
  Typed.machineDecidedBy 64 32 4096 small small_test

/-- What the search gives for the right side of `small`: the typing, with
    its nests and its level visits. -/
def smallRight : Typed.Cert 4 2 :=
  .typed
    ⟨[[some 0, some 1], [some 0, some 1]],
     [[true, true, true, false], [true, true, true, false]],
     [[.halts, .returns 1 1, .returns 3 0, .never],
      [.returns 1 0, .returns 2 0, .returns 1 1, .never]],
     [[some 0, some 0, some 0, none], [some 0, some 0, none, none]],
     [[true, false, true, false], [true, true, false, false]]⟩
    [true, true]

/-- And for the left side: the empty word, whose visits in the states `B`
    and `C` never end. -/
def smallLeft : Typed.Cert 4 2 :=
  .margin [([], [none, some (0, 1, 0), some (4, 1, 0), none])]

/-- The check alone, on what is written out above. -/
theorem small_check : Typed.testC 32 4096 smallLeft smallRight small = true := by
  decide +kernel

theorem small_decided_by_check :
    MachineDecidedBy small (Typed.decideC 4096 smallLeft smallRight small) :=
  Typed.decided_of_certs small_check

-- utmost lean ---0LC_1LA1RD_1RB1LB_1LC1RB --name seven
/-- Standard-format TM (4, 2): `---0LC_1LA1RD_1RB1LB_1LC1RB` -/
def seven : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-- On the left two words. On the right a typing with seven types. -/
theorem seven_test : Typed.test 64 32 4096 seven = true := by
  decide +kernel

/-- Halting of `---0LC_1LA1RD_1RB1LB_1LC1RB` is decided from every state and every tape. -/
theorem seven_decided : MachineDecidedBy seven (Typed.decide 64 32 4096 seven) :=
  Typed.machineDecidedBy 64 32 4096 seven seven_test

-- utmost lean 1LD---_1LA1RC_1RA0RB_0RB0LD --name both
/-- Standard-format TM (4, 2): `1LD---_1LA1RC_1RA0RB_0RB0LD` -/
def both : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

/-- A typing on each side: ten types on the right, two on the left. -/
theorem both_test : Typed.test 64 32 4096 both = true := by
  decide +kernel

/-- Halting of `1LD---_1LA1RC_1RA0RB_0RB0LD` is decided from every state and every tape. -/
theorem both_decided : MachineDecidedBy both (Typed.decide 64 32 4096 both) :=
  Typed.machineDecidedBy 64 32 4096 both both_test

end Decidability.TypedSamples
