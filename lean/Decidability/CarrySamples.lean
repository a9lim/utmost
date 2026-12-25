import Utmost.Carry

/-!
# The `Carry` family on four machines

`Utmost.Carry` decides the machines one of whose margins, the cells beyond
the cells a tape is given on, holds one of finitely many words or words of
finitely many types, while the cells of the other pass a request from the
head on in boundedly many ways (section 16 of
`decidability/targets/4x2-structure.md`). This file runs its test in the
kernel on four `(4, 2)` machines of that case, none of them in an earlier
family of the tree, and concludes that each is decided. For the first the
test is run a second time on tables written out, which is the check alone,
without the two searches. The tests are stated with `Carry.test` and
`Carry.testC`, not through `Family.test`, so that they depend on no more
than `propext` and `Quot.sound`. No frontier cell rests on this file.
-/

namespace Decidability.CarrySamples

open Utmost

-- utmost lean ---1LB_1RC1LA_1RD0RC_0LB1LA --name model
/-- Standard-format TM (4, 2): `---1LB_1RC1LA_1RD0RC_0LB1LA` -/
def model : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

/-- The model of section 16. The left margin is the open one: it is entered
    in `A` or `B`, each handed on as the other over a one, and the only
    answer is `C`. The right margin holds the empty word or a one. -/
theorem model_test : Carry.test model = true := by
  decide +kernel

/-- Halting of `---1LB_1RC1LA_1RD0RC_0LB1LA` is decided from every state and every tape. -/
theorem model_decided : MachineDecidedBy model (Carry.decide model) :=
  Carry.machineDecidedBy model_test

/-- What the search gives for the open margin of `model`, which is the right
    margin of its mirror image: what a cell can hold, the answers to each
    request, the states and symbols of a cell dealing with each request, and
    its ways. -/
def modelTables : Carry.Cert 4 2 :=
  ⟨[true, true],
   [[false, false, true, false], [false, false, true, false],
    [false, false, false, false], [false, false, false, false]],
   [[[true, true], [false, false], [false, true], [false, false]],
    [[false, false], [true, true], [false, true], [false, false]],
    [[false, false], [false, false], [false, false], [false, false]],
    [[false, false], [false, false], [false, false], [false, false]]],
   [[(1, 1)], [(1, 0)], [], []]⟩

/-- And for the other margin: the empty word and a one. -/
def modelSide : Typed.Cert 4 2 :=
  .margin [([], [none, none, none, none]), ([1], [none, none, none, none])]

/-- The check alone, on the mirror image. The vectors of numbers of chains
    are compared at lengths 10 and 22. -/
theorem model_testC :
    Carry.testC 32 4096 10 12 modelSide modelTables model.reflect = true := by
  decide +kernel

/-- The same conclusion from the tables written out. -/
theorem model_decidedC :
    MachineDecidedBy model
      (fun q t => Carry.decideC 4096 10 12 4096 modelSide modelTables model.reflect q t.reflect) :=
  fun q t => (Carry.decided_of_certs model_testC q t.reflect).trans (haltsFrom_reflect model q t)

-- utmost lean ---0LB_1RC1LB_1RA1RD_0LB0RC --name turned
/-- Standard-format TM (4, 2): `---0LB_1RC1LB_1RA1RD_0LB0RC` -/
def turned : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

/-- #19 of the 49 that the certificate search left open. One request, `B`,
    handed on as `B` over a one and turned at the first blank; it comes back
    as `C` or as `D`. One way, two answers. -/
theorem turned_test : Carry.test turned = true := by
  decide +kernel

/-- Halting of `---0LB_1RC1LB_1RA1RD_0LB0RC` is decided from every state and every tape. -/
theorem turned_decided : MachineDecidedBy turned (Carry.decide turned) :=
  Carry.machineDecidedBy turned_test

-- utmost lean ---0LB_1RB0RC_1LD0RB_1LA1LA --name twoWays
/-- Standard-format TM (4, 2): `---0LB_1RB0RC_1LD0RB_1LA1LA` -/
def twoWays : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

/-- `A` has two ways, (blank, `B`) and (one, `D`); `D` hands on as `A`, and
    `B` is never handed on. Two chains of each length: Lemma C′ and not
    Lemma C. -/
theorem twoWays_test : Carry.test twoWays = true := by
  decide +kernel

/-- Halting of `---0LB_1RB0RC_1LD0RB_1LA1LA` is decided from every state and every tape. -/
theorem twoWays_decided : MachineDecidedBy twoWays (Carry.decide twoWays) :=
  Carry.machineDecidedBy twoWays_test

-- utmost lean 0LB0LA_1RB1RC_1RD1LC_1LA--- --name typedSide
/-- Standard-format TM (4, 2): `0LB0LA_1RB1RC_1RD1LC_1LA---` -/
def typedSide : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .halt
  | _, _ => .halt

/-- The right margin is the open one. The left margin has no closed list of
    words: it has a typing. -/
theorem typedSide_test : Carry.test typedSide = true := by
  decide +kernel

/-- Halting of `0LB0LA_1RB1RC_1RD1LC_1LA---` is decided from every state and every tape. -/
theorem typedSide_decided : MachineDecidedBy typedSide (Carry.decide typedSide) :=
  Carry.machineDecidedBy typedSide_test

end Decidability.CarrySamples
