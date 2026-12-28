import Utmost.Trail

/-!
# The trail family on five machines

`Utmost.Trail` decides a machine from a typing of the trail its walk leaves
(`decidability/targets/4x2-trail.md`). The first three are the first three
machines of `decidability/data/4x2-core-uncertified.tsv`, core machines of
`(4, 2)` that no route accepts and no Rust certificate settles, with the
certificates that `decidability/docket4x2/trailcert.py` emits for them; the
other two are from the same file. The checks run in the kernel. The first
has its trail on the left. No frontier cell rests on this file; the Lake
target `TrailBatch` checks every machine of the file whose trail passes.

The fourth, `m3`, fails Typed's check 2 and passes the check with growth and
rank of `Utmost/Grow.lean` (`grows := true`). With the trail on the left, the
run of the visit in state `C` to a trail of type `2` (a `1` before a rest of
type `1`) makes a visit in `A` to type `1`, which may add a cell, and then a
visit in `A` to type `2`, which has no nest; Typed's `cond` refuses that.
After a growth of one cell the rest is as long as the word the visit began
with, and the second visit has rank `0`, below the `1` of the first, so the
induction on length and then rank covers it. The walk family does not take
this machine.

The fifth, `m4`, needs the strata of that check. Its trail (on the left) is a
block of `1`s, of type `0` when its length is even and `1` when odd. A visit
in `C` walks down the block and back and adds at most one cell (stratum
`0`). A visit in `B` walks down the block too, and on the way back, at each
cell, makes a visit in `C` after a visit in `B` that may have added any
number of cells. The visits in `B` are in stratum `1`, so that visit in `C`
ends whatever the length of the rest, by the induction on the stratum. No
check without strata takes it, and neither does the walk family.
-/

namespace Decidability.TrailSamples

open Utmost

/-- Standard-format TM (4, 2): `---0LB_---0LC_1LA0RD_1RD1RC` -/
def m0 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .halt
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

def m0_cert : Trail.Cert 4 2 :=
  { left := true
    btb := ⟨[[some 0, some 1], [some 0, some 2], [some 0, some 3], [some 4, some 20], [some 0, some 5], [some 0, some 6], [some 7, some 10], [some 0, some 8], [some 0, some 9], [some 11, some 12], [some 4, some 16], [some 0, some 5], [some 4, some 13], [some 4, some 14], [some 11, some 15], [some 11, some 15], [some 4, some 17], [some 18, some 19], [some 0, some 5], [some 11, some 15], [some 4, some 13]],
      [[true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false]],
      [[.halts, .halts, .halts, .never], [.halts, .halts, .returns 3 0, .never], [.halts, .returns 3 1, .returns 3 0, .never], [.returns 3 2, .returns 3 1, .returns 3 0, .never], [.halts, .halts, .returns 2 3, .never], [.halts, .returns 2 3, .returns 3 0, .never], [.returns 2 3, .returns 3 1, .returns 3 0, .never], [.halts, .halts, .returns 3 4, .never], [.halts, .returns 3 5, .returns 3 0, .never], [.returns 3 6, .returns 3 1, .returns 3 0, .never], [.returns 3 2, .returns 3 1, .returns 3 7, .never], [.halts, .halts, .returns 2 10, .never], [.returns 3 2, .returns 3 1, .returns 3 11, .never], [.returns 3 2, .returns 3 5, .returns 3 4, .never], [.returns 3 6, .returns 3 5, .returns 3 4, .never], [.returns 3 6, .returns 3 5, .returns 3 11, .never], [.returns 3 2, .returns 3 8, .returns 3 4, .never], [.returns 3 9, .returns 3 5, .returns 3 4, .never], [.halts, .halts, .returns 2 12, .never], [.returns 3 6, .returns 3 5, .returns 3 18, .never], [.returns 3 2, .returns 3 1, .returns 3 4, .never]],
      [[some 0, some 0, none, none], [some 1, none, some 0, none], [none, some 1, some 0, none], [some 2, some 1, some 0, none], [some 0, some 0, some 3, none], [some 1, none, some 0, none], [none, some 1, some 0, none], [some 0, some 0, none, none], [some 1, none, some 0, none], [none, some 1, some 0, none], [some 2, some 1, some 0, none], [some 0, some 0, none, none], [some 2, some 1, some 0, none], [some 2, some 1, some 0, none], [some 2, some 1, some 0, none], [some 2, some 1, some 0, none], [some 2, some 1, some 0, none], [some 2, some 1, some 0, none], [some 0, some 0, some 3, none], [some 2, some 1, some 0, none], [some 2, some 1, some 0, none]],
      [[true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false]]⟩
    btop := [true, true, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true]
    K := 2
    wtb := ⟨[[some 2, some 1], [some 2, some 31], [some 4, some 3], [some 4, some 25], [some 4, some 5], [some 4, some 6], [some 4, some 7], [some 8, some 24], [some 4, some 9], [some 4, some 10], [some 11, some 14], [some 4, some 12], [some 4, some 13], [some 15, some 16], [some 8, some 20], [some 4, some 9], [some 8, some 17], [some 8, some 18], [some 15, some 19], [some 15, some 19], [some 8, some 21], [some 22, some 23], [some 4, some 9], [some 15, some 19], [some 8, some 17], [some 2, some 26], [some 8, some 27], [some 8, some 28], [some 29, some 30], [some 4, some 9], [some 15, some 19], [some 2, some 32], [some 29, some 33], [some 29, some 34], [some 29, some 30]],
      [[true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false]],
      [[.escapes, .escapes, .escapes, .never], [.escapes, .escapes, .returns 3 2, .never], [.halts, .halts, .escapes, .never], [.halts, .escapes, .returns 3 4, .never], [.halts, .halts, .halts, .never], [.halts, .halts, .returns 3 4, .never], [.halts, .returns 3 5, .returns 3 4, .never], [.returns 3 6, .returns 3 5, .returns 3 4, .never], [.halts, .halts, .returns 2 7, .never], [.halts, .returns 2 7, .returns 3 4, .never], [.returns 2 7, .returns 3 5, .returns 3 4, .never], [.halts, .halts, .returns 3 8, .never], [.halts, .returns 3 9, .returns 3 4, .never], [.returns 3 10, .returns 3 5, .returns 3 4, .never], [.returns 3 6, .returns 3 5, .returns 3 11, .never], [.halts, .halts, .returns 2 14, .never], [.returns 3 6, .returns 3 5, .returns 3 15, .never], [.returns 3 6, .returns 3 9, .returns 3 8, .never], [.returns 3 10, .returns 3 9, .returns 3 8, .never], [.returns 3 10, .returns 3 9, .returns 3 15, .never], [.returns 3 6, .returns 3 12, .returns 3 8, .never], [.returns 3 13, .returns 3 9, .returns 3 8, .never], [.halts, .halts, .returns 2 16, .never], [.returns 3 10, .returns 3 9, .returns 3 22, .never], [.returns 3 6, .returns 3 5, .returns 3 8, .never], [.escapes, .returns 3 5, .returns 3 4, .never], [.returns 3 6, .returns 3 5, .returns 3 2, .never], [.returns 3 6, .returns 3 3, .returns 3 8, .never], [.returns 3 25, .returns 3 9, .returns 3 8, .never], [.halts, .halts, .returns 2 26, .never], [.returns 3 10, .returns 3 9, .returns 3 29, .never], [.escapes, .returns 3 3, .returns 3 2, .never], [.returns 3 25, .returns 3 3, .returns 3 2, .never], [.returns 3 25, .returns 3 3, .returns 3 29, .never], [.returns 3 25, .returns 3 9, .returns 3 29, .never]]⟩
    wtop := [true, true, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true] }

theorem m0_check : Trail.check m0 m0_cert = true := by
  decide +kernel

theorem m0_decided : MachineDecidedBy m0 (Trail.decide m0 m0_cert) :=
  Trail.decided m0_check

/-- Standard-format TM (4, 2): `---0LB_---0LC_1RC0LD_1LA1RD` -/
def m1 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .halt
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def m1_cert : Trail.Cert 4 2 :=
  { left := false
    btb := ⟨[[some 0, some 1], [some 2, none], [some 3, none], [some 4, some 6], [some 7, some 5], [some 2, none], [some 2, none], [none, none]],
      [[false, false, true, true], [false, false, true, false], [false, false, true, false], [false, false, true, false], [false, false, false, true], [false, false, true, false], [false, false, true, false], [false, false, false, true]],
      [[.never, .never, .never, .returns 0 1], [.never, .never, .returns 3 0, .never], [.never, .never, .returns 1 2, .never], [.never, .never, .returns 2 3, .never], [.never, .never, .never, .returns 0 6], [.never, .never, .returns 3 7, .never], [.never, .never, .returns 3 4, .never], [.never, .never, .never, .returns 0 5]],
      [[none, none, some 0, some 0], [none, none, some 0, none], [none, none, some 1, none], [none, none, some 2, none], [none, none, none, some 0], [none, none, some 0, none], [none, none, some 0, none], [none, none, none, some 0]],
      [[false, false, true, false], [false, false, true, false], [false, false, false, false], [false, false, false, false], [false, false, false, true], [false, false, true, false], [false, false, true, false], [false, false, false, true]]⟩
    btop := [true, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false]
    K := 1
    wtb := ⟨[[some 8, some 1], [some 2, none], [some 3, none], [some 4, some 6], [some 11, some 5], [some 7, none], [some 7, none], [some 3, none], [some 10, some 9], [some 7, none], [some 10, some 9], [none, none]],
      [[false, false, true, true], [false, false, true, false], [false, false, true, false], [false, false, true, false], [false, false, false, true], [false, false, true, false], [false, false, true, false], [false, false, true, false], [false, false, true, true], [false, false, true, false], [false, false, true, true], [false, false, false, true]],
      [[.never, .never, .escapes, .escapes], [.never, .never, .returns 3 8, .never], [.never, .never, .returns 1 2, .never], [.never, .never, .returns 2 3, .never], [.never, .never, .never, .returns 0 6], [.never, .never, .returns 3 11, .never], [.never, .never, .returns 3 4, .never], [.never, .never, .returns 1 7, .never], [.never, .never, .escapes, .returns 0 1], [.never, .never, .returns 3 10, .never], [.never, .never, .escapes, .returns 0 9], [.never, .never, .never, .returns 0 5]]⟩
    wtop := [true, true, true, true, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, true, true, true, true, false, false, false, false, false, true, true, false, false, false, false] }

theorem m1_check : Trail.check m1 m1_cert = true := by
  decide +kernel

theorem m1_decided : MachineDecidedBy m1 (Trail.decide m1 m1_cert) :=
  Trail.decided m1_check

/-- Standard-format TM (4, 2): `---0LB_0LA0LC_0LD0RD_1RD1LA` -/
def m2 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def m2_cert : Trail.Cert 4 2 :=
  { left := true
    btb := ⟨[[some 0, some 1], [some 11, some 2], [some 12, some 3], [some 12, some 4], [some 10, some 6], [none, none], [some 10, some 6], [none, none], [none, some 5], [none, some 7], [none, some 9], [none, some 8], [none, some 9]],
      [[true, true, true, true], [true, true, true, true], [true, true, true, true], [true, true, true, true], [true, true, true, true], [true, false, false, false], [true, true, true, true], [true, false, false, false], [false, true, false, false], [false, true, false, false], [false, false, true, false], [false, false, true, false], [false, false, true, false]],
      [[.halts, .halts, .returns 3 2, .returns 3 1], [.halts, .returns 3 3, .returns 3 0, .halts], [.returns 3 4, .returns 3 1, .returns 3 11, .halts], [.returns 3 2, .returns 3 8, .returns 3 12, .halts], [.returns 3 5, .returns 3 9, .returns 3 12, .halts], [.halts, .never, .never, .never], [.returns 3 7, .returns 3 9, .returns 3 10, .halts], [.halts, .never, .never, .never], [.never, .halts, .never, .never], [.never, .halts, .never, .never], [.never, .never, .halts, .never], [.never, .never, .halts, .never], [.never, .never, .halts, .never]],
      [[some 0, some 1, some 1, some 0], [some 2, some 2, some 0, some 1], [some 3, some 1, some 0, some 3], [some 2, some 1, some 0, some 5], [some 2, some 1, some 0, some 5], [some 4, none, none, none], [some 2, some 1, some 0, none], [none, none, none, none], [none, some 3, none, none], [none, none, none, none], [none, none, none, none], [none, none, some 2, none], [none, none, some 6, none]],
      [[true, true, false, false], [true, false, true, true], [false, true, true, true], [true, true, true, true], [true, true, true, true], [true, false, false, false], [true, true, true, true], [true, false, false, false], [false, true, false, false], [false, true, false, false], [false, false, true, false], [false, false, true, false], [false, false, true, false]]⟩
    btop := [true, true, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
    K := 3
    wtb := ⟨[[some 10, some 1], [some 29, some 2], [some 29, some 3], [some 24, some 4], [some 24, some 6], [some 29, some 12], [some 24, some 8], [none, none], [some 24, some 8], [none, none], [some 30, some 11], [some 31, some 5], [some 32, some 13], [some 28, some 15], [none, none], [some 33, some 17], [none, none], [some 24, some 18], [some 24, some 19], [some 28, some 20], [some 33, some 17], [none, none], [none, some 7], [none, some 9], [none, some 23], [none, some 14], [none, some 16], [none, some 21], [none, some 23], [none, some 22], [none, some 25], [none, some 26], [none, some 23], [none, some 27]],
      [[true, true, true, true], [true, true, true, true], [true, true, true, true], [true, true, true, true], [true, true, true, true], [true, true, true, true], [true, true, true, true], [true, false, false, false], [true, true, true, true], [true, false, false, false], [true, true, true, true], [true, true, true, true], [true, true, true, true], [true, true, true, true], [true, false, false, false], [true, true, true, true], [true, false, false, false], [true, true, true, true], [true, true, true, true], [true, true, true, true], [true, true, true, true], [true, false, false, false], [false, true, false, false], [false, true, false, false], [false, false, true, false], [false, true, false, false], [false, true, false, false], [false, true, false, false], [false, false, true, false], [false, false, true, false], [false, false, true, false], [false, false, true, false], [false, false, true, false], [false, false, true, false]],
      [[.escapes, .escapes, .escapes, .escapes], [.escapes, .escapes, .returns 3 10, .escapes], [.escapes, .returns 3 11, .returns 3 29, .escapes], [.returns 3 5, .returns 3 22, .returns 3 29, .escapes], [.returns 3 7, .returns 3 22, .returns 3 24, .escapes], [.escapes, .returns 3 25, .returns 3 31, .escapes], [.returns 3 7, .returns 3 23, .returns 3 24, .escapes], [.escapes, .never, .never, .never], [.returns 3 9, .returns 3 23, .returns 3 24, .escapes], [.escapes, .never, .never, .never], [.halts, .escapes, .escapes, .returns 3 1], [.escapes, .escapes, .returns 3 30, .halts], [.returns 3 14, .returns 3 26, .returns 3 29, .escapes], [.returns 3 16, .returns 3 22, .returns 3 32, .escapes], [.returns 3 4, .never, .never, .never], [.returns 3 7, .returns 3 23, .returns 3 28, .halts], [.halts, .never, .never, .never], [.returns 3 9, .returns 3 23, .returns 3 33, .escapes], [.returns 3 9, .returns 3 27, .returns 3 24, .escapes], [.returns 3 21, .returns 3 23, .returns 3 24, .escapes], [.returns 3 9, .returns 3 23, .returns 3 28, .halts], [.halts, .never, .never, .never], [.never, .escapes, .never, .never], [.never, .escapes, .never, .never], [.never, .never, .escapes, .never], [.never, .returns 3 3, .never, .never], [.never, .halts, .never, .never], [.never, .halts, .never, .never], [.never, .never, .escapes, .never], [.never, .never, .escapes, .never], [.never, .never, .returns 3 2, .never], [.never, .never, .halts, .never], [.never, .never, .escapes, .never], [.never, .never, .halts, .never]]⟩
    wtop := [true, true, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] }

theorem m2_check : Trail.check m2 m2_cert = true := by
  decide +kernel

theorem m2_decided : MachineDecidedBy m2 (Trail.decide m2 m2_cert) :=
  Trail.decided m2_check

/-- Standard-format TM (4, 2): `---0LB_0LC0LC_0RD1LA_1RD0LA` -/
def m3 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def m3_cert : Trail.Cert 4 2 :=
  { left := true
    btb := ⟨[[some 0, some 1], [none, some 2], [none, some 0]],
      [[true, true, true, false], [true, true, true, false], [true, true, true, false]],
      [[.halts, .returns 3 1, .returns 3 0, .never], [.returns 3 2, .returns 3 1, .halts, .never], [.returns 3 2, .halts, .returns 3 0, .never]],
      [[none, none, none, none], [none, none, none, none], [none, none, none, none]],
      [[true, false, true, false], [false, true, true, false], [true, true, false, false]]⟩
    btop := [true, true, true, true, false, false, false, true, false, false, false, true]
    K := 3
    wtb := ⟨[[some 1, some 0], [none, some 2], [none, some 3], [none, some 1]],
      [[true, true, true, false], [true, true, true, false], [true, true, true, false], [true, true, true, false]],
      [[.escapes, .escapes, .escapes, .never], [.halts, .escapes, .returns 3 1, .never], [.escapes, .returns 3 2, .halts, .never], [.returns 3 3, .halts, .escapes, .never]]⟩
    wtop := [true, true, true, true, false, false, false, true, false, false, false, true, false, false, false, true]
    grows := true
    grow := [[0, 1, 0, 2], [1, 0, 0, 2], [0, 0, 1, 2]]
    rank := [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 1, 0]]
    scale := 2 }

theorem m3_check : Trail.check m3 m3_cert = true := by
  decide +kernel

theorem m3_decided : MachineDecidedBy m3 (Trail.decide m3 m3_cert) :=
  Trail.decided m3_check

/-- Standard-format TM (4, 2): `---0LB_0LC1LB_1RD0LC_1RC1RA` -/
def m4 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

def m4_cert : Trail.Cert 4 2 :=
  { left := true
    btb := ⟨[[some 0, some 1], [none, some 0]],
      [[false, true, true, false], [false, true, true, false]],
      [[.never, .returns 2 0, .returns 3 1, .never], [.never, .returns 2 0, .returns 2 0, .never]],
      [[none, none, none, none], [none, none, none, none]],
      [[false, false, false, false], [false, false, false, false]]⟩
    btop := [true, true, true, true, true, false, true, true]
    K := 3
    wtb := ⟨[[none, some 0]],
      [[false, true, true, false]],
      [[.never, .escapes, .escapes, .never]]⟩
    wtop := [true, true, true, true]
    grows := true
    grow := [[2, 2, 1, 2], [2, 2, 1, 2]]
    rank := [[0, 0, 0, 0], [0, 0, 0, 0]]
    stratum := [[0, 1, 0, 0], [0, 1, 0, 0]] }

theorem m4_check : Trail.check m4 m4_cert = true := by
  decide +kernel

theorem m4_decided : MachineDecidedBy m4 (Trail.decide m4 m4_cert) :=
  Trail.decided m4_check

end Decidability.TrailSamples
