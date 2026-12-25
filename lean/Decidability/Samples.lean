import Utmost

/-!
# Sample non-halting certificates

Four closed-set certificates emitted by `utmost closed … --lean` and checked by
the kernel, to show the format of `Utmost.Mitm` running end to end and what a
check costs. They prove that individual machines never halt from individual
configurations. No frontier cell rests on this file: a cell needs every machine
of its class decided on every configuration.

Each block is the tool's output unchanged; the command is in the comment above it.
-/

namespace Decidability.Samples

-- utmost closed 1LB2RA1LB_2RA---1LA --start "A:[0]" --lean ngramBouncer
-- Least closed set grown from the blank tape, window 1.
/-- Standard-format TM (2, 3): `1LB2RA1LB_2RA---1LA` -/
def ngramBouncer : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 0, 2 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 1, 1 => .halt
  | 1, 2 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def ngramBouncerClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 2 3 4 4
    [0, 3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3]
    [0, 1, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3]
    0x200231000000202203

theorem ngramBouncerClosed_check : ngramBouncerClosed.check ngramBouncer = true := by decide +kernel

/-- `1LB2RA1LB_2RA---1LA` never halts from `A:[0]`. -/
theorem ngramBouncer_not_halts :
    ¬ Utmost.HaltsFrom ngramBouncer ⟨0, by omega⟩
      ({ left := [], head := ⟨0, by omega⟩, right := [] } : Utmost.Tape 3) :=
  ngramBouncerClosed.not_halts_of_check ngramBouncer ngramBouncerClosed_check _ _ (by decide +kernel)

-- utmost closed 1LB1RB---_2RA0LB1LB --depth 0 --start "A:[0]" --lean oneStateBouncer
-- One-state left automaton; the four right states are derived from it.
/-- Standard-format TM (2, 3): `1LB1RB---_2RA0LB1LB` -/
def oneStateBouncer : Utmost.TM 2 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 0, 2 => .halt
  | 1, 0 => .step ⟨2, by omega⟩ .R ⟨0, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 2 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | _, _ => .halt

def oneStateBouncerClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 2 3 1 4
    [0, 0, 0]
    [0, 0, 1, 2, 3, 2, 2, 2, 2, 1, 2, 2]
    0x119031

theorem oneStateBouncerClosed_check : oneStateBouncerClosed.check oneStateBouncer = true := by decide +kernel

/-- `1LB1RB---_2RA0LB1LB` never halts from `A:[0]`. -/
theorem oneStateBouncer_not_halts :
    ¬ Utmost.HaltsFrom oneStateBouncer ⟨0, by omega⟩
      ({ left := [], head := ⟨0, by omega⟩, right := [] } : Utmost.Tape 3) :=
  oneStateBouncerClosed.not_halts_of_check oneStateBouncer oneStateBouncerClosed_check _ _ (by decide +kernel)

-- utmost closed 1LB---_1RC0LB_1RB1RA --depth 0 --start "A:[0]" --lean parityBouncer
-- Turns on the parity of a run of 1s, which no window sees; the derived right
-- automaton carries the parity.
/-- Standard-format TM (3, 2): `1LB---_1RC0LB_1RB1RA` -/
def parityBouncer : Utmost.TM 3 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

def parityBouncerClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 3 2 1 5
    [0, 0]
    [0, 1, 1, 2, 3, 4, 2, 4, 4, 4]
    0x271ac01

theorem parityBouncerClosed_check : parityBouncerClosed.check parityBouncer = true := by decide +kernel

/-- `1LB---_1RC0LB_1RB1RA` never halts from `A:[0]`. -/
theorem parityBouncer_not_halts :
    ¬ Utmost.HaltsFrom parityBouncer ⟨0, by omega⟩
      ({ left := [], head := ⟨0, by omega⟩, right := [] } : Utmost.Tape 2) :=
  parityBouncerClosed.not_halts_of_check parityBouncer parityBouncerClosed_check _ _ (by decide +kernel)

-- utmost closed 0LB0LC_1RD1LA_1RC0LA_1RB--- --experiments 2 --max-states 40 --lean learned42
-- A learned 26-state left automaton and 16 derived right states: 3,328 classes,
-- the size the larger (4,2) certificates run to.
/-- Standard-format TM (4, 2): `0LB0LC_1RD1LA_1RC0LA_1RB---` -/
def learned42 : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .halt
  | _, _ => .halt

def learned42Closed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 26 16
    [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 1, 10, 11, 10, 12, 13, 4, 5, 14, 0, 15, 16, 6, 7, 17, 18, 19, 18, 9, 7, 20, 3, 21, 22, 12, 9, 23, 10, 21, 19, 15, 2, 16, 10, 8, 7, 24, 25, 23, 18, 25]
    [0, 1, 2, 3, 4, 5, 6, 7, 2, 3, 2, 3, 8, 9, 10, 11, 6, 7, 12, 11, 13, 11, 11, 11, 14, 15, 10, 11, 12, 11, 11, 11]
    0x33000500370005000500330033000000330005013f0005000500370033000000330037007700050005003300330000003300370077000500051077003300000033000500370005000500330033000000330005013f000500050037003300000033000500370005000500330033000000330005013f00050005003700330000013b0005433f00050005013f0037000000330005003700050005003300330000003300370077000500050033003300000033013f047700050005003300330000003300050037000500050077003300000033007710770037004500330033000000330005013f0005000500370033000000330005013f000500050037003300000033000521bf0005000500770033000000330005013f00050005003700330000013b0005433f00050005013f00330000003300370077000500050033003300000033000521bf000500050077003300000033003700770005000500330033000000330005013f0005000500370033000000330005013f000500050037003300000033013f0477000500050033003300000033000521bf0005000500770033

theorem learned42Closed_check : learned42Closed.check learned42 = true := by decide +kernel

end Decidability.Samples
