import Decidability.M4N2.Heavy.Wall
import Decidability.M4N2.Heavy.Depth
import Utmost.Cell

/-!
# `---0LB_1RC0LD_0RB1RB_1LB0LA` (#29): decided by simulation, given that its excursions stay bounded

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 69,940,772), with its frontier on the
left and its step potential heavy on the right. This module works with the reflected table
`---0RB_1LC0RD_0LB1LB_1RB0RA` (`machine`), whose frontier is on the right as in `Heavy/H44.lean`, and
turns the result around with `machineDecidedBy_reflect` (`decided_of_depth`).

The unconditional proof in `Heavy/H29/Decided.lean` uses right scans of the original table.
It reuses the table and code equality here and bypasses the depth hypothesis.

**The reduction.** `Utmost.HeavyReturn.reaches_left_walk` with the low-cell certificate (`cond`),
the walkers off the left end (`B` on a blank writes a 1 and steps left into `C`, and `C` on a blank keeps it and steps left into `B`, for ever: the closed set `machineClosed`), and
`hret`, which `Wall.hret_of_exc` gets from `exc_of_depth`: from every state a right move enters,
on any tape, the run halts or comes back left of its start. That in turn follows, by the step
potential on the frontier side (`frontierCert`, `Depth.exc_of_depth`), from `Depth`: until it
halts or comes back, the excursion stays left of some cell.

**`Depth` is open, and no constant bound holds** (`decidability/targets/4x2-heavy-depth.md` §6).
An earlier form of `Depth` bounded the excursion by 12 cells past the tape's right end, which
is false: on the reflected table, `0111101011110000101001` (22 cells) entered in `D` reaches 13 cells past it before halting. Over every word ending in 1
and every entry state (the most is 7 from 5 to 9 cells, 12 from 10 to 21 and 13 from 22 to 26, `docket4x2/depth/depthscan.c`), the depth
grows slowly with the word, like a counter's digit count, so the hypothesis now asks only for
some bound per start, which is what `Depth.exc_of_depth` takes.

**The excursions.** `A`: 0 halts, 1 → 0RB. `B`: 0 → 1LC, 1 → 0RD. `C`: 0 → 0LB, 1 → 1LB. `D`: 0 → 1RB, 1 → 0RA
(reflected). Followed on `B` alone it is a pointer system: on a 0 it writes a 1 and jumps two
cells left; on `10` it writes `01` and jumps two right; on `111` it writes `000` and jumps three
right; on `110` it halts. Pairing the cells from the pointer's parity, a pair `(x, y)` is the digit
`x + 2y`: a visit adds 1 to the pointer's digit and moves left (new digit 1 or 3) or right (new
digit 2), so between the `111` steps every step raises one digit and the pointer passes each pair
boundary rightward at most once; a `111` step shifts the pairing by one cell. No measure across
those shifts is known.

The theorems use `propext` and `Quot.sound` at most.
-/

namespace Decidability.M4N2.Heavy.H29

open Utmost Wall

/-- Standard-format TM (4, 2): `---0RB_1LC0RD_0LB1LB_1RB0RA`, #29 reflected -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

/-- The closed set: `B` or `C` on a blank with a blank left half (two left classes, blank and
    not; one right class). -/
def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 2 1 [0, 1, 1, 1] [0, 0] 20

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

theorem cond : LowCell.Cond machine := by decide

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- `B` and `C` on a blank with nothing to their left are in the closed set, whatever lies to
    their right. -/
theorem closed_BC (q : Fin 4) (hq : q = sB ∨ q = sC) (r : List (Fin 2)) :
    Rank.settled machineClosed (.running q ⟨[], blank 2, r⟩ : Config 4 2) = true := by
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR r < 1 := machineClosed.classR_lt hR hdR r
  have key : ∀ c : Fin 1, machineClosed.nonhalt 0 1 0 c.val = true ∧
      machineClosed.nonhalt 0 2 0 c.val = true := by decide +kernel
  rcases hq with rfl | rfl
  · exact (key ⟨_, hr⟩).1
  · exact (key ⟨_, hr⟩).2

/-- Off the left end, every state a move to the left enters settles. -/
theorem walkers (q : Fin 4) (r : List (Fin 2)) (h : StepPotential.Entered machine q) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q ⟨[], blank 2, r⟩) := by
  have hA : ¬ StepPotential.Entered machine sA := by decide
  have hD : ¬ StepPotential.Entered machine sD := by decide
  match q, h with
  | ⟨0, _⟩, h => exact absurd h hA
  | ⟨1, _⟩, _ => exact ⟨0, closed_BC sB (Or.inl rfl) r⟩
  | ⟨2, _⟩, _ => exact ⟨0, closed_BC sC (Or.inr rfl) r⟩
  | ⟨3, _⟩, h => exact absurd h hD

/-! ## Excursions -/

/-- The step potential on the frontier side: heavy at the right of `machine`, a certificate for
    the original table (`decidability/docket4x2/steppot/emit.py`, side `L`, sign `-1`). -/
def frontierCert : StepPotential.Cert 4 2 where
  b := 2
  phi s := if s.val = 0 then 9 else 0
  kappa q := [(-10 : Int), -10, -4, -10].getD q.val 0
  phiMax := 9
  kMax := 10

theorem frontier_valid : StepPotential.Valid frontierCert machine.reflect := by decide

/-- **The open hypothesis.** From every state a right move enters, on any tape, there is a cell
    the head stays at or left of until the run halts or steps left of its start. No constant
    distance past the tape's right end works (see the module docstring). -/
def Depth : Prop :=
  ∀ (q : Fin 4) (p : Int) (t : Tape 2), HeavyReturn.EnteredR machine q → ∃ z : Int,
    ∀ s, (∀ j, j ≤ s → ¬ PConf.halting machine (PConf.iter machine j (PConf.ofTape q p t)) ∧
        p ≤ (PConf.iter machine j (PConf.ofTape q p t)).p) →
      (PConf.iter machine s (PConf.ofTape q p t)).p ≤ z

/-- Given `Depth`: from every state a right move enters, on any tape, the run halts or comes
    back left of its start. -/
theorem exc_of_depth (hD : Depth) (q : Fin 4) (p : Int) (t : Tape 2)
    (hq : HeavyReturn.EnteredR machine q) :
    ∃ k, PConf.halting machine (PConf.iter machine k (PConf.ofTape q p t)) ∨
      (PConf.iter machine k (PConf.ofTape q p t)).p < p :=
  let ⟨z, hz⟩ := hD q p t hq
  Depth.exc_of_depth frontier_valid (PConf.ofTape q p t) z hz

/-! ## The decider -/

/-- Given `Depth`, every configuration halts or enters the closed set. -/
theorem reaches_of_depth (hD : Depth) : ∀ c, Rank.Reaches machine (Rank.settled machineClosed) c
  | .halted _ => ⟨0, rfl⟩
  | .running q t => HeavyReturn.reaches_left_walk (StepPotential.valid_of_cond cond) hwf walkers
      (p := 0) (P := ((t.right.length : Nat) : Int)) (hret_of_exc (exc_of_depth hD) (by omega))

/-- Given `Depth`, running `machine` until it halts or enters the closed set decides it. -/
theorem decided_table_of_depth (hD : Depth) :
    MachineDecidedBy machine (Rank.decideOfReaches machineClosed machine (reaches_of_depth hD)) :=
  machineDecidedBy_of_reaches machineClosed_check _

/-- `machine` turned around is the table of code 69,940,772, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.reflect.code = 69940772 := by decide +kernel

/-- Given `Depth`, the hole's machine is decided: by the decider above on the reflected tape. -/
theorem decided_of_depth (hD : Depth) :
    MachineDecidedBy (TM.ofCode 4 2 69940772)
      (fun q t => Rank.decideOfReaches machineClosed machine (reaches_of_depth hD) q t.reflect) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_reflect (decided_table_of_depth hD)

end Decidability.M4N2.Heavy.H29
