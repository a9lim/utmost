import Utmost.HeavyReturn
import Utmost.Cell

/-!
# `1LA1LB_0LC---_1LA0RD_0RC1RC` (#63): decided by its closed set, given excursions that come back

A hole of `(4, 2)` (group AT, long tier of `decidability/data/4x2-narrow-exempt.tsv`). `A`: 0 →
1LA, 1 → 1LB. `B`: 0 → 0LC, 1 halts. `C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 0RC, 1 → 1RC.

**No rank.** `Utmost.HeavyReturn.reaches_left_walk` takes every configuration at once: the
low-cell certificate (`#63` has `LowCell.Cond`), walkers off the left end that settle (`A` on a
blank with nothing to its left is in the closed set, `B` and `C` get there in two steps and
one), and `Returns q t`: with the head on cell `0` and `P` the tape's right end, whenever the head
is right of `P` it comes back to `≤ P` later, unless the run has settled. From those, every run
halts or enters the closed set (`reaches_of_returns`), and simulation decides the machine
(`decided_of_returns`). `Returns` is open.

**Why `Returns` should hold [ran].** Right of `P` the tape starts blank and changes only in
excursions, entered from `P` in `C` or `D` (the only states a right move enters). In an
excursion `D` steps right keeping its cell, `C` on a 1 erases it and hops two cells right, `C` on
a 0 writes a 1 and `A` walks left turning 0s into 1s up to the next 1, and `B` behind it halts on
a 1 or sends `C` on two cells further left. Over every word of `(1|011)*` up to 18 cells and both
entry states, all 3,744 excursions come back to `P` and leave a word of `(1|011)*`
(`decidability/targets/4x2-steppot.md` §7.7). The blank word is in `(1|011)*`, so by induction
over excursions that one lemma gives `Returns` for every configuration. 12,000 random
configurations (8 to 64 cells) all halt or reach `A:[0].*`.

The definitions from `machine` to `machineClosed_check` are the output of
`utmost closed '1LA1LB_0LC---_1LA0RD_0RC1RC' --lean machine`, unchanged.
-/

namespace Decidability.M4N2.Heavy.H63

open Utmost

/-- Standard-format TM (4, 2): `1LA1LB_0LC---_1LA0RD_0RC1RC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 6 5
    [0, 1, 0, 2, 3, 4, 4, 5, 4, 4, 1, 2]
    [0, 1, 0, 2, 0, 3, 0, 4, 0, 1]
    0x67f3f0001f000000000098000003e0000c007c0067fff07c1ffffff07fff

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

theorem cond : LowCell.Cond machine := by decide

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

/-- `A` on a blank with nothing to its left is in the closed set, whatever lies to its right. -/
theorem closed_A (r : List (Fin 2)) :
    Rank.settled machineClosed (.running sA ⟨[], blank 2, r⟩ : Config 4 2) = true := by
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR r < 5 := machineClosed.classR_lt hR hdR r
  have key : ∀ c : Fin 5, machineClosed.nonhalt 0 0 0 c.val = true := by decide +kernel
  exact key ⟨_, hr⟩

/-- Off the left end, every state a move to the left enters settles. -/
theorem walkers (q : Fin 4) (r : List (Fin 2)) (h : StepPotential.Entered machine q) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q ⟨[], blank 2, r⟩) := by
  have hD : ¬ StepPotential.Entered machine sD := by decide
  match q, h with
  | ⟨0, _⟩, _ => exact ⟨0, closed_A r⟩
  | ⟨1, _⟩, _ => exact ⟨2, closed_A (1 :: 0 :: r)⟩
  | ⟨2, _⟩, _ => exact ⟨1, closed_A (1 :: r)⟩
  | ⟨3, _⟩, h => exact absurd h hD

/-- **The open hypothesis, positions only.** From `(q, t)` with the head on cell `0`: until the
    run settles or leaves the tape's left end, whenever the head is right of the tape's right
    end `P` it comes back to `≤ P`. -/
def Returns (q : Fin 4) (t : Tape 2) : Prop :=
  ∀ i,
    (∀ j, j ≤ i → Rank.settled machineClosed (run machine j (.running q t)) = false) →
    (∀ j, j ≤ i → 0 - ((t.left.length : Nat) : Int) ≤
      (PConf.iter machine j (PConf.ofTape q 0 t)).p) →
    ((t.right.length : Nat) : Int) < (PConf.iter machine i (PConf.ofTape q 0 t)).p →
    ∃ k, i < k ∧ (Rank.settled machineClosed (run machine k (.running q t)) = true ∨
      (PConf.iter machine k (PConf.ofTape q 0 t)).p ≤ ((t.right.length : Nat) : Int))

/-- Given `Returns`, every configuration halts or enters the closed set. -/
theorem reaches_of_returns (h : ∀ q t, Returns q t) :
    ∀ c, Rank.Reaches machine (Rank.settled machineClosed) c
  | .halted _ => ⟨0, rfl⟩
  | .running q t => HeavyReturn.reaches_left_walk (StepPotential.valid_of_cond cond) hwf walkers
      (p := 0) (P := ((t.right.length : Nat) : Int)) (h q t)

/-- Given `Returns`, running `machine` until it halts or enters `machineClosed` decides it. -/
theorem decided_of_returns (h : ∀ q t, Returns q t) :
    MachineDecidedBy machine (Rank.decideOfReaches machineClosed machine (reaches_of_returns h)) :=
  machineDecidedBy_of_reaches machineClosed_check _

/-- `machine` is the table of code 3,938,729,981, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 3938729981 := by decide +kernel

/-- The same reduction for the machine of the hole's code. -/
theorem decided_code_of_returns (h : ∀ q t, Returns q t) :
    MachineDecidedBy (TM.ofCode 4 2 3938729981)
      (Rank.decideOfReaches machineClosed machine (reaches_of_returns h)) := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_of_returns h

end Decidability.M4N2.Heavy.H63
