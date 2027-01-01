import Utmost.ExemptGlue
import Utmost.Cell

/-!
# `0LA0LB_1RB0RC_0RD---_1LA1RA`: reduced to its two frontiers

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 479,115,926), #16 of the narrow
survey's "few visits" tier (`decidability/targets/4x2-few2.md`). `A`: x → 0, L, then `A` on
a 0 and `B` on a 1. `B`: 0 → 1RB, 1 → 0RC. `C`: 0 → 0RD, 1 halts. `D`: 0 → 1LA, 1 → 1RA.

`F16/Decided.lean` proves both hypotheses of this reduction. If every configuration
with `C` on a blank, a blank to its left and only blanks to its right, and every one with `B`
on a blank and only blanks to its left, halts or enters the closed set, then the machine is
decided by running it until one of the two happens.

The closed set is evtc's (`decidability/docket4x2/evtc.py`, seed 1: `A:[0].*`, `B:.*[0]`,
3 × 2 side states), the rank `utmost rank --sweep` with `--exempt 'C:.*0[0]' --exempt
'B:[0].*'` (8 levels), both unchanged from what the tool emits. The left automaton's state
is 0 on a blank half-tape, 1 when the cell next to the head is a 1, 2 when it is a 0 with a 1
further out; the right one is 0 on a blank half-tape and 1 otherwise. So the exempt classes
are the two frontiers exactly (`machineExempt_spec`).

The proof uses the parity of the gaps between ones (notes §16).
-/

namespace Decidability.M4N2.Few2.F16

/-- Standard-format TM (4, 2): `0LA0LB_1RB0RC_0RD---_1LA1RA` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 3 2
    [0, 1, 2, 1, 2, 1]
    [0, 1, 1, 1]
    0x1000100013

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `C:.*0[0]`, `B:[0].*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 2 0x10000000130

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0x8e5020820823aed02e8208628c0020800000,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0xbbbb11 0xdd91 0x707000707070707000000000707070703000002020000000,
  .ofPacked 4 2 3 2 1 1 0x1 0x1 0x3f 0xf 0xa2aa00aa0200,
  .ofPacked 4 2 3 2 2 2 0x1 0x1 0x555552224141 0x91a14101 0x550056000000550044004400550066000000000000000000440044004600560000000000000000000000000000000000,
  .ofPacked 4 2 3 2 1 2 0x1 0x1 0x555 0x55 0x880880480000c08800000000,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0x597d99 0x1d91 0x504000505000004000000000000010400000000000000000,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0x339599 0xd991 0x307000202000003000000000000090900000000000000000,
  .ofPacked 4 2 3 2 3 1 0x1 0x1 0x20f0783c1e0f31 0xa4d269391 0x28148241000000a06028140a06209048241028148241000000a06028140a06209048241028149048000000a06028140a06209049048]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

open Utmost

abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

/-- `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 2) := List.replicate k O

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

/-- The right frontier: `C` on a blank, a blank next to it on the left, blanks to its right. -/
def RightSettles : Prop :=
  ∀ l : List (Fin 2), Settles (.running sC ⟨O :: l, O, []⟩)

/-- The left frontier: `B` on a blank with blanks to its left. -/
def LeftSettles : Prop :=
  ∀ r : List (Fin 2), Settles (.running sB ⟨[], O, r⟩)

/-- The classes `machineExempt` marks: `C` on a blank with the left class 0 or 2 and the right
    class 0, and `B` on a blank with the left class 0. -/
theorem machineExempt_spec : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true →
      (q = sC ∧ s = O ∧ (a.val = 0 ∨ a.val = 2) ∧ b.val = 0) ∨ (q = sB ∧ s = O ∧ a.val = 0) := by
  decide +kernel

/-- Under the two hypotheses, every configuration in a class of `machineExempt` (`C:.*0[0]`,
    `B:[0].*`) halts or enters the closed set. -/
theorem exempt_settles (hR : RightSettles) (hL : LeftSettles) (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hkL, hkR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  obtain ⟨l, hd, r⟩ := t
  rcases machineExempt_spec ⟨_, machineClosed.classL_lt hkL hdL l⟩ q hd
    ⟨_, machineClosed.classR_lt hkR hdR r⟩ h with ⟨rfl, rfl, ha, hb⟩ | ⟨rfl, rfl, ha⟩
  · have ha' : (machineClosed.classL l == 0 || machineClosed.classL l == 2) = true := by
      rcases ha with ha | ha
      · rw [show machineClosed.classL l = 0 from ha]; rfl
      · rw [show machineClosed.classL l = 2 from ha]; rfl
    obtain ⟨w, hw⟩ := Mitm.starts_of_classL hwf (P := fun a => a == 0 || a == 2) (u := [O])
      (by decide +kernel) ha'
    exact Rank.Reaches.same machineClosed_check (t' := ⟨O :: w, O, []⟩)
      ⟨rfl, hw, Mitm.sameCells_nil_of_classR hwf (by decide +kernel) hb⟩ (hR _)
  · exact Rank.Reaches.same machineClosed_check (t' := ⟨[], O, r⟩)
      ⟨rfl, Mitm.sameCells_nil_of_classL hwf (by decide +kernel) ha, SameCells.refl _⟩ (hL _)

/-- If every configuration of either frontier halts or enters the closed set, running
    `0LA0LB_1RB0RC_0RD---_1LA1RA` until one of the two decides it. -/
theorem decided_of_frontiers (hR : RightSettles) (hL : LeftSettles) :
    MachineDecidedBy machine
      (Rank.decideOfReaches machineClosed machine
        (Rank.reaches_of_check_exempt machineClosed_check machineRank_check
          (exempt_settles hR hL))) :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check (exempt_settles hR hL)

/-- `machine` is the table of code 479,115,926, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 479115926 := by decide +kernel

end Decidability.M4N2.Few2.F16

#print axioms Decidability.M4N2.Few2.F16.decided_of_frontiers
