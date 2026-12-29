import Utmost.Exempt
import Utmost.Cell

/-!
# `0LA0LB_1RB0RC_0RD---_1LA1RA`: reduced to its two frontiers

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 479,115,926), #16 of the narrow
survey's "few visits" tier (`decidability/targets/4x2-few2.md`). `A`: x → 0, L, then `A` on
a 0 and `B` on a 1. `B`: 0 → 1RB, 1 → 0RC. `C`: 0 → 0RD, 1 halts. `D`: 0 → 1LA, 1 → 1RA.

**This module does not decide the machine.** It proves a reduction: if every configuration
with `C` on a blank, a blank to its left and only blanks to its right, and every one with `B`
on a blank and only blanks to its left, halts or enters the closed set, then the machine is
decided by running it until one of the two happens.

The closed set is evtc's (`decidability/docket4x2/evtc.py`, seed 1: `A:[0].*`, `B:.*[0]`,
3 × 2 side states), the rank `utmost rank --sweep` with `--exempt 'C:.*0[0]' --exempt
'B:[0].*'` (8 levels), both unchanged from what the tool emits. The left automaton's state
is 0 on a blank half-tape, 1 when the cell next to the head is a 1, 2 when it is a 0 with a 1
further out; the right one is 0 on a blank half-tape and 1 otherwise. So the exempt classes
are the two frontiers exactly (`machineExempt_spec`).

What the two hypotheses need is a statement about the passes between frontier visits, at most
five of them over every word measured (notes §3, §8, §15).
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

/-- Configurations that hold the same cells settle together. -/
theorem settles_same {q : Fin 4} {t t' : Tape 2} (h : t.Same t')
    (h' : Settles (.running q t')) : Settles (.running q t) :=
  (Rank.reaches_settled_congr hwf machine (c := .running q t) (c' := .running q t')
    ⟨rfl, h⟩).2 h'

/-- The right frontier: `C` on a blank, a blank next to it on the left, blanks to its right. -/
def RightSettles : Prop :=
  ∀ l : List (Fin 2), Settles (.running sC ⟨O :: l, O, []⟩)

/-- The left frontier: `B` on a blank with blanks to its left. -/
def LeftSettles : Prop :=
  ∀ r : List (Fin 2), Settles (.running sB ⟨[], O, r⟩)

theorem dL_zero : ∀ (a : Fin 3) (x : Fin 2), machineClosed.dL a.val x.val = 0 → a.val = 0 ∧ x = O := by
  decide +kernel

theorem dL_two : ∀ (a : Fin 3) (x : Fin 2), machineClosed.dL a.val x.val = 2 → x = O := by
  decide +kernel

theorem dR_zero : ∀ (b : Fin 2) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = O := by
  decide +kernel

/-- The left half-tapes of class 0 are the blank ones. -/
theorem blank_of_classL : ∀ L : List (Fin 2), machineClosed.classL L = 0 → L = zeros L.length
  | [], _ => rfl
  | x :: L, h => by
    obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hl : machineClosed.classL L < 3 := machineClosed.classL_lt hL hdL L
    obtain ⟨ha, hx⟩ := dL_zero ⟨_, hl⟩ x h
    subst hx
    exact congrArg (O :: ·) (blank_of_classL L ha)

/-- The right half-tapes of class 0 are the blank ones. -/
theorem blank_of_classR : ∀ R : List (Fin 2), machineClosed.classR R = 0 → R = zeros R.length
  | [], _ => rfl
  | x :: R, h => by
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR R < 2 := machineClosed.classR_lt hR hdR R
    obtain ⟨hb, hx⟩ := dR_zero ⟨_, hr⟩ x h
    subst hx
    exact congrArg (O :: ·) (blank_of_classR R hb)

theorem sameCells_zeros (k : Nat) : SameCells (zeros k) [] :=
  sameCells_append_replicate [] k

/-- A left half-tape of class 0 or 2 is a blank cell on top of the rest, as far as its cells go. -/
theorem left_blank_head (L : List (Fin 2))
    (h : machineClosed.classL L = 0 ∨ machineClosed.classL L = 2) :
    SameCells L (O :: L.tail) := by
  obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  cases L with
  | nil => intro i; cases i <;> rfl
  | cons x L =>
    have hl : machineClosed.classL L < 3 := machineClosed.classL_lt hL hdL L
    have hx : x = O := by
      rcases h with h | h
      · exact (dL_zero ⟨_, hl⟩ x h).2
      · exact dL_two ⟨_, hl⟩ x h
    subst hx
    exact SameCells.refl _

/-- The classes `machineExempt` marks: `C` on a blank with the left class 0 or 2 and the right
    class 0, and `B` on a blank with the left class 0. -/
theorem machineExempt_spec : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true →
      (q = sC ∧ s = O ∧ (a.val = 0 ∨ a.val = 2) ∧ b.val = 0) ∨ (q = sB ∧ s = O ∧ a.val = 0) := by
  decide +kernel

/-- Under the two hypotheses, every configuration in a class of `machineExempt` halts or
    enters the closed set. -/
theorem exempt_settles (hR : RightSettles) (hL : LeftSettles) (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hkL, hkR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 3 := machineClosed.classL_lt hkL hdL t.left
  have hr : machineClosed.classR t.right < 2 := machineClosed.classR_lt hkR hdR t.right
  rcases machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ h with ⟨hq, hs, ha, hb⟩ | ⟨hq, hs, ha⟩
  · subst hq
    cases t with
    | mk l hd r =>
      have hs' : hd = O := hs
      subst hs'
      have hr' : r = zeros r.length := blank_of_classR r hb
      refine settles_same (t' := ⟨O :: l.tail, O, []⟩) ⟨rfl, left_blank_head l ha, ?_⟩ (hR _)
      rw [hr']; exact sameCells_zeros _
  · subst hq
    cases t with
    | mk l hd r =>
      have hs' : hd = O := hs
      subst hs'
      have hl' : l = zeros l.length := blank_of_classL l ha
      refine settles_same (t' := ⟨[], O, r⟩) ⟨rfl, ?_, SameCells.refl _⟩ (hL _)
      rw [hl']; exact sameCells_zeros _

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
