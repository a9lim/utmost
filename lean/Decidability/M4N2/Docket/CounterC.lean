import Utmost.Exempt

/-!
# `---1LB_0LC0LB_1LA0RD_1RC1RD`: halting from every start, reduced to the frontier

A counter of the `(4, 2)` docket (`decidability/targets/4x2-docket.md`,
"Counters, the bouncer and the glider"). `A`: 0 halts, 1 → 1LB.
`B`: 0 → 0LC, 1 → 0LB. `C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 1RC, 1 → 1RD.

**This module does not decide the machine.** It proves a reduction: if the
machine halts from every *frontier* configuration, `C` on a blank with only
blanks to its right (`FrontierHalts`), then it halts from every state and
every finite tape (`halts_of_frontier`), and the run to a halt is a decider
(`decided_of_frontier`). `Decidability/M4N2/Halters/H2.lean` proves the
hypothesis (`frontierHalts`), in the `HaltersBatch` target: after the first
frontier visit a blank cell walls off a binary counter in doubled digits to
its right, and a binary potential of the cells left of the wall falls at
every visit to `C` (`decidability/targets/4x2-h2.md`).

**What it does.** Between two visits to `C` the machine applies one of two
rules, `[1] 1^i 0 y → 0 1^(i+1) [y]` and `x 0 1^k 1 [0] → [x] 0^(k+1) 1 1`,
and it halts on `0 [0]`. A frontier configuration is where the second rule
lengthens the tape. The number of frontier visits of a run is not bounded, so
a class function that only falls there (`Utmost/Descent.lean`) cannot exist.

**The certificate.** The closed set is empty. The rank has four levels and
falls at every step between two configurations that are not frontier
configurations. The definitions from `machine` to `machine_decided_of_exempt`
are the output of

```bash
cargo run --release -- rank '---1LB_0LC0LB_1LA0RD_1RC1RD' --exempt 'C:.*[0]' --lean machine
```

unchanged.
-/

namespace Decidability.M4N2.Docket.CounterC

/-- Standard-format TM (4, 2): `---1LB_0LC0LB_1LA0RD_1RC1RD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 1 2
    [0, 0]
    [0, 1, 1, 1]
    0x0

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `C:.*[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 2 0x100

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 1 2 1 2 0x1 0x1 0x5 0x55 0x9898bab0,
  .ofPacked 4 2 1 2 2 1 0x3 0x1 0xb3 0x5991 0x1010101014101000,
  .ofPacked 4 2 1 2 2 2 0x1 0x1 0x8581 0xa1064141 0x6a006600650060006100600061000000,
  .ofPacked 4 2 1 2 1 2 0x1 0x1 0x5 0x55 0x40400800]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-- Halting of `machine` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `machineExempt` does one
    of the two. -/
theorem machine_decided_of_exempt
    (hE : ∀ q t, (machineClosed.mark machineExempt).inN q t = true →
      Utmost.Rank.Reaches machine (Utmost.Rank.settled machineClosed) (.running q t)) :
    Utmost.MachineDecidedBy machine
      (Utmost.Rank.decideOfReaches machineClosed machine
        (Utmost.Rank.reaches_of_check_exempt machineClosed_check machineRank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check hE

open Utmost

abbrev sC : Fin 4 := 2

/-- The blank. -/
abbrev O : Fin 2 := 0

/-- `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 2) := List.replicate k O

/-- The hypothesis of the reduction, proved in `Halters/H2.lean`: the machine halts from `C`
    on a blank with only blanks to its right, whatever is to its left. -/
def FrontierHalts : Prop :=
  ∀ (L : List (Fin 2)) (k : Nat), HaltsFrom machine sC ⟨L, O, zeros k⟩

/-- The right half-tapes of class 0 are the blank ones. -/
theorem blank_of_classR : ∀ R : List (Fin 2), machineClosed.classR R = 0 → R = zeros R.length
  | [], _ => rfl
  | x :: R, h => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR R < 2 := machineClosed.classR_lt hR hdR R
    have key : ∀ (b : Fin 2) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, hr⟩ x h
    subst hx
    exact congrArg (O :: ·) (blank_of_classR R hb)

/-- The classes `machineExempt` marks: `C` on a blank, the right half-tape of
    class 0. -/
theorem machineExempt_spec : ∀ (a : Fin 1) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true → q = sC ∧ s = O ∧ b.val = 0 := by
  decide +kernel

/-- Under the hypothesis, every configuration in a class of `machineExempt`
    halts. -/
theorem exempt_halts (h : FrontierHalts) (q : Fin 4) (t : Tape 2)
    (hin : (machineClosed.mark machineExempt).inN q t = true) : HaltsFrom machine q t := by
  rw [Mitm.mark_inN] at hin
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 1 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 2 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨hq, hs, hb⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ hin
  subst hq
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    have e : (⟨l, O, r⟩ : Tape 2) = ⟨l, O, zeros r.length⟩ :=
      congrArg (Tape.mk l O) (blank_of_classR r hb)
    rw [e]
    exact h l r.length

/-- Under the hypothesis, every run reaches a halt (the closed set is empty). -/
theorem reaches (h : FrontierHalts) (c : Config 4 2) :
    Rank.Reaches machine (Rank.settled machineClosed) c :=
  Rank.reaches_of_check_halting machineClosed_check machineRank_check (exempt_halts h) c

/-- If `---1LB_0LC0LB_1LA0RD_1RC1RD` halts from every frontier configuration,
    it halts from every state and every finite tape. -/
theorem halts_of_frontier (h : FrontierHalts) (q : Fin 4) (t : Tape 2) :
    HaltsFrom machine q t := by
  obtain ⟨k, hk⟩ := reaches h (.running q t)
  refine ⟨k, ?_⟩
  cases hc : run machine k (.running q t) with
  | halted t' => rfl
  | running q' t' =>
    rw [hc] at hk
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hl : machineClosed.classL t'.left < 1 := machineClosed.classL_lt hL hdL t'.left
    have hr : machineClosed.classR t'.right < 2 := machineClosed.classR_lt hR hdR t'.right
    have key : ∀ (a : Fin 1) (q : Fin 4) (s : Fin 2) (b : Fin 2),
        machineClosed.nonhalt a.val q.val s.val b.val = false := by decide +kernel
    have hk' : machineClosed.nonhalt (machineClosed.classL t'.left) q'.val t'.head.val
        (machineClosed.classR t'.right) = true := hk
    exact absurd (hk'.symm.trans (key ⟨_, hl⟩ q' t'.head ⟨_, hr⟩)) (by decide)

/-- If `---1LB_0LC0LB_1LA0RD_1RC1RD` halts from every frontier configuration,
    running it to its halt decides it. -/
theorem decided_of_frontier (h : FrontierHalts) :
    MachineDecidedBy machine (Rank.decideOfReaches machineClosed machine (reaches h)) :=
  machineDecidedBy_of_rank_halting machineClosed_check machineRank_check (exempt_halts h)

end Decidability.M4N2.Docket.CounterC
