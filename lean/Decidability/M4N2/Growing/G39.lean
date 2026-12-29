import Utmost.Exempt
import Utmost.Cell

/-!
# `1LB---_0LC0LB_0RD1RA_1RC1RD`: twice the unclean length, plus a bonus, falls at every visit

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 4,107,856,675), #39 of the narrow
survey's growing tier (`decidability/data/4x2-narrow-exempt.tsv`,
`decidability/targets/4x2-growing-tier.md` §2). `A`: 0 → 1LB, 1 halts. `B`: 0 → 0LC,
1 → 0LB. `C`: 0 → 0RD, 1 → 1RA. `D`: 0 → 1RC, 1 → 1RD.

**The certificate** is the three-part one of `Utmost/Exempt.lean`: evtc's closed set
`C:.*[0]`, `D:.*[0]` (`decidability/docket4x2/growing/tier/1LB---_0LC0LB_0RD1RA_1RC1RD.closed`),
the visits `B:[0]010.*` exempt, and a rank of twelve levels for everything else. The
definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
utmost rank 1LB---_0LC0LB_0RD1RA_1RC1RD --sweep --exempt 'B:[0]010.*' \
  --closed @decidability/docket4x2/growing/tier/1LB---_0LC0LB_0RD1RA_1RC1RD.closed --lean machine
```

unchanged. The rest proves that every visit halts or enters the closed set (`exempt_settles`).

**A visit** is `B` on a blank with blanks to its left and `0 1 0 W` to its right (`V W`).
`B` steps left and `C` comes back, and the pass reads the tape in tokens `0 1^a 0`, each written
`0 1^(a+1)` (`C0 0RD`, `D1 1RD`, `D0 1RC`), up to a *pivot*, a 1 where `C` lands (`C1 1RA`).
The cell after the pivot halts the run if it is a 1 (`A1`), and otherwise `A` writes a 1 there
and `B` sweeps back, erasing 1s (`B1 0LB`) and turning each token's first 0 into a 1 and the
cell left of it into a 0 (`B0 0LC`, `C1 1RA`, `A0 1LB`, `B1 0LB`). A parse that runs off the end
of the word leaves `C` or `D` on the blank end, in the closed set. So `V W` halts, settles, or
reaches `V (0 :: ψ W)` (`visit`), with `ψ (t₁ … tₙ 1 0 R) = (1 0^(a₁+1)) … (1 0^(aₙ+1)) 0 1 R`
(`ps`, `pass`).

**Why the visits end.** `ψ (0 1 0 W) = 1 0 0 (ψ W)`, so leading `0 1 0`s are inert (`strip`).
On the rest `Z`, `μ = 2·|Z| + bonus(Z)`, the bonus `5` for `1 …`, `0` for `0 0 1 …`, `4` for
`0 0 0 …`, `3` for `0 1 1 …` and `1` for `[0, 1]`, falls at every visit (`mu_drop`): a word that
starts with a token loses two cells to the clean prefix (one when the cell after the pivot is
past the end of the list), and one that starts with the pivot gains one and drops its bonus by
five.
-/

namespace Decidability.M4N2.Growing.G39

def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 2 5
    [0, 1, 1, 1]
    [0, 1, 2, 3, 4, 1, 4, 3, 4, 1]
    0x401000000040100000

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `B:[0]010.*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 5 0x1000

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 2 5 1 3 0x1 0x1 0x249 0x9249249 0x6db0d361965b6d86dbcdb7400036db9240d3819663b686d82e0c00007bef,
  .ofPacked 4 2 2 5 2 1 0x3 0x1 0x3b33 0x1115111793 0x1111010130101031113011130151d0000004444c0000010100301001000011100100000000000000,
  .ofPacked 4 2 2 5 1 2 0x1 0x1 0x55 0x55555 0x5511444554551500015500110481005410000000,
  .ofPacked 4 2 2 5 2 1 0x3 0x3 0x3313 0x11911fd115 0x11110103101010111110113901130000000414110000010700200003000011900100000000000000,
  .ofPacked 4 2 2 5 2 1 0x3 0x1 0x3b13 0x1597111d33 0x13110101101010913110131901010000000434130000010100200001000013100100000000000000,
  .ofPacked 4 2 2 5 2 1 0x1 0x3 0x1f51 0x39d111f715 0x111301011030509d5d5031130f0500000003113500000f0500000003000031500300000000000000,
  .ofPacked 4 2 2 5 2 2 0x9 0xa 0x22028a09 0xa0a0a190202195a1111 0x22aa22aa00aa0022aa009900120022020a020a0055551155000500010000000000000005a501a50100000000000a00020000000000000001000000005aa51200000a0000000000000000000000000000,
  .ofPacked 4 2 2 5 2 2 0x9 0x5 0x22028509 0xa5569020651aa4a0211 0xaa99a6a600aa0022a20088000000620a02060a00551155990005000500000000000000152505251100000000000500010000000000000001000000005500510000060000000000000000000000000000,
  .ofPacked 4 2 2 5 1 4 0x1 0x1 0x1111 0x1111111111 0x70670707502000477670232202020000000202430000080800000009000010100000000000000000,
  .ofPacked 4 2 2 5 2 1 0x1 0x1 0x7f99 0x1591151191 0x6000000000101405050000000101000000000000000000000000000000000000000000,
  .ofPacked 4 2 2 5 1 2 0x1 0x1 0x55 0x55555 0x400004b0000000000000000000000000000,
  .ofPacked 4 2 2 5 3 1 0x1 0x1 0x83c1e0f31 0x29349a4d269349a4d269391 0x28140a05028140a05028180a05028140a05028140a06209048241209048241209040000000000041209048241028140a05028140a05028180a05028140a05028140a06209048241209209048241200000000000048241209048]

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

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

theorem sym_cases (x : Fin 2) : x = O ∨ x = I := by revert x; decide

/-! ## Settling -/

/-- `machine` gets from `c` to `c'`. -/
abbrev Rch (c c' : Config 4 2) : Prop := Utmost.Reaches machine c c'

theorem rch_trans {a b c : Config 4 2} (h₁ : Rch a b) (h₂ : Rch b c) : Rch a c :=
  Utmost.Reaches.trans h₁ h₂

theorem rch_run {c c' : Config 4 2} (k : Nat) (h : run machine k c = c') : Rch c c' := ⟨k, h⟩

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_rch {c c' : Config 4 2} (h : Rch c c') (h' : Settles c') : Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_run {c c' : Config 4 2} (k : Nat) (h : run machine k c = c') (h' : Settles c') :
    Settles c :=
  settles_of_rch (rch_run k h) h'

/-- A run that halts after `k` steps settles. -/
theorem settles_halt {c : Config 4 2} (k : Nat) (t : Tape 2) (h : run machine k c = .halted t) :
    Settles c :=
  ⟨k, by rw [h]; rfl⟩

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

theorem settles_same {q : Fin 4} {t t' : Tape 2} (h : t.Same t')
    (h' : Settles (.running q t')) : Settles (.running q t) :=
  (Rank.reaches_settled_congr hwf machine (c := .running q t) (c' := .running q t')
    ⟨rfl, h⟩).2 h'

/-- `C` on a blank with nothing to its right (`C:.*[0]`). -/
theorem closed_C (l : List (Fin 2)) : Settles (.running sC ⟨l, O, []⟩) := by
  refine ⟨0, ?_⟩
  obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL l < 2 := machineClosed.classL_lt hL hdL l
  have key : ∀ a : Fin 2, machineClosed.nonhalt a.val 2 0 0 = true := by decide +kernel
  exact key ⟨_, hl⟩

/-- `D` on a blank with nothing to its right (`D:.*[0]`). -/
theorem closed_D (l : List (Fin 2)) : Settles (.running sD ⟨l, O, []⟩) := by
  refine ⟨0, ?_⟩
  obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL l < 2 := machineClosed.classL_lt hL hdL l
  have key : ∀ a : Fin 2, machineClosed.nonhalt a.val 3 0 0 = true := by decide +kernel
  exact key ⟨_, hl⟩

/-! ## The pass and the sweep -/

/-- `ψ` of a word, read by the pass from `C` (`none`) or from `D` after a token's `0` and `a`
    of its 1s (`some a`): the word the sweep leaves, or `none` when the run halts or runs off
    the end into the closed set. -/
def ps : Option Nat → List (Fin 2) → Option (List (Fin 2))
  | none, [] => none
  | none, x :: r =>
    if x = I then
      (match r with
       | [] => some [O, I]
       | y :: R => if y = I then none else some (O :: I :: R))
    else ps (some 0) r
  | some _, [] => none
  | some a, x :: r =>
    if x = I then ps (some (a + 1)) r
    else (ps none r).map (fun z => I :: (List.replicate (a + 1) O ++ z))

/-- Where the pass is: `C` at the start of `W` with the 1 the last token left behind it, or
    `D` inside a token. -/
def cfg : Option Nat → List (Fin 2) → List (Fin 2) → Config 4 2
  | none, W, L => .running sC ⟨I :: L, W.headD O, W.tail⟩
  | some a, W, L => .running sD ⟨List.replicate a I ++ O :: I :: L, W.headD O, W.tail⟩

/-- The sweep erases the `a + 1` ones of a written token. -/
theorem erase (L : List (Fin 2)) :
    ∀ (a : Nat) (z : List (Fin 2)),
      run machine (a + 1) (.running sB ⟨List.replicate a I ++ O :: I :: L, I, z⟩) =
        .running sB ⟨I :: L, O, List.replicate (a + 1) O ++ z⟩
  | 0, z => rfl
  | a + 1, z => by
    show run machine (a + 1) (.running sB ⟨List.replicate a I ++ O :: I :: L, I, O :: z⟩) = _
    rw [erase L a (O :: z)]
    simp [List.replicate_succ']

/-- The pass from `cfg s W L` and the sweep back: the run halts or settles when `ps s W` is
    `none`, and otherwise reaches `B` on the 1 left of where the pass started, with `ps s W`
    to its right. -/
theorem pass : ∀ (W : List (Fin 2)) (s : Option Nat) (L : List (Fin 2)),
    (ps s W = none → Settles (cfg s W L)) ∧
      (∀ z, ps s W = some z → Rch (cfg s W L) (.running sB ⟨L, I, z⟩))
  | [], none, L => ⟨fun _ => closed_C _, fun z h => by simp [ps] at h⟩
  | [], some a, L => ⟨fun _ => closed_D _, fun z h => by simp [ps] at h⟩
  | x :: r, none, L => by
    rcases sym_cases x with rfl | rfl
    · have ih := pass r (some 0) L
      have h1 : run machine 1 (cfg none (O :: r) L) = cfg (some 0) r L := by cases r <;> rfl
      have hps : ps none (O :: r) = ps (some 0) r := rfl
      rw [hps]
      exact ⟨fun h => settles_run 1 h1 (ih.1 h), fun z h => rch_trans (rch_run 1 h1) (ih.2 z h)⟩
    · rcases r with _ | ⟨y, R⟩
      · refine ⟨fun h => by simp [ps] at h, fun z h => ?_⟩
        have hz : z = [O, I] := by simp [ps] at h; exact h.symm
        subst hz
        exact rch_run 3 rfl
      · rcases sym_cases y with rfl | rfl
        · refine ⟨fun h => by simp [ps] at h, fun z h => ?_⟩
          have hz : z = O :: I :: R := by simp [ps] at h; exact h.symm
          subst hz
          exact rch_run 3 rfl
        · exact ⟨fun _ => settles_halt 2 _ rfl, fun z h => by simp [ps] at h⟩
  | x :: r, some a, L => by
    rcases sym_cases x with rfl | rfl
    · have h1 : run machine 1 (cfg (some a) (O :: r) L) =
          cfg none r (List.replicate a I ++ O :: I :: L) := by cases r <;> rfl
      have ih := pass r none (List.replicate a I ++ O :: I :: L)
      have hps : ps (some a) (O :: r) =
          (ps none r).map (fun z => I :: (List.replicate (a + 1) O ++ z)) := rfl
      rw [hps]
      refine ⟨fun h => ?_, fun z h => ?_⟩
      · cases hz : ps none r with
        | none => exact settles_run 1 h1 (ih.1 hz)
        | some _ => rw [hz] at h; simp at h
      · cases hz : ps none r with
        | none => rw [hz] at h; simp at h
        | some z' =>
          rw [hz] at h
          have hz' : z = I :: (List.replicate (a + 1) O ++ z') := by simp at h; exact h.symm
          subst hz'
          refine rch_trans (rch_run 1 h1) (rch_trans (ih.2 z' hz) ?_)
          exact rch_trans (rch_run (a + 1) (erase L a z')) (rch_run 3 rfl)
    · have h1 : run machine 1 (cfg (some a) (I :: r) L) = cfg (some (a + 1)) r L := by
        cases r <;> rfl
      have ih := pass r (some (a + 1)) L
      have hps : ps (some a) (I :: r) = ps (some (a + 1)) r := rfl
      rw [hps]
      exact ⟨fun h => settles_run 1 h1 (ih.1 h), fun z h => rch_trans (rch_run 1 h1) (ih.2 z h)⟩

/-! ## Visits -/

/-- A visit: `B` on a blank, blanks to its left, `0 1 0 W` to its right. -/
def V (W : List (Fin 2)) : Config 4 2 := .running sB ⟨[], O, O :: I :: O :: W⟩

/-- From a visit the run halts, settles, or reaches the next visit, one cell left. -/
theorem visit (W : List (Fin 2)) :
    (ps none W = none → Settles (V W)) ∧ (∀ z, ps none W = some z → Rch (V W) (V (O :: z))) := by
  have h3 : run machine 3 (V W) = cfg none (O :: I :: O :: W) [O] := rfl
  have hp := pass (O :: I :: O :: W) none [O]
  have hps : ps none (O :: I :: O :: W) = (ps none W).map (fun z => I :: O :: O :: z) := rfl
  rw [hps] at hp
  refine ⟨fun h => settles_run 3 h3 (hp.1 (by rw [h]; rfl)), fun z h => ?_⟩
  refine rch_trans (rch_run 3 h3) (rch_trans (hp.2 (I :: O :: O :: z) (by rw [h]; rfl)) ?_)
  exact rch_run 1 rfl

/-! ## The measure -/

/-- Drop the leading `0 1 0`s, which the visits leave alone. -/
def strip : List (Fin 2) → List (Fin 2)
  | [] => []
  | [x] => [x]
  | [x, y] => [x, y]
  | x :: y :: z :: r => if x = O ∧ y = I ∧ z = O then strip r else x :: y :: z :: r

/-- The bonus, by the first cells. -/
def bon : List (Fin 2) → Nat
  | [] => 4
  | x :: r =>
    if x = I then 5
    else match r with
      | [] => 4
      | y :: r2 =>
        if y = O then (match r2 with
          | [] => 4
          | z :: _ => if z = I then 0 else 4)
        else (match r2 with
          | [] => 1
          | z :: _ => if z = I then 3 else 4)

def mu (W : List (Fin 2)) : Nat := 2 * (strip W).length + bon (strip W)

theorem bon_le (Z : List (Fin 2)) : bon Z ≤ 5 := by
  rcases Z with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> (try rcases sym_cases x with rfl | rfl) <;>
    (try rcases sym_cases y with rfl | rfl) <;> (try rcases sym_cases z with rfl | rfl) <;>
    simp [bon]

theorem bon_OO (t : List (Fin 2)) : bon (O :: O :: t) ≤ 4 := by
  rcases t with _ | ⟨z, r⟩ <;> (try rcases sym_cases z with rfl | rfl) <;> simp [bon]

theorem bon_I (r : List (Fin 2)) : bon (I :: r) = 5 := by simp [bon]
theorem bon_OOO (r : List (Fin 2)) : bon (O :: O :: O :: r) = 4 := by simp [bon]
theorem bon_OOI (r : List (Fin 2)) : bon (O :: O :: I :: r) = 0 := by simp [bon]
theorem bon_OII (r : List (Fin 2)) : bon (O :: I :: I :: r) = 3 := by simp [bon]

theorem strip_length : ∀ W : List (Fin 2), (strip W).length ≤ W.length
  | [] => Nat.le_refl _
  | [_] => Nat.le_refl _
  | [_, _] => Nat.le_refl _
  | x :: y :: z :: r => by
    simp only [strip]
    split
    · have := strip_length r; simp only [List.length_cons]; omega
    · exact Nat.le_refl _

theorem strip_OIO (r : List (Fin 2)) : strip (O :: I :: O :: r) = strip r := by
  simp [strip]

theorem strip_I (r : List (Fin 2)) : strip (I :: r) = I :: r := by
  rcases r with _ | ⟨y, _ | ⟨z, r⟩⟩ <;> simp [strip]

theorem strip_OO (r : List (Fin 2)) : strip (O :: O :: r) = O :: O :: r := by
  rcases r with _ | ⟨z, r⟩ <;> simp [strip]

theorem strip_OII (r : List (Fin 2)) : strip (O :: I :: I :: r) = O :: I :: I :: r := by
  simp [strip]

/-- A word the pass reads from `D` comes back starting with `1` and the token's zeros, at most
    `a + 2` cells longer than what `D` read. -/
theorem ps_some_shape : ∀ (r : List (Fin 2)) (a : Nat) (z : List (Fin 2)),
    ps (some a) r = some z → ∃ t, z = I :: (List.replicate (a + 1) O ++ t)
  | [], a, z, h => by simp [ps] at h
  | x :: r, a, z, h => by
    rcases sym_cases x with rfl | rfl
    · have hps : ps (some a) (O :: r) =
          (ps none r).map (fun z => I :: (List.replicate (a + 1) O ++ z)) := rfl
      rw [hps] at h
      cases hz : ps none r with
      | none => rw [hz] at h; simp at h
      | some z' => rw [hz] at h; simp at h; exact ⟨z', h.symm⟩
    · have hps : ps (some a) (I :: r) = ps (some (a + 1)) r := rfl
      rw [hps] at h
      obtain ⟨t, ht⟩ := ps_some_shape r (a + 1) z h
      refine ⟨O :: t, ?_⟩
      rw [ht]
      simp [List.replicate_succ']

/-- What `D` has read of its token, past the cells left in its word. -/
def extra : Option Nat → Nat
  | none => 0
  | some a => a + 1

/-- `ψ` lengthens a word by at most one cell (from `D`, by the token's `a + 1` read cells). -/
theorem ps_length : ∀ (W : List (Fin 2)) (s : Option Nat) (z : List (Fin 2)),
    ps s W = some z → z.length ≤ W.length + 1 + extra s
  | [], none, z, h => by simp [ps] at h
  | [], some _, z, h => by simp [ps] at h
  | x :: r, none, z, h => by
    rcases sym_cases x with rfl | rfl
    · have hps : ps none (O :: r) = ps (some 0) r := rfl
      rw [hps] at h
      have := ps_length r (some 0) z h
      simp only [List.length_cons, extra] at *
      omega
    · rcases r with _ | ⟨y, R⟩
      · have hz : z = [O, I] := by simp [ps] at h; exact h.symm
        subst hz; simp [extra]
      · rcases sym_cases y with rfl | rfl
        · have hz : z = O :: I :: R := by simp [ps] at h; exact h.symm
          subst hz; simp [extra]
        · simp [ps] at h
  | x :: r, some a, z, h => by
    rcases sym_cases x with rfl | rfl
    · have hps : ps (some a) (O :: r) =
          (ps none r).map (fun z => I :: (List.replicate (a + 1) O ++ z)) := rfl
      rw [hps] at h
      cases hz : ps none r with
      | none => rw [hz] at h; simp at h
      | some z' =>
        rw [hz] at h
        have hz' : z = I :: (List.replicate (a + 1) O ++ z') := by simp at h; exact h.symm
        subst hz'
        have := ps_length r none z' hz
        simp only [List.length_cons, List.length_append, List.length_replicate, extra] at *
        omega
    · have hps : ps (some a) (I :: r) = ps (some (a + 1)) r := rfl
      rw [hps] at h
      have := ps_length r (some (a + 1)) z h
      simp only [List.length_cons, extra] at *
      omega

/-- The measure falls at every visit. -/
theorem mu_drop : ∀ (n : Nat) (W : List (Fin 2)), W.length ≤ n →
    ∀ z, ps none W = some z → mu (O :: z) < mu W
  | 0, W, hn, z, h => by
    have : W = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [ps] at h
  | n + 1, W, hn, z, h => by
    rcases W with _ | ⟨x, _ | ⟨y, _ | ⟨w, R⟩⟩⟩
    · simp [ps] at h
    · rcases sym_cases x with rfl | rfl
      · simp [ps] at h
      · have hz : z = [O, I] := by simp [ps] at h; exact h.symm
        subst hz; decide
    · rcases sym_cases x with rfl | rfl <;> rcases sym_cases y with rfl | rfl
      · simp [ps] at h
      · simp [ps] at h
      · have hz : z = O :: I :: [] := by simp [ps] at h; exact h.symm
        subst hz; decide
      · simp [ps] at h
    · rcases sym_cases x with rfl | rfl
      · rcases sym_cases y with rfl | rfl
        · rcases sym_cases w with rfl | rfl
          · -- `0 0 0 R`: a second token; the word comes back starting with `1`
            have hps : ps none (O :: O :: O :: R) =
                (ps (some 0) R).map (fun z => I :: (List.replicate 1 O ++ z)) := rfl
            rw [hps] at h
            cases hz : ps (some 0) R with
            | none => rw [hz] at h; simp at h
            | some y =>
              rw [hz] at h
              have hz' : z = I :: O :: y := by simp at h; exact h.symm
              subst hz'
              obtain ⟨t, ht⟩ := ps_some_shape R 0 y hz
              have hl := ps_length R (some 0) y hz
              subst ht
              simp only [mu, strip_OIO, strip_I, strip_OO, bon_I, bon_OOO]
              simp only [List.length_cons, List.length_append, List.length_replicate, extra] at *
              omega
          · -- `0 0 1 R`: one token, then the pivot
            have hps : ps none (O :: O :: I :: R) =
                (ps none (I :: R)).map (fun z => I :: (List.replicate 1 O ++ z)) := rfl
            rw [hps] at h
            rcases R with _ | ⟨u, R'⟩
            · have hz : z = [I, O, O, I] := by simp [ps] at h; exact h.symm
              subst hz; decide
            · rcases sym_cases u with rfl | rfl
              · have hz : z = I :: O :: O :: I :: R' := by simp [ps] at h; exact h.symm
                subst hz
                have e : mu (O :: I :: O :: O :: I :: R') = mu (O :: I :: R') := by
                  simp only [mu, strip_OIO]
                rw [e]
                rcases R' with _ | ⟨v, R''⟩
                · decide
                · rcases sym_cases v with rfl | rfl
                  · have e2 : mu (O :: I :: O :: R'') = mu R'' := by simp only [mu, strip_OIO]
                    rw [e2]
                    have h1 := strip_length R''
                    have h2 := bon_le (strip R'')
                    simp only [mu, strip_OO, bon_OOI, List.length_cons]
                    omega
                  · simp only [mu, strip_OO, strip_OII, bon_OOI, bon_OII, List.length_cons]
                    omega
              · simp [ps] at h
        · rcases sym_cases w with rfl | rfl
          · -- `0 1 0 R`: inert
            have hps : ps none (O :: I :: O :: R) = (ps none R).map (fun z => I :: O :: O :: z) :=
              rfl
            rw [hps] at h
            cases hz : ps none R with
            | none => rw [hz] at h; simp at h
            | some z' =>
              rw [hz] at h
              have hz' : z = I :: O :: O :: z' := by simp at h; exact h.symm
              subst hz'
              have ih := mu_drop n R (by simp at hn; omega) z' hz
              have e1 : mu (O :: I :: O :: O :: z') = mu (O :: z') := by
                simp only [mu, strip_OIO]
              have e2 : mu (O :: I :: O :: R) = mu R := by simp only [mu, strip_OIO]
              rw [e1, e2]; exact ih
          · -- `0 1 1 R`: a token of two or more 1s
            have hps : ps none (O :: I :: I :: R) = ps (some 2) R := rfl
            rw [hps] at h
            obtain ⟨t, ht⟩ := ps_some_shape R 2 z h
            have hl := ps_length R (some 2) z h
            subst ht
            have e1 : strip (O :: I :: (List.replicate 3 O ++ t)) = O :: O :: t := by
              show strip (O :: I :: O :: O :: O :: t) = _
              rw [strip_OIO, strip_OO]
            have hb := bon_OO t
            simp only [mu, e1, strip_OII, bon_OII]
            simp only [List.length_cons, List.length_append, List.length_replicate, extra] at *
            omega
      · rcases sym_cases y with rfl | rfl
        · -- `1 0 w R`: the pivot first
          have hz : z = O :: I :: w :: R := by simp [ps] at h; exact h.symm
          subst hz
          simp only [mu, strip_I, strip_OO, bon_I, bon_OOI, List.length_cons]
          omega
        · simp [ps] at h

/-- Every visit settles, by induction on `mu`. -/
theorem visits : ∀ (N : Nat) (W : List (Fin 2)), mu W < N → Settles (V W)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, W, h => by
    cases hz : ps none W with
    | none => exact (visit W).1 hz
    | some z =>
      have hd := mu_drop W.length W (Nat.le_refl _) z hz
      exact settles_of_rch ((visit W).2 z hz) (visits N (O :: z) (by omega))

/-! ## The exempt classes -/

theorem machineExempt_spec : ∀ (a : Fin 2) (q : Fin 4) (s : Fin 2) (b : Fin 5),
    machineExempt a.val q.val s.val b.val = true →
      a.val = 0 ∧ q = sB ∧ s = O ∧ b.val = 2 := by
  decide +kernel

/-- Left class `0` is the blank half-tape. -/
theorem blank_of_classL : ∀ l : List (Fin 2), machineClosed.classL l = 0 → SameCells l []
  | [], _ => SameCells.refl _
  | x :: l, h => by
    obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hl : machineClosed.classL l < 2 := machineClosed.classL_lt hL hdL l
    have key : ∀ (a : Fin 2) (x : Fin 2), machineClosed.dL a.val x.val = 0 →
        a.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨ha, hx⟩ := key ⟨_, hl⟩ x h
    subst hx
    exact SameCells.blank_cons (blank_of_classL l ha)

/-- Right class `0` is the blank half-tape. -/
theorem blank_of_classR : ∀ r : List (Fin 2), machineClosed.classR r = 0 → SameCells r []
  | [], _ => SameCells.refl _
  | x :: r, h => by
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR r < 5 := machineClosed.classR_lt hR hdR r
    have key : ∀ (b : Fin 5) (x : Fin 2), machineClosed.dR b.val x.val = 0 →
        b.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, hr⟩ x h
    subst hx
    exact SameCells.blank_cons (blank_of_classR r hb)

/-- The exempt right class is the half-tapes `0 1 0 …`, nearest first. -/
theorem right_of_class (r : List (Fin 2)) (h : machineClosed.classR r = 2) :
    ∃ W, SameCells r (O :: I :: O :: W) := by
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have key2 : ∀ (b : Fin 5) (x1 x2 : Fin 2),
      machineClosed.dR (machineClosed.dR b.val x2.val) x1.val = 2 →
        x1 = O ∧ x2 = I ∧ (b.val = 0 ∨ b.val = 2 ∨ b.val = 4) := by
    decide +kernel
  have key1 : ∀ x1 : Fin 2, machineClosed.dR 0 x1.val ≠ 2 := by decide +kernel
  have key3 : ∀ (b : Fin 5) (x : Fin 2),
      (machineClosed.dR b.val x.val = 2 ∨ machineClosed.dR b.val x.val = 4) → x = O := by
    decide +kernel
  rcases r with _ | ⟨x1, _ | ⟨x2, r2⟩⟩
  · exact absurd h (by decide)
  · exact absurd h (key1 x1)
  · have hb : machineClosed.classR r2 < 5 := machineClosed.classR_lt hR hdR r2
    obtain ⟨rfl, rfl, h3⟩ := key2 ⟨_, hb⟩ x1 x2 h
    rcases h3 with h0 | h24
    · refine ⟨[], ?_⟩
      exact SameCells.cons _ (SameCells.cons _
        ((blank_of_classR r2 h0).trans (SameCells.blank_cons (SameCells.refl [])).symm))
    · rcases r2 with _ | ⟨x3, r3⟩
      · change machineClosed.classR ([] : List (Fin 2)) = 2 ∨
          machineClosed.classR ([] : List (Fin 2)) = 4 at h24
        rcases h24 with h' | h' <;> exact absurd h' (by decide)
      · have hb3 : machineClosed.classR r3 < 5 := machineClosed.classR_lt hR hdR r3
        have hx := key3 ⟨_, hb3⟩ x3 h24
        subst hx
        exact ⟨r3, SameCells.refl _⟩

/-- Every configuration in a class of `machineExempt` halts or enters the closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 2 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 5 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨ha, hq, hs, hb⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ h
  subst hq
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    have hl' : SameCells l [] := blank_of_classL l ha
    obtain ⟨W, hW⟩ := right_of_class r hb
    exact settles_same (t' := ⟨[], O, O :: I :: O :: W⟩) ⟨rfl, hl', hW⟩
      (visits (mu W + 1) W (Nat.lt_succ_self _))

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `1LB---_0LC0LB_0RD1RA_1RC1RD` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

/-- `machine` is the table of code 4,107,856,675, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 4107856675 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 4107856675) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Growing.G39

#print axioms Decidability.M4N2.Growing.G39.decided
