import Utmost.Exempt

/-!
# `---1LB_0RC0RB_0RD1RC_1LD1LA` is decided

Machine #32 of `decidability/targets/4x2-open.md`, an integer multiplier with
a free round. `A`: 0 halts, 1 → 1LB. `B`: 0 → 0RC, 1 → 0RB. `C`: 0 → 0RD,
1 → 1RC. `D`: 0 → 1LD, 1 → 1LA.

**What it does.** `D` fills blanks with ones, moving left, until it meets a
one (`Y`). There `A` looks at the next cell and `B` at the one after:

- the next cell is a 0: `A` halts;
- the cells are `1 1`: `B` erases both, the one `D` met and every one to the
  right of it, `C` and `D` step two cells past the end, and `D` fills all of
  it again. Three cells of the block on the left are gone and the fill is
  six cells longer (`round`);
- the cells are `1 0`: `B` turns, `C` runs right over all the ones and `D`
  comes back as a fill of two. The fill of `n` cells is now a block of
  `n + 2` ones on the left (`restart`). This is the free round.

So with a block of `m` ones left of the head and a fill of `n` to its right,
`(m, n) ↦ (m − 3, n + 6)` down to `m < 3` (`reduce`). There `m = 1` halts,
`m = 0` lets the fill through to what lies beyond the block, and `m = 2`
restarts as `(n + 6j + 2, 2)` where `m = 3j + 2`. From `n = 2` that is
`3(2j + 1) + 1`, which halts: a restart from a fill of two is never followed
by another. So there are at most two restarts in a row, and the block is
passed or the machine halts (`block`). By induction on the left half-tape,
every fill halts or runs into blanks on the left (`settles_fill`).

**The certificate** is the three-part one of `Utmost/Exempt.lean`:

- `machineClosed`: `D` on a blank with blanks to its left;
- `machineExempt`: every configuration whose right half-tape is a block of
  ones, with `exempt_settles`, the argument above;
- `machineRank`, a rank that falls at every step between configurations
  outside both. It has to deal with a right half-tape that is not a block of
  ones.

No rank was found for this machine without an exempt set, or with the starts
of rounds exempt (`decidability/targets/4x2-structure.md`, 23.7 and 24). The
definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '---1LB_0RC0RB_0RD1RC_1LD1LA' --exempt 'ABCD:.*[.]1*' --lean machine
```

unchanged. `decided` is the result.
-/

namespace Decidability.M4N2.Hard.M32

/-- Standard-format TM (4, 2): `---1LB_0RC0RB_0RD1RC_1LD1LA` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 2 3
    [0, 1, 1, 1]
    [0, 1, 2, 1, 2, 2]
    0x1c0000

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `ABCD:.*[.]1*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 3 0x6db6db6db6db

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 2 3 1 2 0x1 0x1 0x55 0x555 0xc30c30c30c00400c20c30c00,
  .ofPacked 4 2 2 3 2 1 0x1 0x1 0x5351 0x5f9999 0x100100500b00100300500000000000900000100200500000,
  .ofPacked 4 2 2 3 1 3 0x1 0x1 0x249 0x9249 0xa06008000602020000000010000003020000,
  .ofPacked 4 2 2 3 2 1 0x1 0x1 0x1b91 0xd99999 0x500300000300000000000000000000000200000000000]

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

/-! ## States, symbols and the classes of the certificate -/

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

theorem symbol_cases (x : Fin 2) : x = O ∨ x = I := by revert x; decide

theorem state_cases (q : Fin 4) : q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by revert q; decide

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_reaches {c c' : Config 4 2} (h : Reaches machine c c') (h' : Settles c') :
    Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

/-- The right automaton has three states: `0` for a blank half-tape, `1` for a
    block of ones next to the head with blanks beyond, `2` for any other. -/
theorem classR_spec (r : List (Fin 2)) :
    machineClosed.classR r < 3 ∧ (machineClosed.classR r = 0 → SameCells r []) ∧
      (machineClosed.classR r ≤ 1 → ∃ k, SameCells r (List.replicate k I)) := by
  induction r with
  | nil => exact ⟨by decide, fun _ => SameCells.refl _, fun _ => ⟨0, SameCells.refl _⟩⟩
  | cons x xs ih =>
    obtain ⟨hlt, h0, h1⟩ := ih
    have hc : machineClosed.classR xs = 0 ∨ machineClosed.classR xs = 1 ∨
        machineClosed.classR xs = 2 := by omega
    show machineClosed.dR (machineClosed.classR xs) x.val < 3 ∧
      (machineClosed.dR (machineClosed.classR xs) x.val = 0 → _) ∧
      (machineClosed.dR (machineClosed.classR xs) x.val ≤ 1 → _)
    rcases hc with hc | hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc]
    · exact ⟨by decide, fun _ => (h0 hc).blank_cons, fun _ => ⟨0, (h0 hc).blank_cons⟩⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun _ => ⟨1, (h0 hc).cons I⟩⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · refine ⟨by decide, fun h => absurd h (by decide), fun _ => ?_⟩
      obtain ⟨k, hk⟩ := h1 (by omega)
      exact ⟨k + 1, hk.cons I⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- The closed set holds `D` on a blank with blanks to its left. -/
theorem closed_D : ∀ b : Fin 3, machineClosed.nonhalt 0 3 0 b.val = true := by decide

/-- The classes `machineExempt` marks: the right half-tape is a block of
    ones. -/
theorem machineExempt_spec : ∀ (a : Fin 2) (q : Fin 4) (s : Fin 2) (b : Fin 3),
    machineExempt a.val q.val s.val b.val = true → b.val ≤ 1 := by
  decide

/-! ## Fills, rounds and restarts -/

/-- `D` on the first cell of `L`, with a fill of `n` ones and then blanks to
    its right. -/
def Y (L : List (Fin 2)) (n : Nat) : Config 4 2 :=
  .running sD (Tape.atL L (List.replicate n I))

/-- `D` on a blank with blanks to its left fills them for ever. -/
theorem settles_nil (n : Nat) : Settles (Y [] n) :=
  ⟨0, closed_D ⟨machineClosed.classR (List.replicate n I), (classR_spec _).1⟩⟩

/-- A fill takes a blank. -/
theorem fill_step (L : List (Fin 2)) (n : Nat) : Reaches machine (Y (O :: L) n) (Y L (n + 1)) :=
  Reaches.atL_left machine (q := sD) (a := O) (w := I) (q' := sD) rfl L _

/-- A fill crosses a stretch of blanks. -/
theorem fill_run : ∀ (i : Nat) (L : List (Fin 2)) (n : Nat),
    Reaches machine (Y (List.replicate i O ++ L) n) (Y L (n + i))
  | 0, L, n => Reaches.refl machine _
  | i + 1, L, n => by
    have h := fill_run i L (n + 1)
    rw [show n + 1 + i = n + (i + 1) by omega] at h
    exact (fill_step (List.replicate i O ++ L) n).trans h

theorem loopsC : machine.loops .R sC I = true := rfl
theorem loopsB : machine.loops .R sB I = true := rfl

/-- `C` passes a block of ones on its way right. -/
theorem sweepC (k : Nat) (L : List (Fin 2)) :
    Reaches machine (.running sC (Tape.atR L (List.replicate k I)))
      (.running sC (Tape.atR (List.replicate k I ++ L) [])) := by
  have h := Reaches.sweepR machine sC (List.replicate k I) (all_replicate_of loopsC k) L []
  rw [List.append_nil, List.reverse_replicate, List.map_replicate] at h
  exact h

/-- `B` erases a block of ones on its way right. -/
theorem sweepB (k : Nat) (L : List (Fin 2)) :
    Reaches machine (.running sB (Tape.atR L (List.replicate k I)))
      (.running sB (Tape.atR (List.replicate k O ++ L) [])) := by
  have h := Reaches.sweepR machine sB (List.replicate k I) (all_replicate_of loopsB k) L []
  rw [List.append_nil, List.reverse_replicate, List.map_replicate] at h
  exact h

/-- `C` on the blank past the right end: `D` turns one cell further and fills
    back to where `C` was. -/
theorem turnC (L : List (Fin 2)) : Reaches machine (.running sC (Tape.atR L [])) (Y L 2) := by
  have s1 : Reaches machine (.running sC (Tape.atR L [])) (.running sD (Tape.atR (O :: L) [])) :=
    Reaches.atR_right machine (q := sC) (a := O) (w := O) (q' := sD) rfl L []
  have s2 : Reaches machine (.running sD (Tape.atR (O :: L) [])) (Y (O :: L) 1) :=
    Reaches.atR_nil_left machine (q := sD) (w := I) (q' := sD) rfl (O :: L)
  exact (s1.trans s2).trans (fill_step L 1)

/-- `B` on the blank past the right end: `C` and `D` step on, and `D` fills
    back to where `B` was. -/
theorem turnB (L : List (Fin 2)) : Reaches machine (.running sB (Tape.atR L [])) (Y L 3) := by
  have s1 : Reaches machine (.running sB (Tape.atR L [])) (.running sC (Tape.atR (O :: L) [])) :=
    Reaches.atR_right machine (q := sB) (a := O) (w := O) (q' := sC) rfl L []
  exact (s1.trans (turnC (O :: L))).trans (fill_step L 2)

/-- `A` on a blank halts. -/
theorem halts_A (L R : List (Fin 2)) : Halts machine (.running sA (Tape.atL (O :: L) R)) :=
  ⟨1, step_atL_halt machine (q := sA) (a := O) rfl L R⟩

/-- A fill meets a one with a blank beyond it: `A` halts. -/
theorem halts_one (L : List (Fin 2)) (n : Nat) : Halts machine (Y (I :: O :: L) n) :=
  (Reaches.atL_left machine (q := sD) (a := I) (w := I) (q' := sA) rfl (O :: L) _).halts_of
    (halts_A L _)

/-- The same at the left end of the tape. -/
theorem halts_one_nil (n : Nat) : Halts machine (Y [I] n) :=
  (Reaches.atL_left machine (q := sD) (a := I) (w := I) (q' := sA) rfl [] _).halts_of
    (halts_A [] _)

/-- A fill meets a one: `A` and `B` step on to the second cell beyond it. -/
theorem meet (L : List (Fin 2)) (n : Nat) :
    Reaches machine (Y (I :: I :: L) n)
      (.running sB (Tape.atL L (List.replicate (n + 2) I))) :=
  (Reaches.atL_left machine (q := sD) (a := I) (w := I) (q' := sA) rfl (I :: L) _).trans
    (Reaches.atL_left machine (q := sA) (a := I) (w := I) (q' := sB) rfl L _)

/-- A round: a fill of `n` meets three ones, and comes back past them as a
    fill of `n + 6`. -/
theorem round (L : List (Fin 2)) (n : Nat) :
    Reaches machine (Y (I :: I :: I :: L) n) (Y L (n + 6)) := by
  have s1 := meet (I :: L) n
  have s2 : Reaches machine (.running sB (Tape.atL (I :: L) (List.replicate (n + 2) I)))
      (.running sB (Tape.atR (List.replicate (n + 3) O ++ L) [])) := sweepB (n + 3) L
  have s3 := fill_run (n + 3) L 3
  rw [show 3 + (n + 3) = n + 6 by omega] at s3
  exact ((s1.trans s2).trans (turnB _)).trans s3

/-- `B` on a blank, with `n` ones to its right: `C` runs over them and `D`
    comes back as a fill of two. -/
theorem bounce (L : List (Fin 2)) (n : Nat) :
    Reaches machine (.running sB (Tape.atL (O :: L) (List.replicate n I)))
      (Y (List.replicate n I ++ O :: L) 2) := by
  have s1 : Reaches machine (.running sB (Tape.atL (O :: L) (List.replicate n I)))
      (.running sC (Tape.atR (O :: L) (List.replicate n I))) :=
    Reaches.atL_right machine (q := sB) (a := O) (w := O) (q' := sC) rfl L _
  exact (s1.trans (sweepC n (O :: L))).trans (turnC _)

/-- The same at the left end of the tape. -/
theorem bounce_nil (n : Nat) :
    Reaches machine (.running sB (Tape.atL [] (List.replicate n I)))
      (Y (List.replicate n I ++ [O]) 2) :=
  bounce [] n

/-- The free round: a fill of `n` meets `1 1 0` and becomes a block of
    `n + 2` ones with a fill of two behind it. -/
theorem restart (L : List (Fin 2)) (n : Nat) :
    Reaches machine (Y (I :: I :: O :: L) n) (Y (List.replicate (n + 2) I ++ O :: L) 2) :=
  (meet (O :: L) n).trans (bounce L (n + 2))

theorem restart_nil (n : Nat) :
    Reaches machine (Y [I, I] n) (Y (List.replicate (n + 2) I ++ [O]) 2) :=
  (meet [] n).trans (bounce_nil (n + 2))

/-! ## A block of ones on the left -/

/-- Rounds take a block three cells at a time. -/
theorem reduce (L : List (Fin 2)) : ∀ (j r n : Nat),
    Settles (Y (List.replicate r I ++ O :: L) (n + 6 * j)) →
      Settles (Y (List.replicate (3 * j + r) I ++ O :: L) n)
  | 0, r, n, h => by
    rw [show 3 * 0 + r = r by omega]
    exact h
  | j + 1, r, n, h => by
    rw [show 3 * (j + 1) + r = (3 * j + r) + 3 by omega]
    refine settles_of_reaches (round (List.replicate (3 * j + r) I ++ O :: L) n) ?_
    refine reduce L j r (n + 6) ?_
    rw [show n + 6 + 6 * j = n + 6 * (j + 1) by omega]
    exact h

/-- A fill gets past a block of ones with a blank beyond it, or the machine
    halts: whatever the fill and the block, if every fill that reaches the
    cells beyond the blank settles. -/
theorem block (L : List (Fin 2)) (hL : ∀ n, Settles (Y L n)) :
    ∀ m n, Settles (Y (List.replicate m I ++ O :: L) n) := by
  -- the three residues of the block, for any fill
  have p0 : ∀ j n, Settles (Y (List.replicate (3 * j + 0) I ++ O :: L) n) := fun j n =>
    reduce L j 0 n (settles_of_reaches (fill_step L _) (hL _))
  have p1 : ∀ j n, Settles (Y (List.replicate (3 * j + 1) I ++ O :: L) n) := fun j n =>
    reduce L j 1 n (settles_of_halts (halts_one L _))
  have step2 : ∀ n, Settles (Y (List.replicate (n + 2) I ++ O :: L) 2) →
      Settles (Y (List.replicate 2 I ++ O :: L) n) := fun n h =>
    settles_of_reaches (restart L n) h
  -- a restart from a fill of two lands in the residue that halts
  have p2two : ∀ j, Settles (Y (List.replicate (3 * j + 2) I ++ O :: L) 2) := fun j => by
    refine reduce L j 2 2 (step2 _ ?_)
    rw [show 2 + 6 * j + 2 = 3 * (2 * j + 1) + 1 by omega]
    exact p1 _ 2
  have ptwo : ∀ m, Settles (Y (List.replicate m I ++ O :: L) 2) := fun m => by
    have hm : m = 3 * (m / 3) + 0 ∨ m = 3 * (m / 3) + 1 ∨ m = 3 * (m / 3) + 2 := by omega
    rcases hm with hm | hm | hm <;> rw [hm]
    · exact p0 _ 2
    · exact p1 _ 2
    · exact p2two _
  have p2 : ∀ j n, Settles (Y (List.replicate (3 * j + 2) I ++ O :: L) n) := fun j n =>
    reduce L j 2 n (step2 _ (ptwo _))
  intro m n
  have hm : m = 3 * (m / 3) + 0 ∨ m = 3 * (m / 3) + 1 ∨ m = 3 * (m / 3) + 2 := by omega
  rcases hm with hm | hm | hm <;> rw [hm]
  · exact p0 _ n
  · exact p1 _ n
  · exact p2 _ n

/-! ## Every exempt configuration halts or enters the closed set -/

/-- A fill halts or runs into blanks on the left, by induction on the left
    half-tape. -/
theorem settles_fill : ∀ (N : Nat) (L : List (Fin 2)), L.length ≤ N → ∀ n, Settles (Y L n)
  | _, [], _, n => settles_nil n
  | 0, _ :: _, h, _ => absurd h (by simp)
  | N + 1, x :: L, h, n => by
    have hL : L.length ≤ N := by
      rw [List.length_cons] at h
      omega
    rcases symbol_cases x with rfl | rfl
    · exact settles_of_reaches (fill_step L n) (settles_fill N L hL _)
    · match L, hL with
      | [], _ => exact settles_of_halts (halts_one_nil n)
      | y :: L1, hL1 =>
        rcases symbol_cases y with rfl | rfl
        · exact settles_of_halts (halts_one L1 n)
        · match L1, hL1 with
          | [], _ => exact settles_of_reaches (restart_nil n) (block [] settles_nil _ _)
          | z :: L2, hL2 =>
            have hL2' : L2.length ≤ N := by
              simp only [List.length_cons] at hL2
              omega
            rcases symbol_cases z with rfl | rfl
            · exact settles_of_reaches (restart L2 n)
                (block L2 (fun n' => settles_fill N L2 hL2' n') _ _)
            · exact settles_of_reaches (round L2 n) (settles_fill N L2 hL2' _)

/-- `B` on any cell with a block of ones and then blanks to its right. -/
theorem settles_B (L : List (Fin 2)) (k : Nat) :
    Settles (.running sB (Tape.atL L (List.replicate k I))) := by
  match L with
  | [] => exact settles_of_reaches (bounce_nil k) (settles_fill _ _ (Nat.le_refl _) _)
  | x :: L =>
    rcases symbol_cases x with rfl | rfl
    · exact settles_of_reaches (bounce L k) (settles_fill _ _ (Nat.le_refl _) _)
    · have s1 : Reaches machine (.running sB (Tape.atL (I :: L) (List.replicate k I)))
          (.running sB (Tape.atR (List.replicate (k + 1) O ++ L) [])) := sweepB (k + 1) L
      exact settles_of_reaches (s1.trans (turnB _)) (settles_fill _ _ (Nat.le_refl _) _)

/-- Any state on any cell, with a block of ones and then blanks to its
    right. -/
theorem settles_ones (q : Fin 4) (L : List (Fin 2)) (x : Fin 2) (k : Nat) :
    Settles (.running q (Tape.atL (x :: L) (List.replicate k I))) := by
  rcases state_cases q with rfl | rfl | rfl | rfl
  · rcases symbol_cases x with rfl | rfl
    · exact settles_of_halts (halts_A L _)
    · exact settles_of_reaches
        (Reaches.atL_left machine (q := sA) (a := I) (w := I) (q' := sB) rfl L _)
        (settles_B L (k + 1))
  · exact settles_B (x :: L) k
  · rcases symbol_cases x with rfl | rfl
    · -- `C` on a 0 steps on, and `D` starts on the next cell
      have s1 : Reaches machine (.running sC (Tape.atL (O :: L) (List.replicate k I)))
          (.running sD (Tape.atR (O :: L) (List.replicate k I))) :=
        Reaches.atL_right machine (q := sC) (a := O) (w := O) (q' := sD) rfl L _
      refine settles_of_reaches s1 ?_
      cases k with
      | zero => exact settles_fill _ (O :: O :: L) (Nat.le_refl _) 0
      | succ k => exact settles_fill _ (I :: O :: L) (Nat.le_refl _) k
    · -- `C` on a 1 runs right over the ones, and `D` comes back
      have s1 : Reaches machine (.running sC (Tape.atL (I :: L) (List.replicate k I)))
          (.running sC (Tape.atR (List.replicate (k + 1) I ++ L) [])) := sweepC (k + 1) L
      exact settles_of_reaches (s1.trans (turnC _)) (settles_fill _ _ (Nat.le_refl _) _)
  · exact settles_fill _ (x :: L) (Nat.le_refl _) k

/-- Every configuration in a class of `machineExempt` halts or enters the
    closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hlt, _, h1⟩ := classR_spec t.right
  have hl : machineClosed.classL t.left < 2 := by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    exact machineClosed.classL_lt hL hdL t.left
  obtain ⟨k, hk⟩ := h1 (machineExempt_spec ⟨machineClosed.classL t.left, hl⟩ q t.head
    ⟨machineClosed.classR t.right, hlt⟩ h)
  have same : t.Same (Tape.atL (t.head :: t.left) (List.replicate k I)) :=
    ⟨rfl, SameCells.refl _, hk⟩
  refine (Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine
    (c := .running q t) (c' := .running q (Tape.atL (t.head :: t.left) (List.replicate k I)))
    ⟨rfl, same⟩).mpr ?_
  exact settles_ones q t.left t.head k

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `---1LB_0RC0RB_0RD1RC_1LD1LA` halts from a configuration exactly when
    `decider` says so. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

end Decidability.M4N2.Hard.M32
