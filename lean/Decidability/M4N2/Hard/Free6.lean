import Utmost.Exempt

/-!
# `---1LB_0RC0LA_1RD1RC_1LB1LD` is decided: every run halts

One of the three halting free loops of
`decidability/targets/4x2-structure.md`, 23.5.
`A`: 0 halts, 1 → 1LB. `B`: 0 → 0RC, 1 → 0LA. `C`: 0 → 1RD, 1 → 1RC.
`D`: 0 → 1LB, 1 → 1LD.

**What it does.** Take `C` on the blank past the right end of a block of `n`
ones, on a tape that is otherwise blank (`Z n`). `C` and `D` write two more
ones and `B` starts back over the block (`start`): `B` erases
its one and `A` keeps the next, two cells at a time (`pass`).

- `n` even: `A` is on the blank at the far end, and the machine halts
  (`halt_even`).
- `n` odd: `B` is on that blank, and the cells `B` erased are every other
  one of the block, starting one cell from the blank.
  Now `B` turns on the blank, `C` runs right to the first erased cell and
  fills it, `D` runs back and fills the blank `B` turned on, and
  `B` is on the next blank: one cell restored, one added on the left
  (`restore`). When every erased cell is restored `C` runs to the right end.
  The block has `n + 2` cells and one more for each of the `(n + 1)/2`
  erased: `Z n` leads to `Z ((3n + 5)/2)` (`round`).

So `n + 5` is multiplied by `3/2` and loses a factor of 2 each round, and
the machine halts after as many rounds as 2 divides `n + 5` (`halts_Z`, by
induction on a power of 2 that does not divide `n + 5`). The loop needs no
input: it restarts from the tape alone.

**The certificate** is the three-part one of `Utmost/Exempt.lean`:

- `machineClosed` is empty: every run of this machine halts;
- `machineExempt`: the configurations `Z n`, which cut the loop, with
  `exempt_settles`, the argument above;
- `machineRank`, a rank that falls at every step between configurations
  outside it. It has to deal with every other tape, and does.

The definitions from `machine` to `machine_decided_of_exempt` are the output
of

```bash
cargo run --release -- rank '---1LB_0RC0LA_1RD1RC_1LB1LD' --exempt 'C:1*[0]' --lean machine
```

unchanged. `decided` is the result, and `halts_all` what it comes to here.
-/

namespace Decidability.M4N2.Hard.Free6

/-- Standard-format TM (4, 2): `---1LB_0RC0LA_1RD1RC_1LB1LD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 3 2
    [0, 1, 2, 1, 2, 2]
    [0, 1, 1, 1]
    0x0

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `C:1*[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 2 0x1000100

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0x6db6db75c70049341051c4c04d34102504c0,
  .ofPacked 4 2 3 2 2 1 0x1 0x3 0x179391 0x1f15 0x155d113130701000117050b0f0305000303050b000305000,
  .ofPacked 4 2 3 2 1 2 0x1 0x1 0x555 0x55 0xc00808000040040,
  .ofPacked 4 2 3 2 2 1 0x3 0x3 0x9f1133 0xd1d5 0x4555765550f0f00004000000102010000000000000000000,
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0xc2d5ce818800000000018000000000000000,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0x79b951 0x9d59 0x50000000500050002100203050005000a020a00000200000,
  .ofPacked 4 2 3 2 1 3 0x1 0x1 0x9249 0x249 0xdc0200000000a20400018000,
  .ofPacked 4 2 3 2 2 1 0x1 0x1 0x99b999 0xd999 0x50003000000000000000000000000000]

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

/-- A block of `k` ones. -/
abbrev ones (k : Nat) : List (Fin 2) := List.replicate k I

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

/-- If `2ʲ` divides `3x` it divides `x`. -/
theorem two_pow_dvd_of_three_mul : ∀ (j x : Nat), 2 ^ j ∣ 3 * x → 2 ^ j ∣ x
  | 0, x, _ => by rw [Nat.pow_zero]; exact Nat.one_dvd x
  | j + 1, x, ⟨c, hc⟩ => by
    have hu : 3 * x = 2 * (2 ^ j * c) := by
      rw [hc, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
    obtain ⟨d, hd⟩ := two_pow_dvd_of_three_mul j (x / 2) ⟨c, by omega⟩
    exact ⟨d, by rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc, ← hd]; omega⟩

/-- The left automaton has three states: `0` for a blank half-tape, `1` for a
    block of ones next to the head with blanks beyond, `2` for any other. -/
theorem classL_spec (l : List (Fin 2)) :
    machineClosed.classL l < 3 ∧ (machineClosed.classL l = 0 → SameCells l []) ∧
      (machineClosed.classL l ≤ 1 → ∃ k, SameCells l (ones k)) := by
  induction l with
  | nil => exact ⟨by decide, fun _ => SameCells.refl _, fun _ => ⟨0, SameCells.refl _⟩⟩
  | cons x xs ih =>
    obtain ⟨hlt, h0, h1⟩ := ih
    have hc : machineClosed.classL xs = 0 ∨ machineClosed.classL xs = 1 ∨
        machineClosed.classL xs = 2 := by omega
    show machineClosed.dL (machineClosed.classL xs) x.val < 3 ∧
      (machineClosed.dL (machineClosed.classL xs) x.val = 0 → _) ∧
      (machineClosed.dL (machineClosed.classL xs) x.val ≤ 1 → _)
    rcases hc with hc | hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc]
    · exact ⟨by decide, fun _ => (h0 hc).blank_cons, fun _ => ⟨0, (h0 hc).blank_cons⟩⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun _ => ⟨1, (h0 hc).cons I⟩⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · refine ⟨by decide, fun h => absurd h (by decide), fun _ => ?_⟩
      obtain ⟨k, hk⟩ := h1 (by omega)
      exact ⟨k + 1, hk.cons I⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- The right automaton has two states: `0` for a blank half-tape, `1` for
    any other. -/
theorem classR_spec (r : List (Fin 2)) :
    machineClosed.classR r < 2 ∧ (machineClosed.classR r = 0 → SameCells r []) := by
  induction r with
  | nil => exact ⟨by decide, fun _ => SameCells.refl _⟩
  | cons x xs ih =>
    obtain ⟨hlt, h0⟩ := ih
    have hc : machineClosed.classR xs = 0 ∨ machineClosed.classR xs = 1 := by omega
    show machineClosed.dR (machineClosed.classR xs) x.val < 2 ∧
      (machineClosed.dR (machineClosed.classR xs) x.val = 0 → _)
    rcases hc with hc | hc <;> rcases symbol_cases x with rfl | rfl <;> rw [hc]
    · exact ⟨by decide, fun _ => (h0 hc).blank_cons⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, fun h => absurd h (by decide)⟩

/-- The classes `machineExempt` marks: `C` on a blank, with a block of ones
    and then blanks to its left and blanks to its right. -/
theorem machineExempt_spec : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineExempt a.val q.val s.val b.val = true → a.val ≤ 1 ∧ q = sC ∧ s = O ∧ b.val = 0 := by
  decide

/-! ## The round -/

/-- `k` pairs `0 1` and then `R`: a stretch of a block with every other cell
    erased. -/
def zo : Nat → List (Fin 2) → List (Fin 2)
  | 0, R => R
  | k + 1, R => O :: I :: zo k R

theorem zo_shift : ∀ (k : Nat) (R : List (Fin 2)), zo k (O :: I :: R) = O :: I :: zo k R
  | 0, _ => rfl
  | k + 1, R => by
    show O :: I :: zo k (O :: I :: R) = _
    rw [zo_shift k R]
    rfl

/-- `C` on the blank past the right end of a block of `n` ones, on a tape
    that is otherwise blank. The blank at the far end of the block is written
    out. -/
def Z (n : Nat) : Config 4 2 := .running sC (Tape.atR (ones n ++ [O]) [])

/-- `B` on the blank at the left end of the tape, with `a` ones, `k` pairs
    `0 1` and `R` to its right. -/
def W (a k : Nat) (R : List (Fin 2)) : Config 4 2 :=
  .running sB (Tape.atL [] (ones a ++ zo k R))

theorem loopsC : machine.loops .R sC I = true := rfl
theorem loopsD : machine.loops .L sD I = true := rfl

/-- `C` passes a block of ones on its way right. -/
theorem sweepC (k : Nat) (L R : List (Fin 2)) :
    Reaches machine (.running sC (Tape.atR L (ones k ++ R)))
      (.running sC (Tape.atR (ones k ++ L) R)) := by
  have h := Reaches.sweepR machine sC (ones k) (all_replicate_of loopsC k) L R
  rw [List.reverse_replicate, List.map_replicate] at h
  exact h

/-- `D` passes a block of ones on its way left. -/
theorem sweepD (k : Nat) (L R : List (Fin 2)) :
    Reaches machine (.running sD (Tape.atL (ones k ++ L) R))
      (.running sD (Tape.atL L (ones k ++ R))) := by
  have h := Reaches.sweepL machine sD (ones k) (all_replicate_of loopsD k) L R
  rw [List.reverse_replicate, List.map_replicate] at h
  exact h

/-- `C` and `D` write two ones at the right end, and `B` starts back. -/
theorem start (n : Nat) :
    Reaches machine (Z n) (.running sB (Tape.atL (ones (n + 1) ++ [O]) [I])) :=
  (Reaches.atR_right machine (q := sC) (a := O) (w := I) (q' := sD) rfl (ones n ++ [O]) []).trans
    (Reaches.atR_nil_left machine (q := sD) (w := I) (q' := sB) rfl (I :: (ones n ++ [O])))

/-- `k` pairs `1 0` and then `R`. -/
def oz : Nat → List (Fin 2) → List (Fin 2)
  | 0, R => R
  | k + 1, R => I :: O :: oz k R

theorem oz_shift : ∀ (k : Nat) (R : List (Fin 2)), oz k (I :: O :: R) = I :: O :: oz k R
  | 0, _ => rfl
  | k + 1, R => by
    show I :: O :: oz k (I :: O :: R) = _
    rw [oz_shift k R]
    rfl

/-- Pairs `1 0` before a one are a one before pairs `0 1`. -/
theorem oz_one : ∀ (k : Nat) (R : List (Fin 2)), oz k (I :: R) = I :: zo k R
  | 0, _ => rfl
  | k + 1, R => by
    show I :: O :: oz k (I :: R) = _
    rw [oz_one k R]
    rfl

/-- Two cells of the way back: `B` erases a one and `A` keeps the next. -/
theorem pass2 (X R : List (Fin 2)) :
    Reaches machine (.running sB (Tape.atL (I :: I :: X) R))
      (.running sB (Tape.atL X (I :: O :: R))) :=
  (Reaches.atL_left machine (q := sB) (a := I) (w := O) (q' := sA) rfl (I :: X) R).trans
    (Reaches.atL_left machine (q := sA) (a := I) (w := I) (q' := sB) rfl X (O :: R))

/-- The way back over `2k` ones leaves `k` pairs `1 0`. -/
theorem pass : ∀ (k : Nat) (X R : List (Fin 2)),
    Reaches machine (.running sB (Tape.atL (ones (2 * k) ++ X) R))
      (.running sB (Tape.atL X (oz k R)))
  | 0, _, _ => Reaches.refl machine _
  | k + 1, X, R => by
    have s1 : Reaches machine (.running sB (Tape.atL (ones (2 * (k + 1)) ++ X) R))
        (.running sB (Tape.atL (ones (2 * k) ++ X) (I :: O :: R))) :=
      pass2 (ones (2 * k) ++ X) R
    have s2 := pass k X (I :: O :: R)
    rw [oz_shift] at s2
    exact s1.trans s2

/-- An even block: `A` comes to the blank at its far end and halts. -/
theorem halt_even (m : Nat) : Halts machine (Z (2 * m)) := by
  have s1 := start (2 * m)
  rw [show ones (2 * m + 1) ++ [O] = ones (2 * m) ++ I :: [O] from
    (replicate_append_cons (2 * m) I [O]).symm] at s1
  have s2 := pass m (I :: [O]) [I]
  have s3 : Reaches machine (.running sB (Tape.atL (I :: [O]) (oz m [I])))
      (.running sA (Tape.atL [O] (O :: oz m [I]))) :=
    Reaches.atL_left machine (q := sB) (a := I) (w := O) (q' := sA) rfl [O] _
  exact ((s1.trans s2).trans s3).halts_of
    ⟨1, step_atL_halt machine (q := sA) (a := O) rfl [] (O :: oz m [I])⟩

/-- An odd block: `B` comes to the blank at its far end, with every other
    cell of the block erased behind it. -/
theorem back_odd (m : Nat) : Reaches machine (Z (2 * m + 1)) (W 1 (m + 1) []) := by
  have s1 : Reaches machine (Z (2 * m + 1))
      (.running sB (Tape.atL (ones (2 * (m + 1)) ++ [O]) [I])) := start (2 * m + 1)
  have s2 := pass (m + 1) [O] [I]
  rw [oz_one] at s2
  exact s1.trans s2

/-- One cell restored: `B` turns on the blank, `C` runs to the first erased
    cell and fills it, `D` runs back and fills the blank, and `B` is on the
    next blank. -/
theorem restore (a k : Nat) (R : List (Fin 2)) :
    Reaches machine (W a (k + 1) R) (W (a + 3) k R) := by
  have s1 : Reaches machine (W a (k + 1) R)
      (.running sC (Tape.atR [O] (ones a ++ zo (k + 1) R))) :=
    Reaches.atR_right machine (q := sB) (a := O) (w := O) (q' := sC) rfl [] _
  have s2 := sweepC a [O] (zo (k + 1) R)
  have s3 : Reaches machine (.running sC (Tape.atR (ones a ++ [O]) (zo (k + 1) R)))
      (.running sD (Tape.atR (I :: (ones a ++ [O])) (I :: zo k R))) :=
    Reaches.atR_right machine (q := sC) (a := O) (w := I) (q' := sD) rfl _ _
  have s4 : Reaches machine (.running sD (Tape.atR (I :: (ones a ++ [O])) (I :: zo k R)))
      (.running sD (Tape.atL (ones (a + 1) ++ [O]) (I :: zo k R))) :=
    Reaches.atR_left machine (q := sD) (a := I) (w := I) (q' := sD) rfl _ _
  have s5 := sweepD (a + 1) [O] (I :: zo k R)
  have e : I :: (ones (a + 1) ++ I :: zo k R) = ones (a + 3) ++ zo k R := by
    rw [replicate_append_cons]
    rfl
  have s6 : Reaches machine (.running sD (Tape.atL [O] (ones (a + 1) ++ I :: zo k R)))
      (W (a + 3) k R) := by
    have s := Reaches.atL_left machine (q := sD) (a := O) (w := I) (q' := sB) rfl []
      (ones (a + 1) ++ I :: zo k R)
    rw [e] at s
    exact s
  exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6

/-- Every erased cell restored, one at a time. -/
theorem restores : ∀ (k a : Nat) (R : List (Fin 2)),
    Reaches machine (W a k R) (W (a + 3 * k) 0 R)
  | 0, _, _ => Reaches.refl machine _
  | k + 1, a, R => by
    have s := restores k (a + 3) R
    rw [show a + 3 + 3 * k = a + 3 * (k + 1) by omega] at s
    exact (restore a k R).trans s

/-- The run to the right end when every cell is restored. -/
theorem finish (a : Nat) : Reaches machine (W a 0 []) (Z a) := by
  have s1 : Reaches machine (W a 0 []) (.running sC (Tape.atR [O] (ones a ++ []))) :=
    Reaches.atR_right machine (q := sB) (a := O) (w := O) (q' := sC) rfl [] _
  exact s1.trans (sweepC a [O] [])

/-- The round: `n = 2m + 1` ones become `3m + 4`, which is `(3n + 5)/2`. -/
theorem round (m : Nat) : Reaches machine (Z (2 * m + 1)) (Z (3 * m + 4)) := by
  have s1 := back_odd m
  have s2 := restores (m + 1) 1 []
  have s3 := finish (1 + 3 * (m + 1))
  rw [show 1 + 3 * (m + 1) = 3 * m + 4 by omega] at s2 s3
  exact (s1.trans s2).trans s3

/-! ## Every exempt configuration halts -/

/-- `Z n` halts: `n + 5` is multiplied by `3/2` each round. The induction is
    on a power of 2 that does not divide `n + 5`. -/
theorem halts_Z : ∀ (j n : Nat), ¬ 2 ^ j ∣ n + 5 → Halts machine (Z n)
  | 0, n, h => absurd (by rw [Nat.pow_zero]; exact Nat.one_dvd _) h
  | j + 1, n, h => by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [show n = 2 * (n / 2) by omega]
      exact halt_even _
    · rw [show n = 2 * (n / 2) + 1 by omega]
      refine (round (n / 2)).halts_of (halts_Z j _ fun hd => h ?_)
      have h3 : 2 ^ j ∣ 3 * (n / 2 + 3) := by
        rw [show 3 * (n / 2 + 3) = 3 * (n / 2) + 4 + 5 by omega]
        exact hd
      obtain ⟨d, hd'⟩ := two_pow_dvd_of_three_mul j _ h3
      exact ⟨d, by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 d, ← Nat.mul_assoc, ← hd']
        omega⟩

/-- Every configuration in a class of `machineExempt` halts. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  obtain ⟨hlt, _, h1⟩ := classL_spec t.left
  obtain ⟨hrt, hr0⟩ := classR_spec t.right
  obtain ⟨ha, hq, hs, hb⟩ := machineExempt_spec ⟨machineClosed.classL t.left, hlt⟩ q t.head
    ⟨machineClosed.classR t.right, hrt⟩ h
  subst hq
  obtain ⟨k, hk⟩ := h1 ha
  have same : t.Same (Tape.atR (ones k ++ [O]) []) :=
    ⟨hs, hk.trans (sameCells_append_replicate (ones k) 1).symm, hr0 hb⟩
  refine (Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine
    (c := .running sC t) (c' := Z k) ⟨rfl, same⟩).mpr ?_
  exact settles_of_halts (halts_Z (k + 5) k fun hd =>
    absurd (Nat.le_of_dvd (by omega) hd) (Nat.not_le_of_gt (Nat.lt_pow_self (by decide))))

/-! ## The result -/

/-- Run the machine until it halts. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `---1LB_0RC0LA_1RD1RC_1LB1LD` halts from a configuration exactly when
    `decider` says so. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

/-- The closed set is empty. -/
theorem closed_empty : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 2),
    machineClosed.nonhalt a.val q.val s.val b.val = false := by
  decide

/-- Every run of the machine halts, from every state and every finite
    tape. -/
theorem halts_all (c : Config 4 2) : Halts machine c := by
  obtain ⟨k, hk⟩ :=
    Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles c
  refine ⟨k, ?_⟩
  cases hc : run machine k c with
  | halted t => rfl
  | running q t =>
    rw [hc] at hk
    have he := closed_empty ⟨machineClosed.classL t.left, (classL_spec t.left).1⟩ q t.head
      ⟨machineClosed.classR t.right, (classR_spec t.right).1⟩
    have hk' : machineClosed.nonhalt (machineClosed.classL t.left) q.val t.head.val
        (machineClosed.classR t.right) = true := hk
    rw [he] at hk'
    exact absurd hk' (by decide)

end Decidability.M4N2.Hard.Free6
