import Utmost.Exempt

/-!
# `---0LB_0RC1LD_1LB1RC_1LC1LA` is decided

Machine #18 of `decidability/targets/4x2-open.md`, a binary counter.
`A`: 0 halts, 1 → 0LB. `B`: 0 → 0RC, 1 → 1LD. `C`: 0 → 1LB, 1 → 1RC.
`D`: 0 → 1LC, 1 → 1LA.

**What it does.** `C` runs right over ones and fills the first 0 it meets.
Then a *pass* runs left over the ones behind that cell: `B` and `D` keep
theirs and `A` erases its own, so every third cell is erased (`pass`). What
happens at the first 0 the pass meets, the *wall*, depends on the state, that
is on the number `j` of ones between the wall and the cell that was filled:

- `j = 3k + 2`: `A` is on the wall and the machine halts (`halt2`).
- `j = 3k`: `B` is on the wall and turns. The erased cells are the digits of
  a binary counter, lowest next to the wall: `C` fills the first 0 digit and
  the pass erases the digits below it. The counter runs until every digit is
  1, and then `C` leaves the block to the right with `3k + 1` ones behind it
  (`count`, `countP`). This is the exponential part of the run.
- `j = 3k + 1`: `D` is on the wall and fills it, and `C` looks at the cell
  beyond it (`wall`). On a 1 it turns back at once, and the block now ends
  three cells further left (`wall_one`). On a 0 it fills that too and the
  pass goes on from there (`wall_zero`). With nothing beyond the wall the
  block grows by two cells on the left and counts again (`wall_nil`).

So the right half-tape is read one cell at a time, with the counter run to
its end between two cells, and the left half-tape is used up at a wall that
`D` meets. The counter never has to be followed by the certificate.

**The certificate** is the three-part one of `Utmost/Exempt.lean`:

- `machineClosed`, 27 × 4 side states: the right half-tape is made of
  blanks and of groups `x11`, a digit of the counter and the two ones after
  it, with at most two more ones next to the head;
- `machineExempt`: every configuration in state `C`, with `exempt_settles`,
  the argument above. It is an induction on the left half-tape beyond the
  wall (`settles_wall`), and inside it on the right half-tape (`settles_C`);
  with a blank left half-tape the induction is on the right half-tape alone
  and ends in the closed set (`settles_blank`);
- `machineRank`, a rank of two levels that falls at every step between
  configurations outside both: it only has to say that a run gets to `C`.

No rank was found for this machine without an exempt set, nor with the left
or the right half-tape a block of ones as the exempt set
(`decidability/targets/4x2-structure.md`, 23.7 and 24.5). The definitions
from `machine` to `machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '---0LB_0RC1LD_1LB1RC_1LC1LA' --exempt 'C:.*[.].*' --lean machine
```

unchanged. `decided` is the result.
-/

namespace Decidability.M4N2.Hard.M18

/-- Standard-format TM (4, 2): `---0LB_0RC1LD_1LB1RC_1LC1LA` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 27 4
    [0, 1, 0, 2, 3, 4, 5, 6, 7, 1, 5, 5, 8, 9, 10, 11, 3, 5, 12, 13, 14, 1, 15, 5, 5, 16, 17, 18, 10, 5, 19, 5, 20, 9, 5, 21, 22, 9, 5, 11, 12, 5, 23, 5, 10, 24, 17, 5, 25, 5, 26, 5, 5, 24]
    [0, 1, 2, 3, 2, 2, 0, 0]
    0x20000800000000010000010000000a00230000020000020000000000a000088900900000800000880090090000000a00030001103000000010000003000000993090a2200000030000000a00a300008a0090000000000999309000009000a3303000aaa903900a993390

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `C:.*[.].*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 4 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 27 4 1 3 0x1 0x1 0x9249249249249249249249249249249249249249 0x249249 0x249000000000241000249000249000000000249000249000492000000000492000492000249000000000249000249000249000000000241000249000492000000000492000492000249000000000249000249000249000000000041000249000add000000000cf30000e0000249000000000049000249000492000000000492000090000249000000000249000249000249000000000249000249000add000000000cc00006e40002490000000002480002490004920000000004920004920002490000000002400000480000c5000000000cf30006e4000249000000000249000249000249000000000041000249000492000000000492000090000add000000000cf30006e4000894000000000a80000098000249000000000048000249000084000000000a8000049b000084000000000aaa000098000249000000000240000048000,
  .ofPacked 4 2 27 4 2 1 0x1 0x1 0x999999999999999979999999997999999979999999797999797999 0x91111919 0x5500000000000000505000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000550000000000000050000005500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000505000055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055000000000000005050000550000000550000000000000050000000500000000000000000000000000000000000000050000000000000005000000550000000500000000000000050500000500000000000000000000000000000000000000]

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

/-! ## States, symbols and configurations -/

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

theorem symbol_cases (x : Fin 2) : x = O ∨ x = I := by revert x; decide

/-- The run from `c` halts or enters the closed set. -/
abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem settles_of_reaches {c c' : Config 4 2} (h : Reaches machine c c') (h' : Settles c') :
    Settles c :=
  Rank.reaches_of_reaches h h'

theorem settles_of_halts {c : Config 4 2} (h : Halts machine c) : Settles c :=
  Rank.reaches_settled_of_halts machineClosed machine c h

/-- A block of `k` ones. -/
abbrev ones (k : Nat) : List (Fin 2) := List.replicate k I

theorem ones_add (a : Nat) : ∀ (b : Nat) (X : List (Fin 2)),
    ones (a + b) ++ X = ones a ++ (ones b ++ X)
  | 0, _ => rfl
  | b + 1, X => by
    show I :: (ones (a + b) ++ X) = ones a ++ I :: (ones b ++ X)
    rw [ones_add a b X, replicate_append_cons]

/-- `k` digits of the counter, all 0, and then `R`: `(011)ᵏ R`. -/
def digs : Nat → List (Fin 2) → List (Fin 2)
  | 0, R => R
  | k + 1, R => O :: I :: I :: digs k R

theorem digs_shift : ∀ (k : Nat) (R : List (Fin 2)),
    digs k (O :: I :: I :: R) = O :: I :: I :: digs k R
  | 0, _ => rfl
  | k + 1, R => by
    show O :: I :: I :: digs k (O :: I :: I :: R) = _
    rw [digs_shift k R]
    rfl

/-- `C` on the first cell of `Z`, with `X` to its left. -/
def Cf (X Z : List (Fin 2)) : Config 4 2 := .running sC (Tape.atR X Z)

/-- `B` on the first cell of `X`, with `R` to its right: the pass. -/
def Pf (X R : List (Fin 2)) : Config 4 2 := .running sB (Tape.atL X R)

theorem mod3 (j : Nat) : (∃ k, j = 3 * k) ∨ (∃ k, j = 3 * k + 1) ∨ (∃ k, j = 3 * k + 2) := by
  have h : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl ⟨j / 3, by omega⟩
  · exact Or.inr (Or.inl ⟨j / 3, by omega⟩)
  · exact Or.inr (Or.inr ⟨j / 3, by omega⟩)

/-! ## Steps -/

/-- `C` passes a one. -/
theorem stepC1 (X Z : List (Fin 2)) : Reaches machine (Cf X (I :: Z)) (Cf (I :: X) Z) :=
  Reaches.atR_right machine (q := sC) (a := I) (w := I) (q' := sC) rfl X Z

/-- `C` fills a 0 and the pass starts. -/
theorem stepC0 (X Z : List (Fin 2)) : Reaches machine (Cf X (O :: Z)) (Pf X (I :: Z)) :=
  Reaches.atR_left machine (q := sC) (a := O) (w := I) (q' := sB) rfl X Z

/-- The same on the blank past the end of the right half-tape. -/
theorem stepC_nil (X : List (Fin 2)) : Reaches machine (Cf X []) (Pf X [I]) :=
  Reaches.atR_nil_left machine (q := sC) (w := I) (q' := sB) rfl X

/-- Three cells of the pass: `B` and `D` keep their ones and `A` erases
    its own. -/
theorem pass3 (X R : List (Fin 2)) :
    Reaches machine (Pf (I :: I :: I :: X) R) (Pf X (O :: I :: I :: R)) := by
  have s1 : Reaches machine (Pf (I :: I :: I :: X) R)
      (.running sD (Tape.atL (I :: I :: X) (I :: R))) :=
    Reaches.atL_left machine (q := sB) (a := I) (w := I) (q' := sD) rfl _ R
  have s2 : Reaches machine (.running sD (Tape.atL (I :: I :: X) (I :: R)))
      (.running sA (Tape.atL (I :: X) (I :: I :: R))) :=
    Reaches.atL_left machine (q := sD) (a := I) (w := I) (q' := sA) rfl _ _
  have s3 : Reaches machine (.running sA (Tape.atL (I :: X) (I :: I :: R)))
      (Pf X (O :: I :: I :: R)) :=
    Reaches.atL_left machine (q := sA) (a := I) (w := O) (q' := sB) rfl _ _
  exact (s1.trans s2).trans s3

/-- The pass over `3k` ones leaves `k` digits, all 0. -/
theorem pass : ∀ (k : Nat) (X R : List (Fin 2)),
    Reaches machine (Pf (ones (3 * k) ++ X) R) (Pf X (digs k R))
  | 0, _, _ => Reaches.refl machine _
  | k + 1, X, R => by
    have s1 : Reaches machine (Pf (ones (3 * (k + 1)) ++ X) R)
        (Pf (ones (3 * k) ++ X) (O :: I :: I :: R)) :=
      pass3 (ones (3 * k) ++ X) R
    have s2 := pass k X (O :: I :: I :: R)
    rw [digs_shift] at s2
    exact s1.trans s2

/-! ## The counter -/

theorem count_zero (a : Nat) (L Y : List (Fin 2)) :
    Reaches machine (Cf (ones (3 * a) ++ O :: L) (digs 0 (I :: Y)))
      (Cf (ones (3 * a + 3 * 0 + 1) ++ O :: L) Y) :=
  stepC1 (ones (3 * a) ++ O :: L) Y

/-- The counter runs to its end. `C` is on the lowest of `k` digits that are
    all 0, with `a` digits below it that are all 1 and the wall beyond them;
    it leaves the block on the right with every digit 1. The digits below are
    cleared and counted up again before `C` gets to the next digit, so the
    induction is on `a + k` and, inside it, on `k`. -/
theorem count (n : Nat) : ∀ (k a : Nat), a + k ≤ n → ∀ (L Y : List (Fin 2)),
    Reaches machine (Cf (ones (3 * a) ++ O :: L) (digs k (I :: Y)))
      (Cf (ones (3 * a + 3 * k + 1) ++ O :: L) Y) := by
  induction n with
  | zero =>
    intro k a h L Y
    have hk : k = 0 := by omega
    subst hk
    exact count_zero a L Y
  | succ n ihn =>
    intro k
    induction k with
    | zero =>
      intro a _ L Y
      exact count_zero a L Y
    | succ k ihk =>
      intro a h L Y
      -- `C` sets the digit and the pass clears the `a` digits below it
      have s1 : Reaches machine (Cf (ones (3 * a) ++ O :: L) (digs (k + 1) (I :: Y)))
          (Pf (ones (3 * a) ++ O :: L) (I :: I :: I :: digs k (I :: Y))) :=
        stepC0 _ _
      have s2 := pass a (O :: L) (I :: I :: I :: digs k (I :: Y))
      have s3 : Reaches machine (Pf (O :: L) (digs a (I :: I :: I :: digs k (I :: Y))))
          (Cf (O :: L) (digs a (I :: I :: I :: digs k (I :: Y)))) :=
        Reaches.atL_right machine (q := sB) (a := O) (w := O) (q' := sC) rfl L _
      -- they count up again
      have s4 := ihn a 0 (by omega) L (I :: I :: digs k (I :: Y))
      rw [show 3 * 0 + 3 * a + 1 = 3 * a + 1 by omega] at s4
      have s5 : Reaches machine (Cf (ones (3 * a + 1) ++ O :: L) (I :: I :: digs k (I :: Y)))
          (Cf (ones (3 * (a + 1)) ++ O :: L) (digs k (I :: Y))) :=
        (stepC1 _ _).trans (stepC1 _ _)
      -- and the digits above go on with one more below them
      have s6 := ihk (a + 1) (by omega) L Y
      rw [show 3 * (a + 1) + 3 * k + 1 = 3 * a + 3 * (k + 1) + 1 by omega] at s6
      exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6

/-! ## The pass at the wall -/

/-- `3k + 2` ones before the wall: `A` is on the wall and the machine
    halts. -/
theorem halt2 (k : Nat) (L R : List (Fin 2)) :
    Halts machine (Pf (ones (3 * k + 2) ++ O :: L) R) := by
  have s1 := pass k (I :: I :: O :: L) R
  rw [show ones (3 * k) ++ I :: I :: O :: L = ones (3 * k + 2) ++ O :: L from
    (ones_add (3 * k) 2 (O :: L)).symm] at s1
  have s2 : Reaches machine (Pf (I :: I :: O :: L) (digs k R))
      (.running sD (Tape.atL (I :: O :: L) (I :: digs k R))) :=
    Reaches.atL_left machine (q := sB) (a := I) (w := I) (q' := sD) rfl _ _
  have s3 : Reaches machine (.running sD (Tape.atL (I :: O :: L) (I :: digs k R)))
      (.running sA (Tape.atL (O :: L) (I :: I :: digs k R))) :=
    Reaches.atL_left machine (q := sD) (a := I) (w := I) (q' := sA) rfl _ _
  exact ((s1.trans s2).trans s3).halts_of
    ⟨1, step_atL_halt machine (q := sA) (a := O) rfl L (I :: I :: digs k R)⟩

/-- `3k` ones before the wall: `B` turns on the wall, the counter runs, and
    `C` leaves the block with one more one in it. -/
theorem countP (k : Nat) (L Y : List (Fin 2)) :
    Reaches machine (Pf (ones (3 * k) ++ O :: L) (I :: Y)) (Cf (ones (3 * k + 1) ++ O :: L) Y) := by
  have s1 := pass k (O :: L) (I :: Y)
  have s2 : Reaches machine (Pf (O :: L) (digs k (I :: Y))) (Cf (O :: L) (digs k (I :: Y))) :=
    Reaches.atL_right machine (q := sB) (a := O) (w := O) (q' := sC) rfl L _
  have s3 := count k k 0 (by omega) L Y
  rw [show 3 * 0 + 3 * k + 1 = 3 * k + 1 by omega] at s3
  exact (s1.trans s2).trans s3

/-- `3k + 1` ones before the wall: `D` fills the wall and `C` is on the cell
    beyond it. -/
theorem wall (k : Nat) (L R : List (Fin 2)) :
    Reaches machine (Pf (ones (3 * k + 1) ++ O :: L) R)
      (.running sC (Tape.atL L (I :: I :: digs k R))) := by
  have s1 := pass k (I :: O :: L) R
  rw [show ones (3 * k) ++ I :: O :: L = ones (3 * k + 1) ++ O :: L from
    (ones_add (3 * k) 1 (O :: L)).symm] at s1
  have s2 : Reaches machine (Pf (I :: O :: L) (digs k R))
      (.running sD (Tape.atL (O :: L) (I :: digs k R))) :=
    Reaches.atL_left machine (q := sB) (a := I) (w := I) (q' := sD) rfl _ _
  have s3 : Reaches machine (.running sD (Tape.atL (O :: L) (I :: digs k R)))
      (.running sC (Tape.atL L (I :: I :: digs k R))) :=
    Reaches.atL_left machine (q := sD) (a := O) (w := I) (q' := sC) rfl _ _
  exact (s1.trans s2).trans s3

/-- A one beyond the wall: `C` turns back and is on the lowest digit of a
    block that has the old wall inside it. -/
theorem wall_one (k : Nat) (L R : List (Fin 2)) :
    Reaches machine (Pf (ones (3 * k + 1) ++ O :: I :: L) R)
      (Cf (I :: I :: I :: L) (digs k R)) := by
  have s1 := wall k (I :: L) R
  have s2 : Reaches machine (.running sC (Tape.atL (I :: L) (I :: I :: digs k R)))
      (Cf (I :: L) (I :: I :: digs k R)) :=
    Reaches.atL_right machine (q := sC) (a := I) (w := I) (q' := sC) rfl L _
  exact ((s1.trans s2).trans (stepC1 _ _)).trans (stepC1 _ _)

/-- A 0 beyond the wall: `C` fills it too, and the pass goes on from the cell
    beyond. -/
theorem wall_zero (k : Nat) (L R : List (Fin 2)) :
    Reaches machine (Pf (ones (3 * k + 1) ++ O :: O :: L) R)
      (Pf L (I :: I :: I :: digs k R)) :=
  (wall k (O :: L) R).trans
    (Reaches.atL_left machine (q := sC) (a := O) (w := I) (q' := sB) rfl L _)

/-- Nothing beyond the wall: the block grows by two cells on the left, the
    counter runs, and `C` leaves a block of `3k + 4` ones. -/
theorem wall_nil (k : Nat) (Y : List (Fin 2)) :
    Reaches machine (Pf (ones (3 * k + 1) ++ [O]) (I :: Y)) (Cf (ones (3 * k + 4) ++ [O]) Y) := by
  have s1 := wall k [] (I :: Y)
  have s2 : Reaches machine (.running sC (Tape.atL [] (I :: I :: digs k (I :: Y))))
      (.running sB (Tape.atL [] (I :: I :: I :: digs k (I :: Y)))) :=
    Reaches.atR_left machine (q := sC) (a := O) (w := I) (q' := sB) rfl [] _
  have s3 : Reaches machine (.running sB (Tape.atL [] (I :: I :: I :: digs k (I :: Y))))
      (Cf [O] (I :: I :: I :: digs k (I :: Y))) :=
    Reaches.atR_right machine (q := sB) (a := O) (w := O) (q' := sC) rfl [] _
  have s4 : Reaches machine (Cf [O] (I :: I :: I :: digs k (I :: Y)))
      (Cf (I :: I :: I :: [O]) (digs k (I :: Y))) :=
    ((stepC1 _ _).trans (stepC1 _ _)).trans (stepC1 _ _)
  have s5 := count (1 + k) k 1 (by omega) [] Y
  rw [show 3 * 1 + 3 * k + 1 = 3 * k + 4 by omega] at s5
  exact (((s1.trans s2).trans s3).trans s4).trans s5

/-! ## A blank left half-tape -/

/-- The class of a block of ones with blanks beyond it. -/
theorem classL_ones (j : Nat) :
    (j % 3 = 0 → machineClosed.classL (ones j ++ [O]) = 0 ∨
      machineClosed.classL (ones j ++ [O]) = 4) ∧
    (j % 3 = 1 → machineClosed.classL (ones j ++ [O]) = 1) ∧
    (j % 3 = 2 → machineClosed.classL (ones j ++ [O]) = 2) := by
  induction j with
  | zero =>
    exact ⟨fun _ => Or.inl (by decide +kernel), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩
  | succ j ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e : machineClosed.classL (ones (j + 1) ++ [O]) =
        machineClosed.dL (machineClosed.classL (ones j ++ [O])) 1 := rfl
    rw [e]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h2 (by omega)]
      exact Or.inr (by decide +kernel)
    · rcases h0 (by omega) with h' | h' <;> rw [h'] <;> decide +kernel
    · rw [h1 (by omega)]
      decide +kernel

/-- The closed set holds `C` on a blank tape but for a block of ones behind
    it, unless the block has `3k + 2` cells. -/
theorem closed_blank (j : Nat) (hj : j % 3 = 0 ∨ j % 3 = 1) :
    Settles (Cf (ones j ++ [O]) []) := by
  refine ⟨0, ?_⟩
  show machineClosed.nonhalt (machineClosed.classL (ones j ++ [O])) 2 0 0 = true
  obtain ⟨h0, h1, _⟩ := classL_ones j
  rcases hj with hj | hj
  · rcases h0 hj with e | e <;> rw [e] <;> decide +kernel
  · rw [h1 hj]
    decide +kernel

/-- With blanks beyond the block on the left, the block reads the right
    half-tape a cell at a time: it halts, or the right half-tape is used up
    and the closed set holds what is left. -/
theorem settles_blank : ∀ (Y : List (Fin 2)) (j : Nat), Settles (Cf (ones j ++ [O]) Y)
  | [], j => by
    rcases mod3 j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact closed_blank _ (Or.inl (by omega))
    · exact closed_blank _ (Or.inr (by omega))
    · exact settles_of_reaches (stepC_nil _) (settles_of_halts (halt2 k [] [I]))
  | x :: Y, j => by
    rcases symbol_cases x with rfl | rfl
    · refine settles_of_reaches (stepC0 _ Y) ?_
      rcases mod3 j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact settles_of_reaches (countP k [] Y) (settles_blank Y _)
      · exact settles_of_reaches (wall_nil k Y) (settles_blank Y _)
      · exact settles_of_halts (halt2 k [] (I :: Y))
    · exact settles_of_reaches (stepC1 _ Y) (settles_blank Y (j + 1))

/-! ## Every configuration in `C` halts or enters the closed set -/

/-- The pass, given what it does when `D` meets the wall. -/
theorem settles_P {L : List (Fin 2)}
    (hW : ∀ (k : Nat) (Y : List (Fin 2)), Settles (Pf (ones (3 * k + 1) ++ O :: L) (I :: Y)))
    (j : Nat) (Y : List (Fin 2)) (hC : Settles (Cf (ones (j + 1) ++ O :: L) Y)) :
    Settles (Pf (ones j ++ O :: L) (I :: Y)) := by
  rcases mod3 j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact settles_of_reaches (countP k L Y) hC
  · exact hW k Y
  · exact settles_of_halts (halt2 k L (I :: Y))

/-- `C` with a block of ones and a wall behind it, given what the pass does
    when `D` meets that wall: by induction on the right half-tape. -/
theorem settles_C {L : List (Fin 2)}
    (hW : ∀ (k : Nat) (Y : List (Fin 2)), Settles (Pf (ones (3 * k + 1) ++ O :: L) (I :: Y))) :
    ∀ (Y : List (Fin 2)) (j : Nat), Settles (Cf (ones j ++ O :: L) Y)
  | [], j => by
    refine settles_of_reaches (stepC_nil _) ?_
    rcases mod3 j with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact settles_of_reaches ((countP k L []).trans (stepC_nil _)) (hW k [])
    · exact hW k []
    · exact settles_of_halts (halt2 k L [I])
  | x :: Y, j => by
    rcases symbol_cases x with rfl | rfl
    · exact settles_of_reaches (stepC0 _ Y) (settles_P hW j Y (settles_C hW Y (j + 1)))
    · exact settles_of_reaches (stepC1 _ Y) (settles_C hW Y (j + 1))

/-- Every half-tape is a block of ones, a 0 and a half-tape that is no
    longer; the 0 may be the first of the blanks beyond the end. -/
theorem split : ∀ X : List (Fin 2), ∃ (j : Nat) (L : List (Fin 2)),
    SameCells X (ones j ++ O :: L) ∧ L.length ≤ X.length
  | [] => ⟨0, [], (SameCells.blank_cons (SameCells.refl [])).symm, Nat.le_refl _⟩
  | x :: X => by
    rcases symbol_cases x with rfl | rfl
    · exact ⟨0, X, SameCells.refl _, Nat.le_succ _⟩
    · obtain ⟨j, L, h, hl⟩ := split X
      exact ⟨j + 1, L, h.cons I, Nat.le_succ_of_le hl⟩

/-- The pass when `D` meets the wall, by induction on the left half-tape
    beyond the wall: the wall is filled, and the next wall has less beyond
    it. -/
theorem settles_wall : ∀ (n : Nat) (L : List (Fin 2)), L.length ≤ n →
    ∀ (k : Nat) (Y : List (Fin 2)), Settles (Pf (ones (3 * k + 1) ++ O :: L) (I :: Y))
  | _, [], _, k, Y => settles_of_reaches (wall_nil k Y) (settles_blank Y _)
  | 0, _ :: _, h, _, _ => absurd h (by simp)
  | n + 1, x :: L, h, k, Y => by
    have hL : L.length ≤ n := by
      rw [List.length_cons] at h
      omega
    obtain ⟨j, L', hs, hl⟩ := split L
    have hW := settles_wall n L' (by omega)
    rcases symbol_cases x with rfl | rfl
    · refine settles_of_reaches (wall_zero k L (I :: Y)) ?_
      refine (Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine
        (c := Pf L (I :: I :: I :: digs k (I :: Y)))
        (c' := Pf (ones j ++ O :: L') (I :: I :: I :: digs k (I :: Y)))
        ⟨rfl, hs.headD, hs.tail, SameCells.refl _⟩).mpr ?_
      exact settles_P hW j _ (settles_C hW _ _)
    · refine settles_of_reaches (wall_one k L (I :: Y)) ?_
      refine (Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine
        (c := Cf (I :: I :: I :: L) (digs k (I :: Y)))
        (c' := Cf (ones (j + 3) ++ O :: L') (digs k (I :: Y)))
        ⟨rfl, rfl, ((hs.cons I).cons I).cons I, SameCells.refl _⟩).mpr ?_
      exact settles_C hW _ _

/-- `C` on any cell of any tape. -/
theorem settles_any (X Z : List (Fin 2)) : Settles (Cf X Z) := by
  obtain ⟨j, L, hs, _⟩ := split X
  refine (Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine
    (c := Cf X Z) (c' := Cf (ones j ++ O :: L) Z) ⟨rfl, rfl, hs, SameCells.refl _⟩).mpr ?_
  exact settles_C (settles_wall _ L (Nat.le_refl _)) Z j

/-- The classes `machineExempt` marks: the state is `C`. -/
theorem machineExempt_spec : ∀ (a : Fin 27) (q : Fin 4) (s : Fin 2) (b : Fin 4),
    machineExempt a.val q.val s.val b.val = true → q = sC := by
  decide +kernel

/-- Every configuration in a class of `machineExempt` halts or enters the
    closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 27 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 4 := machineClosed.classR_lt hR hdR t.right
  have hq := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ h
  subst hq
  exact settles_any t.left (t.head :: t.right)

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `---0LB_0RC1LD_1LB1RC_1LC1LA` halts from a configuration exactly when
    `decider` says so. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

end Decidability.M4N2.Hard.M18
