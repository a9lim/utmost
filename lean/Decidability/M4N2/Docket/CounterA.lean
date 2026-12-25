import Utmost.Exempt

/-!
# `0LA1RB_0RC1RD_1LA0RB_0RB---` is decided

A counter of the `(4, 2)` docket (`decidability/targets/4x2-docket.md`,
"Counters, the bouncer and the glider"). `A`: 0 → 0LA, 1 → 1RB.
`B`: 0 → 0RC, 1 → 1RD. `C`: 0 → 1LA, 1 → 0RB. `D`: 0 → 0RB, 1 halts.

**What it does.** `A` walks left over blanks, writing nothing, to the first
one it meets, the *wall*, and turns there (`walk`). On a blank left half-tape
it walks for ever. `B`, `C` and `D` only move right, two cells at a time
from the wall: on `00` the second cell is filled and `A` walks back
(`turn`), on `01` it is erased and the pass goes on (`pass01`), `10` is
passed over and its one is the next wall (`pass10`), and on `11` the machine
halts (`halt11`). So the cells at even distance from the wall are the digits
of a binary counter, lowest first: a pass sets the first digit that is 0 and
clears the digits below it. With `k` digits all 0 the counter runs through
every value and the pass then leaves them all 0 again on the right
(`count`). That is the exponential part of the run, and it does not depend
on what lies beyond the digits.

So the right half-tape is read once, two or three cells at a time, with the
counter run to its end between two readings (`settles_B`); how a reading
goes depends on the tape through the parity of the distance to the wall
alone. When the right half-tape is used up the machine counts for ever, and
the closed set holds that configuration (`closed_nil`).

**The certificate** is the three-part one of `Utmost/Exempt.lean`:

- `machineClosed`, 3 × 32 side states. On the left it knows whether there is
  a wall and the parity of the distance to it;
- `machineExempt`: every configuration in state `A`, with `exempt_settles`,
  the argument above;
- `machineRank`, two levels that fall at every step between configurations
  outside both: `B`, `C` and `D` only move right, so a run gets to `A` or
  halts.

No rank was found without an exempt set (`utmost rank`, 116 of 795
transitions left). The definitions from `machine` to
`machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '0LA1RB_0RC1RD_1LA0RB_0RB---' --exempt 'A:.*[.].*' --lean machine
```

unchanged. `decided` is the result.
-/

namespace Decidability.M4N2.Docket.CounterA

/-- Standard-format TM (4, 2): `0LA1RB_0RC1RD_1LA0RB_0RB---` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .halt
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 3 32
    [0, 1, 2, 1, 1, 1]
    [0, 1, 2, 3, 4, 1, 5, 6, 7, 8, 9, 3, 10, 6, 2, 3, 11, 3, 12, 13, 14, 6, 15, 8, 16, 17, 9, 3, 18, 19, 20, 17, 21, 22, 23, 6, 18, 19, 14, 6, 11, 3, 24, 8, 25, 6, 26, 17, 27, 19, 28, 22, 29, 19, 9, 3, 30, 13, 26, 17, 31, 19, 28, 22]
    0x28b0b9b728b0b9b728b0b9b710200a154140909b28b0b9b728b0b9b7000000008a1121a78a1121a710200a1510200a1505138b9f28b0b9b705138b9f00000000ffb5fbb7ffb5fbb7ffffffff10200a15ffffffbf28b0b9b7ffffffff

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `A:.*[.].*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 32 0xffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 3 32 1 4 0x1 0x1 0x111111 0x1111111111111111111111111111111111111111111111111111111111111111 0x220202420600a28204000c4004006000220202320600a28203000b3004006000000000000000000000000000000000003330354361031513581502013140101010111110101131310130111308100100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022202024420826024024840020240000222020235208270230238300302500000000000000000000000000000000000333035537103151359150301315010101111101013103100013101000b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600a08000000c0004006000000000000600a08000000b000400600000000000000000000000000000000000333035537103151359150301315010100000000000000000000000000b0000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 3 32 2 1 0x1 0x1 0x119191 0x999999999999d999d99d9999dd999d9999d99d99d9ddd99d999dd9999d999999 0x20000000000200022000000000000000000000000000000000000000000000002020000000020002000020000000000000000020200020000202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200202000000200020020000000000020002000020022200000000000000000000000000000000000000000000000000000000000000000000000000000000002002000002000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000]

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

/-- `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 2) := List.replicate k O

theorem zeros_succ (k : Nat) (X : List (Fin 2)) : zeros (k + 1) ++ X = zeros k ++ O :: X :=
  (replicate_append_cons k O X).symm

/-- `B` on the first cell of `R`, with `d` blanks and then the wall behind
    it. -/
def Bf (d : Nat) (L R : List (Fin 2)) : Config 4 2 :=
  .running sB (Tape.atR (zeros d ++ I :: L) R)

/-- `A` on the first cell of `X`, with `R` to its right. -/
def Af (X R : List (Fin 2)) : Config 4 2 := .running sA (Tape.atL X R)

theorem parity (d : Nat) : (∃ j, d = 2 * j) ∨ (∃ j, d = 2 * j + 1) := by
  have h : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases h with h | h
  · exact Or.inl ⟨d / 2, by omega⟩
  · exact Or.inr ⟨d / 2, by omega⟩

/-! ## Steps -/

/-- `A` walks back over the blanks to the wall and turns there. -/
theorem walk : ∀ (d : Nat) (L R : List (Fin 2)),
    Reaches machine (Af (zeros d ++ I :: L) R) (Bf 0 L (zeros d ++ R))
  | 0, L, R => Reaches.atL_right machine (q := sA) (a := I) (w := I) (q' := sB) rfl L R
  | d + 1, L, R => by
    have s1 : Reaches machine (Af (zeros (d + 1) ++ I :: L) R)
        (Af (zeros d ++ I :: L) (O :: R)) :=
      Reaches.atL_left machine (q := sA) (a := O) (w := O) (q' := sA) rfl _ R
    have s2 := walk d L (O :: R)
    rw [← zeros_succ] at s2
    exact s1.trans s2

/-- `00`: the second cell is filled and `A` walks back to the wall. -/
theorem turn (d : Nat) (L R : List (Fin 2)) :
    Reaches machine (Bf d L (O :: O :: R)) (Bf 0 L (zeros (d + 1) ++ I :: R)) := by
  have s1 : Reaches machine (Bf d L (O :: O :: R))
      (.running sC (Tape.atR (O :: (zeros d ++ I :: L)) (O :: R))) :=
    Reaches.atR_right machine (q := sB) (a := O) (w := O) (q' := sC) rfl _ _
  have s2 : Reaches machine (.running sC (Tape.atR (O :: (zeros d ++ I :: L)) (O :: R)))
      (Af (zeros (d + 1) ++ I :: L) (I :: R)) :=
    Reaches.atR_left machine (q := sC) (a := O) (w := I) (q' := sA) rfl _ _
  exact (s1.trans s2).trans (walk (d + 1) L (I :: R))

/-- `01`: the one is erased and the pass goes on. -/
theorem pass01 (d : Nat) (L R : List (Fin 2)) :
    Reaches machine (Bf d L (O :: I :: R)) (Bf (d + 2) L R) :=
  (Reaches.atR_right machine (q := sB) (a := O) (w := O) (q' := sC) rfl _ _).trans
    (Reaches.atR_right machine (q := sC) (a := I) (w := O) (q' := sB) rfl _ _)

/-- `10` is passed over, and its one is the wall from here on. -/
theorem pass10 (d : Nat) (L R : List (Fin 2)) :
    Reaches machine (Bf d L (I :: O :: R)) (Bf 1 (zeros d ++ I :: L) R) :=
  (Reaches.atR_right machine (q := sB) (a := I) (w := I) (q' := sD) rfl _ _).trans
    (Reaches.atR_right machine (q := sD) (a := O) (w := O) (q' := sB) rfl _ _)

/-- The same with the one on the last cell of the right half-tape. -/
theorem pass1_nil (d : Nat) (L : List (Fin 2)) :
    Reaches machine (Bf d L [I]) (Bf 1 (zeros d ++ I :: L) []) :=
  (Reaches.atR_right machine (q := sB) (a := I) (w := I) (q' := sD) rfl _ []).trans
    (Reaches.atR_right machine (q := sD) (a := O) (w := O) (q' := sB) rfl _ [])

/-- `11`: the machine halts. -/
theorem halt11 (d : Nat) (L R : List (Fin 2)) : Halts machine (Bf d L (I :: I :: R)) :=
  (Reaches.atR_right machine (q := sB) (a := I) (w := I) (q' := sD) rfl _ (I :: R)).halts_of
    ⟨1, step_atL_halt machine (q := sD) (a := I) rfl (I :: (zeros d ++ I :: L)) R⟩

/-! ## The counter -/

/-- The counter runs to its end. `B` is on the first of `2k` blanks, `k`
    digits that are all 0, with `2a` blanks behind it, the digits below, and
    then the wall. It leaves the `k` digits on the right with all of them 0
    again. Each time a digit is set the digits below it count up again from
    0, so the induction is on `a + k` and, inside it, on `k`. -/
theorem count (n : Nat) : ∀ (k a : Nat), a + k ≤ n → ∀ (L R : List (Fin 2)),
    Reaches machine (Bf (2 * a) L (zeros (2 * k) ++ R)) (Bf (2 * a + 2 * k) L R) := by
  induction n with
  | zero =>
    intro k a h L R
    have hk : k = 0 := by omega
    subst hk
    exact Reaches.refl machine _
  | succ n ihn =>
    intro k
    induction k with
    | zero =>
      intro a _ L R
      exact Reaches.refl machine _
    | succ k ihk =>
      intro a h L R
      -- the digit is set and `A` walks back to the wall
      have s1 : Reaches machine (Bf (2 * a) L (zeros (2 * (k + 1)) ++ R))
          (Bf 0 L (zeros (2 * a + 1) ++ I :: (zeros (2 * k) ++ R))) :=
        turn (2 * a) L (zeros (2 * k) ++ R)
      rw [zeros_succ] at s1
      -- the digits below count up again
      have s2 := ihn a 0 (by omega) L (O :: I :: (zeros (2 * k) ++ R))
      rw [show 2 * 0 + 2 * a = 2 * a by omega] at s2
      -- the digit is cleared, and the digits above go on with one more below
      have s3 : Reaches machine (Bf (2 * a) L (O :: I :: (zeros (2 * k) ++ R)))
          (Bf (2 * (a + 1)) L (zeros (2 * k) ++ R)) :=
        pass01 (2 * a) L _
      have s4 := ihk (a + 1) (by omega) L R
      rw [show 2 * (a + 1) + 2 * k = 2 * a + 2 * (k + 1) by omega] at s4
      exact ((s1.trans s2).trans s3).trans s4

/-! ## The end of the right half-tape -/

/-- The left automaton of the closed set, on a half-tape with a wall, holds
    the parity of the distance to the wall. -/
theorem classL_wall (d : Nat) (L : List (Fin 2)) :
    machineClosed.classL (zeros d ++ I :: L) = 1 ∨
      machineClosed.classL (zeros d ++ I :: L) = 2 := by
  induction d with
  | zero =>
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hl : machineClosed.classL L < 3 := machineClosed.classL_lt hL hdL L
    have key : ∀ a : Fin 3, machineClosed.dL a.val 1 = 1 := by decide +kernel
    exact Or.inl (key ⟨_, hl⟩)
  | succ d ih =>
    have e : machineClosed.classL (zeros (d + 1) ++ I :: L) =
        machineClosed.dL (machineClosed.classL (zeros d ++ I :: L)) 0 := rfl
    rw [e]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (by decide +kernel)
    · exact Or.inl (by decide +kernel)

/-- With the right half-tape used up the machine counts for ever: the closed
    set holds `B` on a blank right half-tape with a wall behind it. -/
theorem closed_nil (d : Nat) (L : List (Fin 2)) : Settles (Bf d L []) := by
  refine ⟨0, ?_⟩
  show machineClosed.nonhalt (machineClosed.classL (zeros d ++ I :: L)) 1 0 0 = true
  rcases classL_wall d L with e | e <;> rw [e] <;> decide +kernel

/-! ## Every configuration in `A` halts or enters the closed set -/

/-- `B` with blanks and a wall behind it, by induction on the right
    half-tape, which is read two or three cells at a time. -/
theorem settles_B : ∀ (n : Nat) (R : List (Fin 2)), R.length ≤ n →
    ∀ (d : Nat) (L : List (Fin 2)), Settles (Bf d L R)
  | _, [], _, d, L => closed_nil d L
  | _, [x], _, d, L => by
    rcases symbol_cases x with rfl | rfl
    · exact closed_nil d L
    · exact settles_of_reaches (pass1_nil d L) (closed_nil 1 _)
  | 0, _ :: _ :: _, h, _, _ => absurd h (by simp)
  | n + 1, x :: y :: R, h, d, L => by
    have hR : R.length ≤ n := by
      simp only [List.length_cons] at h
      omega
    rcases symbol_cases x with rfl | rfl <;> rcases symbol_cases y with rfl | rfl
    · -- `00`: a digit is set, the counter runs, and the parity says what the one is
      refine settles_of_reaches (turn d L R) ?_
      rcases parity d with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [zeros_succ]
        have s1 := count j j 0 (by omega) L (O :: I :: R)
        exact settles_of_reaches (s1.trans (pass01 _ L R)) (settles_B n R hR _ L)
      · have s1 := count (j + 1) (j + 1) 0 (by omega) L (I :: R)
        refine settles_of_reaches s1 ?_
        cases R with
        | nil => exact settles_of_reaches (pass1_nil _ L) (closed_nil 1 _)
        | cons z R =>
          have hR' : R.length ≤ n := by
            simp only [List.length_cons] at hR
            omega
          rcases symbol_cases z with rfl | rfl
          · exact settles_of_reaches (pass10 _ L R) (settles_B n R hR' 1 _)
          · exact settles_of_halts (halt11 _ L R)
    · exact settles_of_reaches (pass01 d L R) (settles_B n R hR _ L)
    · exact settles_of_reaches (pass10 d L R) (settles_B n R hR 1 _)
    · exact settles_of_halts (halt11 d L R)

/-- A half-tape has a first one or is all blanks. -/
theorem split : ∀ X : List (Fin 2),
    (∃ (d : Nat) (L : List (Fin 2)), X = zeros d ++ I :: L) ∨ X = zeros X.length
  | [] => Or.inr rfl
  | x :: X => by
    rcases symbol_cases x with rfl | rfl
    · rcases split X with ⟨d, L, h⟩ | h
      · exact Or.inl ⟨d + 1, L, congrArg (O :: ·) h⟩
      · exact Or.inr (congrArg (O :: ·) h)
    · exact Or.inl ⟨0, X, rfl⟩

theorem classL_zeros (k : Nat) : machineClosed.classL (zeros k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show machineClosed.dL (machineClosed.classL (zeros k)) 0 = 0
    rw [ih]
    decide +kernel

/-- With no wall `A` walks left for ever: the closed set holds `A` on a
    blank with a blank left half-tape. -/
theorem closed_blank (k : Nat) (R : List (Fin 2)) : Settles (Af (zeros k) R) := by
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR R < 32 := machineClosed.classR_lt hR hdR R
  have key : ∀ b : Fin 32, machineClosed.nonhalt 0 0 0 b.val = true := by decide +kernel
  refine ⟨0, ?_⟩
  cases k with
  | zero => exact key ⟨_, hr⟩
  | succ k =>
    show machineClosed.nonhalt (machineClosed.classL (zeros k)) 0 0 (machineClosed.classR R) = true
    rw [classL_zeros]
    exact key ⟨_, hr⟩

/-- `A` on any cell of any tape. -/
theorem settles_A (X R : List (Fin 2)) : Settles (Af X R) := by
  rcases split X with ⟨d, L, h⟩ | h
  · rw [h]
    exact settles_of_reaches (walk d L R) (settles_B _ _ (Nat.le_refl _) 0 L)
  · rw [h]
    exact closed_blank _ R

/-- The classes `machineExempt` marks: the state is `A`. -/
theorem machineExempt_spec : ∀ (a : Fin 3) (q : Fin 4) (s : Fin 2) (b : Fin 32),
    machineExempt a.val q.val s.val b.val = true → q = sA := by
  decide +kernel

/-- Every configuration in a class of `machineExempt` halts or enters the
    closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 3 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 32 := machineClosed.classR_lt hR hdR t.right
  have hq := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ h
  subst hq
  exact settles_A (t.head :: t.left) t.right

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `0LA1RB_0RC1RD_1LA0RB_0RB---` halts from a configuration exactly when
    `decider` says so. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

end Decidability.M4N2.Docket.CounterA
