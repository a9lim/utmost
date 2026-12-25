import Utmost.Exempt

/-!
# `0LA1RB_0RC---_1LA0RD_0RB0LD` is decided

A counter of the `(4, 2)` docket (`decidability/targets/4x2-docket.md`,
"Counters, the bouncer and the glider"). `A`: 0 → 0LA, 1 → 1RB.
`B`: 0 → 0RC, 1 halts. `C`: 0 → 1LA, 1 → 0RD. `D`: 0 → 0RB, 1 → 0LD.

**What it does.** `A` walks left over blanks, writing nothing, to the first
one it meets, the *wall*, and turns there (`walk`). On a blank left half-tape
it walks for ever. `B`, `C` and `D` go right from the wall and leave every
cell they pass blank, so between the wall and the head there are only
blanks, and each of them reads one cell: `B` goes on over a blank as `C`
and halts on a one; `C` erases a one and goes on as `D`, and fills a blank
and sends `A` back to the wall (`turn`); `D` goes on over a blank as `B`,
and erases a one, steps back and forth, and goes on as `C` (`stepD1`).

Over blanks the three follow each other, so `C` is on every third cell, and
those cells are the digits of a binary counter, lowest first: a pass sets
the first digit that is 0 and clears the digits below it. With `k` digits
all 0 the counter runs through every value and the pass then leaves them all
0 again on the right (`count`). That is the exponential part of the run.

So when `C` fills a blank `d` cells from the wall, the counter below it runs
to its end and what comes back to that cell is given by `d` modulo 3: `B`,
and the machine halts (`C0_halt`); `C`, which erases it and goes on as `D`
(`C0_D`); or, after one more digit below has been set and cleared, `D`,
which erases it and goes on as `C` (`C0_C`). Either way a cell of the right
half-tape is used up, and the right half-tape is read once, a cell at a
time (`settles_S`). When it is used up the machine halts unless `B`, `C`
and `D` are in step with the counter, and then it counts for ever
(`settles_nil`, `closed_nil`).

**The certificate** is the three-part one of `Utmost/Exempt.lean`:

- `machineClosed`, 5 × 29 side states. On the left it knows whether there is
  a wall and the distance to it modulo 3;
- `machineExempt`: every configuration in state `A`, with `exempt_settles`,
  the argument above;
- `machineRank`, three levels that fall at every step between configurations
  outside both.

No rank was found without an exempt set (`utmost rank`, 614 of 1,644
transitions left at 25 s). The definitions from `machine` to
`machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '0LA1RB_0RC---_1LA0RD_0RB0LD' --exempt 'A:.*[.].*' --lean machine
```

unchanged. `decided` is the result.
-/

namespace Decidability.M4N2.Docket.CounterB

/-- Standard-format TM (4, 2): `0LA1RB_0RC---_1LA0RD_0RB0LD` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 5 29
    [0, 1, 2, 1, 3, 4, 1, 4, 2, 4]
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 2, 17, 14, 13, 14, 13, 18, 3, 10, 11, 18, 13, 19, 20, 4, 21, 14, 17, 18, 17, 22, 23, 24, 9, 14, 17, 12, 15, 10, 25, 16, 13, 19, 26, 27, 28, 2, 13, 2, 13]
    0x100010018001000000000000000064000c0c002000b900030310040000004001400020042008000000000008020000002000a001000500400040020000082000224100011000000000200020002000a410001100000008100010018001000000000000000064000c0c002000b9000303dbfefef853545549ef6777fffffff00000006dff7f7c002000bfffffff

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `A:.*[.].*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 29 0x3ffffffffffffff00000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000003ffffffffffffff00000000000000000000000000000000000000000003ffffffffffffff

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 5 29 1 5 0x1 0x1 0x210842108421 0x210842108421084210842108421084210842108421084210842108421084210842108421 0x31a082ccc631c86220b3298c6218d321ca6206610c820085420883208833088200882d08a8265040011829ce73a4cd414c60111efa1060000000000000000000000000000000000000000000000000000000000000000000000000014280619cc2198521a066100221a04c10000000000000000000000000000000000000000000000000000000000000000000000000007be601cc7290c72180731ca4f1c8731986f186610c82208502080320883308825088200826254c474914294a529c8131486711586980600000000000000000000000000000000000000000000000000000000000000000000000034330046194821904019864170601984a120400000000000000000000000000000000000000000000000000000000000000000000000073a6b1cc72900721ac731ca4e1c8731806e186610c822084020883208833088250882e08a6204c444100294a529c8b3148671101099000000000000000000000000000000000000000000000000000000000000000000000000002c3340461948019052198641604e1984012040000000000000000000000000000000000000000000000000000000000000000000000002966924cb2918721a49324a451c8b319885006610c820085220883208833088200882c08a6264c400118294a529c8b314860111cf990600000000000000000000000000000000000000000000000000000000000000000000000000132806194821905019864100221984a100000000000000000000000000000000000000000000000000000000000000000000000000000080010000000000004000000000400000004810802008400080200802408020080200808201040000020000020004100001000020000000000000000000000000000000000000000000000000000000000000000000000000000004000600000000000200000000020000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 5 29 2 1 0x3 0x1 0x739393f193 0xd99ffff99f51f9dbdb9df1fbd1dd5fdf79fbf3fd915197dbd19df79991 0x5050000000500050005010010000000001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070050230030007020000030000002002000020000200010003000000200200200022231302020000302000000000000000000000000000000000000000000000000000000000000002000022002000302030002030000000000000000000000000000000000000000000000000000000000000007005077007000707700507000000200100000000020001000300030030030020002222123302000000200000000000000000000000000000000000000000000000000000000000000200002200202020203000200000000000000000000000000000000000000000000000000000000000000000600108305340030910440340000020020000200002000100000003003002000000232213330200003020000000000000000000000000000000000000000000000000000000000000020000220020203020000020300000000000000000000000000000000000000000000000000000000000000070010000000003000000030000002000000000000000020000000000300300000000001003000000002000000000000000000000000000000000000000000000000000000000000002000000000000300000002000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 5 29 1 2 0x1 0x1 0x55555 0x55555555555555555555555555555 0x340003c3200001000010100000830001043100000000000000000000000000000000000000040040000000000000000000000000000000000041000010001000000000201000004100010812000000000000000000000000000000000000010008400000000000000000000000000000000000422000200020000200002000000002000058010000000000000000000000000000000000200000000000000000000000000000000000000000000000002000000000000000100000400000000000000000000000000000000000000000001000000000000000000000000000000000000000000]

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

/-- State `s` on the first cell of `R`, with `d` blanks and then the wall
    behind it. -/
def Sf (s : Fin 4) (d : Nat) (L R : List (Fin 2)) : Config 4 2 :=
  .running s (Tape.atR (zeros d ++ I :: L) R)

/-- `A` on the first cell of `X`, with `R` to its right. -/
def Af (X R : List (Fin 2)) : Config 4 2 := .running sA (Tape.atL X R)

theorem mod3 (j : Nat) : (∃ k, j = 3 * k) ∨ (∃ k, j = 3 * k + 1) ∨ (∃ k, j = 3 * k + 2) := by
  have h : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl ⟨j / 3, by omega⟩
  · exact Or.inr (Or.inl ⟨j / 3, by omega⟩)
  · exact Or.inr (Or.inr ⟨j / 3, by omega⟩)

/-! ## Steps -/

/-- `A` walks back over the blanks to the wall and turns there. -/
theorem walk : ∀ (d : Nat) (L R : List (Fin 2)),
    Reaches machine (Af (zeros d ++ I :: L) R) (Sf sB 0 L (zeros d ++ R))
  | 0, L, R => Reaches.atL_right machine (q := sA) (a := I) (w := I) (q' := sB) rfl L R
  | d + 1, L, R => by
    have s1 : Reaches machine (Af (zeros (d + 1) ++ I :: L) R)
        (Af (zeros d ++ I :: L) (O :: R)) :=
      Reaches.atL_left machine (q := sA) (a := O) (w := O) (q' := sA) rfl _ R
    have s2 := walk d L (O :: R)
    rw [← zeros_succ] at s2
    exact s1.trans s2

/-- `B` goes on over a blank as `C`. -/
theorem stepB0 (d : Nat) (L R : List (Fin 2)) :
    Reaches machine (Sf sB d L (O :: R)) (Sf sC (d + 1) L R) :=
  Reaches.atR_right machine (q := sB) (a := O) (w := O) (q' := sC) rfl _ _

/-- `B` halts on a one. -/
theorem haltB1 (d : Nat) (L R : List (Fin 2)) : Halts machine (Sf sB d L (I :: R)) :=
  ⟨1, step_atL_halt machine (q := sB) (a := I) rfl (zeros d ++ I :: L) R⟩

/-- `C` erases a one and goes on as `D`. -/
theorem stepC1 (d : Nat) (L R : List (Fin 2)) :
    Reaches machine (Sf sC d L (I :: R)) (Sf sD (d + 1) L R) :=
  Reaches.atR_right machine (q := sC) (a := I) (w := O) (q' := sD) rfl _ _

/-- `C` fills a blank and `A` walks back to the wall. -/
theorem turn (d : Nat) (L R : List (Fin 2)) :
    Reaches machine (Sf sC d L (O :: R)) (Sf sB 0 L (zeros d ++ I :: R)) :=
  (Reaches.atR_left machine (q := sC) (a := O) (w := I) (q' := sA) rfl _ _).trans
    (walk d L (I :: R))

/-- `D` goes on over a blank as `B`. -/
theorem stepD0 (d : Nat) (L R : List (Fin 2)) :
    Reaches machine (Sf sD d L (O :: R)) (Sf sB (d + 1) L R) :=
  Reaches.atR_right machine (q := sD) (a := O) (w := O) (q' := sB) rfl _ _

/-- `D` erases a one, steps back onto the blank behind it, and `B` and then
    `C` step right again: `D` goes on over a one as `C`. The blank behind it
    is not the wall. -/
theorem stepD1 (d : Nat) (L R : List (Fin 2)) :
    Reaches machine (Sf sD (d + 1) L (I :: R)) (Sf sC (d + 2) L R) := by
  have s1 : Reaches machine (Sf sD (d + 1) L (I :: R))
      (.running sD (Tape.atL (O :: (zeros d ++ I :: L)) (O :: R))) :=
    Reaches.atR_left machine (q := sD) (a := I) (w := O) (q' := sD) rfl _ _
  have s2 : Reaches machine (.running sD (Tape.atL (O :: (zeros d ++ I :: L)) (O :: R)))
      (Sf sB (d + 1) L (O :: R)) :=
    Reaches.atL_right machine (q := sD) (a := O) (w := O) (q' := sB) rfl _ _
  exact (s1.trans s2).trans (stepB0 (d + 1) L R)

/-! ## The counter -/

/-- The counter runs to its end. `B` is on the first of `3k` blanks, `k`
    digits that are all 0, with `3a` blanks behind it, the digits below, and
    then the wall. It leaves the `k` digits on the right with all of them 0
    again. Each time a digit is set the digits below it count up again from
    0, so the induction is on `a + k` and, inside it, on `k`. -/
theorem count (n : Nat) : ∀ (k a : Nat), a + k ≤ n → ∀ (L R : List (Fin 2)),
    Reaches machine (Sf sB (3 * a) L (zeros (3 * k) ++ R)) (Sf sB (3 * a + 3 * k) L R) := by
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
      have s1 : Reaches machine (Sf sB (3 * a) L (zeros (3 * (k + 1)) ++ R))
          (Sf sB 0 L (zeros (3 * a + 1) ++ I :: O :: (zeros (3 * k) ++ R))) :=
        (stepB0 (3 * a) L _).trans (turn (3 * a + 1) L _)
      rw [zeros_succ] at s1
      -- the digits below count up again
      have s2 := ihn a 0 (by omega) L (O :: I :: O :: (zeros (3 * k) ++ R))
      rw [show 3 * 0 + 3 * a = 3 * a by omega] at s2
      -- the digit is cleared, and the digits above go on with one more below
      have s3 : Reaches machine (Sf sB (3 * a) L (O :: I :: O :: (zeros (3 * k) ++ R)))
          (Sf sB (3 * (a + 1)) L (zeros (3 * k) ++ R)) :=
        ((stepB0 (3 * a) L _).trans (stepC1 _ L _)).trans (stepD0 _ L _)
      have s4 := ihk (a + 1) (by omega) L R
      rw [show 3 * (a + 1) + 3 * k = 3 * a + 3 * (k + 1) by omega] at s4
      exact ((s1.trans s2).trans s3).trans s4

/-! ## `C` on a blank -/

/-- `3k` blanks to the wall: the counter runs and `B` comes back to the cell
    `C` filled. -/
theorem C0_halt (k : Nat) (L R : List (Fin 2)) : Halts machine (Sf sC (3 * k) L (O :: R)) := by
  have s1 := turn (3 * k) L R
  have s2 := count k k 0 (by omega) L (I :: R)
  exact (s1.trans s2).halts_of (haltB1 _ L R)

/-- `3k + 1` blanks to the wall: the cell `C` filled is a digit. The counter
    runs, `C` comes back to it, and it is as if `C` had found a one there. -/
theorem C0_D (k : Nat) (L R : List (Fin 2)) :
    Reaches machine (Sf sC (3 * k + 1) L (O :: R)) (Sf sD (3 * k + 2) L R) := by
  have s1 := turn (3 * k + 1) L R
  rw [zeros_succ] at s1
  have s2 := count k k 0 (by omega) L (O :: I :: R)
  rw [show 3 * 0 + 3 * k = 3 * k by omega] at s2
  exact ((s1.trans s2).trans (stepB0 _ L _)).trans (stepC1 _ L R)

/-- `3k + 2` blanks to the wall: the counter runs, the digit before the cell
    `C` filled is set, the counter runs again, and `D` comes to that cell and
    erases it. -/
theorem C0_C (k : Nat) (L R : List (Fin 2)) :
    Reaches machine (Sf sC (3 * k + 2) L (O :: R)) (Sf sC (3 * k + 3) L R) := by
  have s1 := turn (3 * k + 2) L R
  rw [zeros_succ, zeros_succ] at s1
  have s2 := count k k 0 (by omega) L (O :: O :: I :: R)
  rw [show 3 * 0 + 3 * k = 3 * k by omega] at s2
  have s3 : Reaches machine (Sf sB (3 * k) L (O :: O :: I :: R))
      (Sf sD (3 * k + 2) L (I :: R)) :=
    (stepB0 _ L _).trans (C0_D k L (I :: R))
  exact ((s1.trans s2).trans s3).trans (stepD1 (3 * k + 1) L R)

/-! ## The end of the right half-tape -/

/-- The left automaton of the closed set, on a half-tape with a wall and a
    blank after it, holds the distance to the wall modulo 3. -/
theorem classL_wall (L : List (Fin 2)) : ∀ d : Nat,
    (d % 3 = 0 → machineClosed.classL (zeros (d + 1) ++ I :: L) = 2) ∧
    (d % 3 = 1 → machineClosed.classL (zeros (d + 1) ++ I :: L) = 3) ∧
    (d % 3 = 2 → machineClosed.classL (zeros (d + 1) ++ I :: L) = 1)
  | 0 => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hl : machineClosed.classL L < 5 := machineClosed.classL_lt hL hdL L
    have key : ∀ a : Fin 5, machineClosed.dL (machineClosed.dL a.val 1) 0 = 2 := by
      decide +kernel
    exact ⟨fun _ => key ⟨_, hl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | d + 1 => by
    obtain ⟨h0, h1, h2⟩ := classL_wall L d
    have e : machineClosed.classL (zeros (d + 1 + 1) ++ I :: L) =
        machineClosed.dL (machineClosed.classL (zeros (d + 1) ++ I :: L)) 0 := rfl
    rw [e]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h2 (by omega)]
      decide +kernel
    · rw [h0 (by omega)]
      decide +kernel
    · rw [h1 (by omega)]
      decide +kernel

/-- In step with the counter the machine counts for ever: the closed set
    holds `B` on a blank right half-tape, `3k + 3` blanks from the wall. -/
theorem closed_nil (k : Nat) (L : List (Fin 2)) : Settles (Sf sB (3 * k + 3) L []) := by
  refine ⟨0, ?_⟩
  show machineClosed.nonhalt (machineClosed.classL (zeros (3 * k + 2 + 1) ++ I :: L)) 1 0 0 = true
  rw [(classL_wall L (3 * k + 2)).2.2 (by omega)]
  decide +kernel

/-- `C` on a blank right half-tape. -/
theorem nilC (d : Nat) (L : List (Fin 2)) : Settles (Sf sC d L []) := by
  rcases mod3 d with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact settles_of_halts (C0_halt k L [])
  · exact settles_of_reaches ((C0_D k L []).trans (stepD0 _ L [])) (closed_nil k L)
  · exact settles_of_reaches (C0_C k L []) (settles_of_halts (C0_halt (k + 1) L []))

/-- Every state of the pass on a blank right half-tape. -/
theorem settles_nil (d : Nat) (L : List (Fin 2)) :
    Settles (Sf sB d L []) ∧ Settles (Sf sC d L []) ∧ Settles (Sf sD (d + 1) L []) :=
  ⟨settles_of_reaches (stepB0 d L []) (nilC _ L), nilC d L,
    settles_of_reaches ((stepD0 _ L []).trans (stepB0 _ L [])) (nilC _ L)⟩

/-! ## Every configuration in `A` halts or enters the closed set -/

/-- The pass with blanks and a wall behind it, by induction on the right
    half-tape, which is read a cell at a time. `D` is never next to the
    wall. -/
theorem settles_S : ∀ (R : List (Fin 2)) (d : Nat) (L : List (Fin 2)),
    Settles (Sf sB d L R) ∧ Settles (Sf sC d L R) ∧ Settles (Sf sD (d + 1) L R)
  | [], d, L => settles_nil d L
  | x :: R, d, L => by
    have ih := settles_S R
    rcases symbol_cases x with rfl | rfl
    · refine ⟨settles_of_reaches (stepB0 d L R) (ih (d + 1) L).2.1, ?_,
        settles_of_reaches (stepD0 _ L R) (ih (d + 2) L).1⟩
      rcases mod3 d with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact settles_of_halts (C0_halt k L R)
      · exact settles_of_reaches (C0_D k L R) (ih (3 * k + 1) L).2.2
      · exact settles_of_reaches (C0_C k L R) (ih (3 * k + 3) L).2.1
    · exact ⟨settles_of_halts (haltB1 d L R),
        settles_of_reaches (stepC1 d L R) (ih d L).2.2,
        settles_of_reaches (stepD1 d L R) (ih (d + 2) L).2.1⟩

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
  have hr : machineClosed.classR R < 29 := machineClosed.classR_lt hR hdR R
  have key : ∀ b : Fin 29, machineClosed.nonhalt 0 0 0 b.val = true := by decide +kernel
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
    exact settles_of_reaches (walk d L R) (settles_S _ 0 L).1
  · rw [h]
    exact closed_blank _ R

/-- The classes `machineExempt` marks: the state is `A`. -/
theorem machineExempt_spec : ∀ (a : Fin 5) (q : Fin 4) (s : Fin 2) (b : Fin 29),
    machineExempt a.val q.val s.val b.val = true → q = sA := by
  decide +kernel

/-- Every configuration in a class of `machineExempt` halts or enters the
    closed set. -/
theorem exempt_settles (q : Fin 4) (t : Tape 2)
    (h : (machineClosed.mark machineExempt).inN q t = true) : Settles (.running q t) := by
  rw [Mitm.mark_inN] at h
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 5 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 29 := machineClosed.classR_lt hR hdR t.right
  have hq := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ h
  subst hq
  exact settles_A (t.head :: t.left) t.right

/-! ## The result -/

/-- Run the machine until it halts or enters `machineClosed`, and say which. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_settles)

/-- `0LA1RB_0RC---_1LA0RD_0RB0LD` halts from a configuration exactly when
    `decider` says so. -/
theorem decided : MachineDecidedBy machine decider :=
  machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check exempt_settles

end Decidability.M4N2.Docket.CounterB
