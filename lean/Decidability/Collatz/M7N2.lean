import Utmost.Sweep

/-!
# A seven-state machine whose halting problem is the `3x+1` problem

`1LE0RB_1RF1RC_1LD0RC_0LE0RA_1LA1LB_0RZ1RG_1LC0RG`

Posted by Madison (@madis_sins) on 2026-12-17 as "collatz is in 7 states",
found by Gemini with an SMT solver, with no proof. `halts_iff_collatz` is the
claim: started in state `A` on the first cell of a block of `n ≥ 1` ones on a
blank tape, the machine halts exactly when the `3x+1` orbit of `n` reaches 1.
`decidability/collatz-7x2.md` has the account.

Write `T v = v / 2` for even `v` and `(3 v + 1) / 2` for odd `v`. The machine
passes through a configuration for every value of the `T`-orbit of `n`, in
one of three forms (the head in brackets, the value is the left block plus
twice the right block):

- `cS n`: `[A] 1^n`;
- `cE v` for odd `v ≥ 3`: `0 [E] 1 1^(v-3) 0 1`;
- `cA u` for even `u ≥ 4`: `[A] 1 1^(u-3) 0 1`.

## Pieces

`C` and `G` erase a run of ones to the right (`sweepC`, `sweepG`). At the
first blank `C` writes a one and turns back in `D`; `G` writes a one, steps
left, and `C` writes a second one there. `D` leaves the last erased cell
blank, and `E` and `A` fill the rest from the right, taking turns (`fill`,
`fill_odd`), so the state that arrives at the left end of the run is its
parity.

## Rules

- `halve_step`: `[A] 1 1^(2j+3) 0 R → 0 [A] 1 1^(2j+1) 0 1 R`;
- `halve_end`: `[A] 1 1 0 R → 0 0 [A] 1 R`; together `halve`, which is
  `cS (2k) → cS k` and `cA u → cS (u / 2)`;
- `odd_start`: `[A] 1 1^(2j+2) 0 R → 0 [E] 1 1^(2j) 0 1 R`, which is
  `cS v → cE v` for odd `v ≥ 3`;
- `loop_step`: `0 [E] 1 1^(2j+2) 0 R → [E] 1 1^(2j) 0 1 1 1 R`, one cell to
  the left: two ones of the left block become three of the right block;
- `loop_end_odd`, `loop_end_even`: with the left block used up,
  `0 [E] 1 0 1^b` becomes `[E] 1 1^(b+1) 0 1` or `[A] 1 1^(b+1) 0 1` by the
  parity of `b`;
- `halts_one`: `[A] 1` halts.

A separator that is the blank past the end of the written tape and one that
is written out are treated alike: a list `S` whose first cell reads blank
(`S.headD (blank 2) = 0`) becomes `1 :: S.tail` when a one is written on it.

`Rep` is the relation between a value and its three forms, and the theorem is
`Utmost.halts_iff_of_simulation` for `T` against the machine.
-/

namespace Decidability.Collatz.M7N2

open Utmost
open List (replicate)

/-- Standard-format TM (7, 2): `1LE0RB_1RF1RC_1LD0RC_0LE0RA_1LA1LB_---1RG_1LC0RG` -/
def machine : Utmost.TM 7 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨4, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨5, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .L ⟨4, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 4, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 4, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 5, 0 => .halt
  | 5, 1 => .step ⟨1, by omega⟩ .R ⟨6, by omega⟩
  | 6, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 6, 1 => .step ⟨0, by omega⟩ .R ⟨6, by omega⟩
  | _, _ => .halt

/-! ## Symbols, states and the table -/

/-- A blank cell. -/
abbrev O : Fin 2 := 0
/-- A one. -/
abbrev I : Fin 2 := 1

abbrev qA : Fin 7 := 0
abbrev qB : Fin 7 := 1
abbrev qC : Fin 7 := 2
abbrev qD : Fin 7 := 3
abbrev qE : Fin 7 := 4
abbrev qF : Fin 7 := 5
abbrev qG : Fin 7 := 6

theorem tA0 : machine.trans qA O = .step I .L qE := rfl
theorem tA1 : machine.trans qA I = .step O .R qB := rfl
theorem tB0 : machine.trans qB O = .step I .R qF := rfl
theorem tB1 : machine.trans qB I = .step I .R qC := rfl
theorem tC0 : machine.trans qC O = .step I .L qD := rfl
theorem tC1 : machine.trans qC I = .step O .R qC := rfl
theorem tD0 : machine.trans qD O = .step O .L qE := rfl
theorem tD1 : machine.trans qD I = .step O .R qA := rfl
theorem tE0 : machine.trans qE O = .step I .L qA := rfl
theorem tE1 : machine.trans qE I = .step I .L qB := rfl
theorem tF0 : machine.trans qF O = .halt := rfl
theorem tF1 : machine.trans qF I = .step I .R qG := rfl
theorem tG0 : machine.trans qG O = .step I .L qC := rfl
theorem tG1 : machine.trans qG I = .step O .R qG := rfl

/-! ## Steps onto a cell that may lie past the written tape -/

section Generic

variable {m n : Nat} [NeZero n]

/-- A step to the left from the first cell of `S`, written out or not. -/
theorem step_atR_any_left (M : TM m n) {q q' : Fin m} {w : Fin n} (L S : List (Fin n))
    (h : M.trans q (S.headD (blank n)) = .step w .L q') :
    step M (.running q (Tape.atR L S)) = .running q' (Tape.atL L (w :: S.tail)) := by
  cases S with
  | nil => exact step_atR_nil_left M h L
  | cons a S => exact step_atR_left M h L S

/-- A step to the right from the first cell of `S`, written out or not. -/
theorem step_atR_any_right (M : TM m n) {q q' : Fin m} {w : Fin n} (L S : List (Fin n))
    (h : M.trans q (S.headD (blank n)) = .step w .R q') :
    step M (.running q (Tape.atR L S)) = .running q' (Tape.atR (w :: L) S.tail) := by
  cases S with
  | nil =>
    have h' : M.trans q (blank n) = .step w .R q' := h
    simp [step, Tape.atR, h', Tape.move, Tape.moveRight]
  | cons a S => exact step_atR_right M h L S

/-- A halt on the first cell of `S`, written out or not. -/
theorem step_atR_any_halt (M : TM m n) {q : Fin m} (L S : List (Fin n))
    (h : M.trans q (S.headD (blank n)) = .halt) :
    (step M (.running q (Tape.atR L S))).isHalted = true := by
  cases S with
  | nil =>
    have h' : M.trans q (blank n) = .halt := h
    simp [step, Tape.atR, h', Config.isHalted]
  | cons a S =>
    have h' : M.trans q a = .halt := h
    simp [step, Tape.atR, h', Config.isHalted]

/-- A step to the right from the first cell of `L`, written out or not. -/
theorem step_atL_any_right (M : TM m n) {q q' : Fin m} {w : Fin n} (L R : List (Fin n))
    (h : M.trans q (L.headD (blank n)) = .step w .R q') :
    step M (.running q (Tape.atL L R)) = .running q' (Tape.atR (w :: L.tail) R) := by
  cases L with
  | nil =>
    have h' : M.trans q (blank n) = .step w .R q' := h
    cases R <;> simp [step, Tape.atR, Tape.atL, h', Tape.move, Tape.moveRight]
  | cons a L => exact step_atL_right M h L R

/-- `c'` is reached from `c` in at least one step. -/
def ReachesPos (M : TM m n) (c c' : Config m n) : Prop := ∃ k, 0 < k ∧ run M k c = c'

namespace ReachesPos

variable {M : TM m n} {c c₁ c' : Config m n}

theorem of_step (h₁ : step M c = c₁) (h₂ : Reaches M c₁ c') : ReachesPos M c c' := by
  obtain ⟨k, rfl⟩ := h₂
  exact ⟨k + 1, Nat.succ_pos k, by rw [← h₁]; rfl⟩

theorem reaches (h : ReachesPos M c c') : Reaches M c c' := by
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk⟩

theorem trans (h₁ : ReachesPos M c c₁) (h₂ : Reaches M c₁ c') : ReachesPos M c c' := by
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨a + b, by omega, run_add M a b c⟩

theorem after (h₁ : Reaches M c c₁) (h₂ : ReachesPos M c₁ c') : ReachesPos M c c' := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, hb, rfl⟩ := h₂
  exact ⟨a + b, by omega, run_add M a b c⟩

theorem iter (h : ReachesPos M c c') : ∃ k, 0 < k ∧ Utmost.iter (step M) k c = c' := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, (run_eq_iter M k c).symm⟩

end ReachesPos

end Generic

theorem headD_zeros (k : Nat) : (replicate k O).headD (blank 2) = O := by cases k <;> rfl

theorem tail_zeros (k : Nat) : (replicate k O).tail = replicate (k - 1) O := by cases k <;> rfl

/-! ## Sweeps and the fill -/

/-- `C` erases a run of ones. -/
theorem sweepC (k : Nat) (L R : List (Fin 2)) :
    Reaches machine (.running qC (Tape.atR L (replicate k I ++ R)))
      (.running qC (Tape.atR (replicate k O ++ L) R)) := by
  have h := Reaches.sweepR machine qC (replicate k I) (all_replicate_of (by rfl) k) L R
  rw [List.reverse_replicate, List.map_replicate] at h
  exact h

/-- `G` erases a run of ones. -/
theorem sweepG (k : Nat) (L R : List (Fin 2)) :
    Reaches machine (.running qG (Tape.atR L (replicate k I ++ R)))
      (.running qG (Tape.atR (replicate k O ++ L) R)) := by
  have h := Reaches.sweepR machine qG (replicate k I) (all_replicate_of (by rfl) k) L R
  rw [List.reverse_replicate, List.map_replicate] at h
  exact h

/-- `E` and `A` fill an even run of blanks from the right, and `E` arrives. -/
theorem fill (j : Nat) (L : List (Fin 2)) : ∀ R : List (Fin 2),
    Reaches machine (.running qE (Tape.atL (replicate (2 * j) O ++ L) R))
      (.running qE (Tape.atL L (replicate (2 * j) I ++ R))) := by
  induction j with
  | zero => intro R; exact Reaches.refl _ _
  | succ j ih =>
    intro R
    show Reaches machine (.running qE (Tape.atL (O :: O :: (replicate (2 * j) O ++ L)) R)) _
    refine (Reaches.atL_left machine tE0 _ _).trans ?_
    refine (Reaches.atL_left machine tA0 _ _).trans ?_
    have h := ih (I :: I :: R)
    rw [replicate_append_cons, replicate_append_cons] at h
    exact h

/-- On an odd run it is `A` that arrives. -/
theorem fill_odd (j : Nat) (L R : List (Fin 2)) :
    Reaches machine (.running qE (Tape.atL (replicate (2 * j + 1) O ++ L) R))
      (.running qA (Tape.atL L (replicate (2 * j + 1) I ++ R))) := by
  have e : replicate (2 * j + 1) O ++ L = replicate (2 * j) O ++ O :: L := by
    rw [replicate_append_cons]; rfl
  rw [e]
  refine (fill j (O :: L) R).trans ?_
  exact Reaches.atL_left machine tE0 _ _

/-! ## The rules -/

/-- `[A] 1 1^(2j+3) S → 0 [A] 1 1^(2j+1) 0 1 S'`: one round of the halving. -/
theorem halve_step (j : Nat) (L S : List (Fin 2)) (hS : S.headD (blank 2) = O) :
    ReachesPos machine (.running qA (Tape.atR L (I :: (replicate (2 * j + 3) I ++ S))))
      (.running qA (Tape.atR (O :: L) (I :: (replicate (2 * j + 1) I ++ O :: I :: S.tail)))) := by
  have hC : machine.trans qC (S.headD (blank 2)) = .step I .L qD := by rw [hS]; rfl
  refine ReachesPos.of_step (step_atR_right machine tA1 _ _) ?_
  show Reaches machine (.running qB (Tape.atR (O :: L) (I :: (replicate (2 * j + 2) I ++ S)))) _
  refine (Reaches.atR_right machine tB1 _ _).trans ?_
  refine (sweepC _ _ _).trans ?_
  refine (Reaches.of_step (step_atR_any_left machine _ S hC)).trans ?_
  show Reaches machine
    (.running qD (Tape.atL (O :: (replicate (2 * j + 1) O ++ I :: O :: L)) (I :: S.tail))) _
  refine (Reaches.atL_left machine tD0 _ _).trans ?_
  exact fill_odd j _ _

/-- `[A] 1 1 S → 0 0 [A] 1 S'`: the last round. -/
theorem halve_end (L S : List (Fin 2)) (hS : S.headD (blank 2) = O) :
    ReachesPos machine (.running qA (Tape.atR L (I :: I :: S)))
      (.running qA (Tape.atR (O :: O :: L) (I :: S.tail))) := by
  have hC : machine.trans qC (S.headD (blank 2)) = .step I .L qD := by rw [hS]; rfl
  refine ReachesPos.of_step (step_atR_right machine tA1 _ _) ?_
  refine (Reaches.atR_right machine tB1 _ _).trans ?_
  refine (Reaches.of_step (step_atR_any_left machine _ S hC)).trans ?_
  exact Reaches.atL_right machine tD1 _ _

/-- `[A] 1 1^(2j+1) S → 0^(j+2) [A] 1^(j+1) S'`: an even block is halved. -/
theorem halve (j : Nat) : ∀ L S : List (Fin 2), S.headD (blank 2) = O →
    ReachesPos machine (.running qA (Tape.atR L (I :: (replicate (2 * j + 1) I ++ S))))
      (.running qA (Tape.atR (replicate (j + 2) O ++ L) (replicate (j + 1) I ++ S.tail))) := by
  induction j with
  | zero => intro L S hS; exact halve_end L S hS
  | succ j ih =>
    intro L S hS
    have h1 := halve_step j L S hS
    have h2 := (ih (O :: L) (O :: I :: S.tail) rfl).reaches
    have e2 : replicate (j + 1) I ++ (O :: I :: S.tail).tail = replicate (j + 1 + 1) I ++ S.tail := by
      show replicate (j + 1) I ++ I :: S.tail = _
      rw [replicate_append_cons]; rfl
    rw [replicate_append_cons, e2] at h2
    exact h1.trans h2

/-- `[A] 1 1^(2j+2) S → 0 [E] 1 1^(2j) 0 1 S'`: an odd block goes over to `E`. -/
theorem odd_start (j : Nat) (L S : List (Fin 2)) (hS : S.headD (blank 2) = O) :
    ReachesPos machine (.running qA (Tape.atR L (I :: (replicate (2 * j + 2) I ++ S))))
      (.running qE (Tape.atL (I :: O :: L) (replicate (2 * j) I ++ O :: I :: S.tail))) := by
  have hC : machine.trans qC (S.headD (blank 2)) = .step I .L qD := by rw [hS]; rfl
  refine ReachesPos.of_step (step_atR_right machine tA1 _ _) ?_
  show Reaches machine (.running qB (Tape.atR (O :: L) (I :: (replicate (2 * j + 1) I ++ S)))) _
  refine (Reaches.atR_right machine tB1 _ _).trans ?_
  refine (sweepC _ _ _).trans ?_
  refine (Reaches.of_step (step_atR_any_left machine _ S hC)).trans ?_
  show Reaches machine
    (.running qD (Tape.atL (O :: (replicate (2 * j) O ++ I :: O :: L)) (I :: S.tail))) _
  refine (Reaches.atL_left machine tD0 _ _).trans ?_
  exact fill j _ _

/-- `0 [E] 1 1^(2j+2) 0 R → [E] 1 1^(2j) 0 1 1 1 R`, one cell to the left: two
    ones of the left block for three of the right block. `Lc` is the tape left
    of the head's cell, and its first cell reads blank. -/
theorem loop_step (j : Nat) (Lc R : List (Fin 2)) (hL : Lc.headD (blank 2) = O) :
    Reaches machine (.running qE (Tape.atL (I :: Lc) (replicate (2 * j + 2) I ++ O :: R)))
      (.running qE (Tape.atL (I :: Lc.tail) (replicate (2 * j) I ++ O :: I :: I :: I :: R))) := by
  have hB : machine.trans qB (Lc.headD (blank 2)) = .step I .R qF := by rw [hL]; rfl
  -- `E` leaves the head's one, `B` writes a one on the blank to its left
  refine (Reaches.atL_left machine tE1 _ _).trans ?_
  refine (Reaches.of_step (step_atL_any_right machine Lc _ hB)).trans ?_
  refine (Reaches.atR_right machine tF1 _ _).trans ?_
  -- the `G` sweep: the block is erased and two ones are written at its end
  refine (sweepG _ _ _).trans ?_
  refine (Reaches.atR_left machine tG0 _ _).trans ?_
  show Reaches machine
    (.running qC (Tape.atL (O :: O :: (replicate (2 * j) O ++ I :: I :: Lc.tail)) (I :: R))) _
  refine (Reaches.atL_left machine tC0 _ _).trans ?_
  refine (Reaches.atL_left machine tD0 _ _).trans ?_
  refine (fill j _ _).trans ?_
  -- `E` again, and now `B` finds the one it wrote: the `C` sweep
  refine (Reaches.atL_left machine tE1 _ _).trans ?_
  refine (Reaches.atL_right machine tB1 _ _).trans ?_
  show Reaches machine
    (.running qC (Tape.atR (I :: Lc.tail) (replicate (2 * j + 1) I ++ O :: I :: I :: R))) _
  refine (sweepC _ _ _).trans ?_
  refine (Reaches.atR_left machine tC0 _ _).trans ?_
  show Reaches machine
    (.running qD (Tape.atL (O :: (replicate (2 * j) O ++ I :: Lc.tail)) (I :: I :: I :: R))) _
  refine (Reaches.atL_left machine tD0 _ _).trans ?_
  exact fill j _ _

/-- The loop run to its end: `2j` ones of the left block become `3j` of the
    right block, `j` cells further left. -/
theorem loop (j : Nat) : ∀ (zl : Nat) (R : List (Fin 2)),
    Reaches machine (.running qE (Tape.atL (I :: replicate zl O) (replicate (2 * j) I ++ O :: R)))
      (.running qE (Tape.atL (I :: replicate (zl - j) O) (O :: (replicate (3 * j) I ++ R)))) := by
  induction j with
  | zero => intro zl R; exact Reaches.refl _ _
  | succ j ih =>
    intro zl R
    have h1 := loop_step j (replicate zl O) R (headD_zeros zl)
    rw [tail_zeros] at h1
    have h2 := ih (zl - 1) (I :: I :: I :: R)
    have e1 : zl - 1 - j = zl - (j + 1) := by omega
    rw [replicate_append_cons, replicate_append_cons, replicate_append_cons, e1] at h2
    exact h1.trans h2

/-- With the left block used up: `0 [E] 1 0 1^b T` is erased whole and one
    one is written past it. `D` is then on the last erased cell. -/
theorem loop_end_core (b : Nat) (Lc T : List (Fin 2)) (hL : Lc.headD (blank 2) = O)
    (hT : T.headD (blank 2) = O) :
    ReachesPos machine (.running qE (Tape.atL (I :: Lc) (O :: (replicate b I ++ T))))
      (.running qE (Tape.atL (replicate (b + 1) O ++ I :: Lc.tail) (O :: I :: T.tail))) := by
  have hB : machine.trans qB (Lc.headD (blank 2)) = .step I .R qF := by rw [hL]; rfl
  have hC : machine.trans qC (T.headD (blank 2)) = .step I .L qD := by rw [hT]; rfl
  refine ReachesPos.of_step (step_atL_left machine tE1 _ _) ?_
  refine (Reaches.of_step (step_atL_any_right machine Lc _ hB)).trans ?_
  refine (Reaches.atR_right machine tF1 _ _).trans ?_
  -- `G` is on the separator at once
  refine (Reaches.atR_left machine tG0 _ _).trans ?_
  refine (Reaches.atL_right machine tC1 _ _).trans ?_
  show Reaches machine (.running qC (Tape.atR (O :: I :: Lc.tail) (replicate (b + 1) I ++ T))) _
  refine (sweepC _ _ _).trans ?_
  refine (Reaches.of_step (step_atR_any_left machine _ T hC)).trans ?_
  rw [replicate_append_cons]
  exact Reaches.atL_left machine tD0 _ _

/-- `0 [E] 1 0 1^(2i+1) T → [E] 1 1^(2i+2) 0 1 T'`. -/
theorem loop_end_odd (i : Nat) (Lc T : List (Fin 2)) (hL : Lc.headD (blank 2) = O)
    (hT : T.headD (blank 2) = O) :
    ReachesPos machine (.running qE (Tape.atL (I :: Lc) (O :: (replicate (2 * i + 1) I ++ T))))
      (.running qE (Tape.atL (I :: Lc.tail) (replicate (2 * i + 2) I ++ O :: I :: T.tail))) :=
  (loop_end_core (2 * i + 1) Lc T hL hT).trans (fill (i + 1) _ _)

/-- `0 [E] 1 0 1^(2i) T → [A] 1 1^(2i+1) 0 1 T'`. -/
theorem loop_end_even (i : Nat) (Lc T : List (Fin 2)) (hL : Lc.headD (blank 2) = O)
    (hT : T.headD (blank 2) = O) :
    ReachesPos machine (.running qE (Tape.atL (I :: Lc) (O :: (replicate (2 * i) I ++ T))))
      (.running qA (Tape.atR Lc.tail (I :: (replicate (2 * i + 1) I ++ O :: I :: T.tail)))) :=
  (loop_end_core (2 * i) Lc T hL hT).trans (fill_odd i _ _)

/-- `[A] 1` on blanks halts. -/
theorem halts_one (L T : List (Fin 2)) (hT : T.headD (blank 2) = O)
    (hT' : T.tail.headD (blank 2) = O) :
    Halts machine (.running qA (Tape.atR L (I :: T))) := by
  have hB : machine.trans qB (T.headD (blank 2)) = .step I .R qF := by rw [hT]; rfl
  have hF : machine.trans qF (T.tail.headD (blank 2)) = .halt := by rw [hT']; rfl
  refine ((Reaches.atR_right machine tA1 _ _).trans
    (Reaches.of_step (step_atR_any_right machine _ T hB))).halts_of ?_
  exact ⟨1, step_atR_any_halt machine _ _ hF⟩

/-! ## The three forms -/

/-- `[A] 1^n` between written blanks: the value `n`. -/
def cS (n zl zr : Nat) : Config 7 2 :=
  .running qA (Tape.atR (replicate zl O) (replicate n I ++ replicate zr O))

/-- `0 [E] 1 1^(v-3) 0 1`: an odd value `v ≥ 3`. -/
def cE (v zl zr : Nat) : Config 7 2 :=
  .running qE (Tape.atL (I :: replicate zl O) (replicate (v - 3) I ++ O :: I :: replicate zr O))

/-- `[A] 1 1^(u-3) 0 1`: an even value `u ≥ 4`. -/
def cA (u zl zr : Nat) : Config 7 2 :=
  .running qA (Tape.atR (replicate zl O) (I :: (replicate (u - 3) I ++ O :: I :: replicate zr O)))

/-- `cS (2k+2) → cS (k+1)`. -/
theorem S_even (k zl zr : Nat) :
    ReachesPos machine (cS (2 * k + 2) zl zr) (cS (k + 1) (k + 2 + zl) (zr - 1)) := by
  have h := halve k (replicate zl O) (replicate zr O) (headD_zeros zr)
  rw [tail_zeros, List.replicate_append_replicate] at h
  exact h

/-- `cS (2k+3) → cE (2k+3)`. -/
theorem S_odd (k zl zr : Nat) :
    ReachesPos machine (cS (2 * k + 3) zl zr) (cE (2 * k + 3) (zl + 1) (zr - 1)) := by
  have h := odd_start k (replicate zl O) (replicate zr O) (headD_zeros zr)
  rw [tail_zeros] at h
  exact h

/-- `cA (2j+4) → cS (j+2)`. -/
theorem A_halve (j zl zr : Nat) :
    ReachesPos machine (cA (2 * j + 4) zl zr) (cS (j + 2) (j + 2 + zl) zr) := by
  have h := halve j (replicate zl O) (O :: I :: replicate zr O) rfl
  have e : replicate (j + 1) I ++ (O :: I :: replicate zr O).tail =
      replicate (j + 2) I ++ replicate zr O := by
    show replicate (j + 1) I ++ I :: replicate zr O = _
    rw [replicate_append_cons]; rfl
  rw [e, List.replicate_append_replicate] at h
  exact h

/-- `cE (4i+3) → cE (6i+5)`: `T (4i+3) = 6i+5`, odd. -/
theorem E_odd (i zl zr : Nat) :
    ReachesPos machine (cE (4 * i + 3) zl zr) (cE (6 * i + 5) (zl - 2 * i - 1) (zr - 1)) := by
  have h1 := loop (2 * i) zl (I :: replicate zr O)
  rw [replicate_append_cons] at h1
  have h2 := loop_end_odd (3 * i) (replicate (zl - 2 * i) O) (replicate zr O)
    (headD_zeros _) (headD_zeros _)
  rw [tail_zeros, tail_zeros] at h2
  have e1 : 2 * (2 * i) = 4 * i + 3 - 3 := by omega
  have e2 : 3 * (2 * i) = 2 * (3 * i) := by omega
  have e3 : 2 * (3 * i) + 2 = 6 * i + 5 - 3 := by omega
  rw [e1, e2] at h1
  rw [e3] at h2
  exact ReachesPos.after h1 h2

/-- `cE (4i+5) → cA (6i+8)`: `T (4i+5) = 6i+8`, even. -/
theorem E_even (i zl zr : Nat) :
    ReachesPos machine (cE (4 * i + 5) zl zr) (cA (6 * i + 8) (zl - (2 * i + 1) - 1) (zr - 1)) := by
  have h1 := loop (2 * i + 1) zl (I :: replicate zr O)
  rw [replicate_append_cons] at h1
  have h2 := loop_end_even (3 * i + 2) (replicate (zl - (2 * i + 1)) O) (replicate zr O)
    (headD_zeros _) (headD_zeros _)
  rw [tail_zeros, tail_zeros] at h2
  have e1 : 2 * (2 * i + 1) = 4 * i + 5 - 3 := by omega
  have e2 : 3 * (2 * i + 1) + 1 = 2 * (3 * i + 2) := by omega
  have e3 : 2 * (3 * i + 2) + 1 = 6 * i + 8 - 3 := by omega
  rw [e1] at h1
  rw [e3] at h2
  have h1' : Reaches machine (cE (4 * i + 5) zl zr)
      (.running qE (Tape.atL (I :: replicate (zl - (2 * i + 1)) O)
        (O :: (replicate (2 * (3 * i + 2)) I ++ replicate zr O)))) := by
    rw [← e2]
    exact h1
  exact ReachesPos.after h1' h2

/-- `cS 1` halts. -/
theorem S_one (zl zr : Nat) : Halts machine (cS 1 zl zr) :=
  halts_one (replicate zl O) (replicate zr O) (headD_zeros zr)
    (by rw [tail_zeros]; exact headD_zeros _)

/-! ## The `3x+1` map and the simulation -/

/-- The `3x+1` map with the halving after an odd step taken at once. -/
def T (v : Nat) : Nat := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

/-- The `3x+1` map. -/
def collatz (v : Nat) : Nat := if v % 2 = 0 then v / 2 else 3 * v + 1

/-- A value and the configurations that hold it. -/
inductive Rep : Nat → Config 7 2 → Prop
  | S (n zl zr : Nat) (h : 1 ≤ n) : Rep n (cS n zl zr)
  | E (v zl zr : Nat) (h : 3 ≤ v) (hodd : v % 2 = 1) : Rep v (cE v zl zr)
  | A (u zl zr : Nat) (h : 4 ≤ u) (heven : u % 2 = 0) : Rep u (cA u zl zr)

theorem Rep.running {v : Nat} {c : Config 7 2} (h : Rep v c) : c.isHalted = false := by
  cases h <;> rfl

/-- From `cE v` the machine reaches a configuration that holds `T v`. -/
theorem E_next (v zl zr : Nat) (h : 3 ≤ v) (hodd : v % 2 = 1) :
    ∃ c, ReachesPos machine (cE v zl zr) c ∧ Rep (T v) c := by
  have hT : T v = (3 * v + 1) / 2 := by unfold T; rw [if_neg (by omega)]
  by_cases h4 : v % 4 = 3
  · obtain ⟨i, rfl⟩ : ∃ i, v = 4 * i + 3 := ⟨v / 4, by omega⟩
    refine ⟨_, E_odd i zl zr, ?_⟩
    rw [hT, show (3 * (4 * i + 3) + 1) / 2 = 6 * i + 5 by omega]
    exact Rep.E _ _ _ (by omega) (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, v = 4 * i + 5 := ⟨v / 4 - 1, by omega⟩
    refine ⟨_, E_even i zl zr, ?_⟩
    rw [hT, show (3 * (4 * i + 5) + 1) / 2 = 6 * i + 8 by omega]
    exact Rep.A _ _ _ (by omega) (by omega)

/-- One step of `T` is a positive number of steps of the machine. -/
theorem rep_step (v : Nat) (c : Config 7 2) (h : Rep v c) (hv : v ≠ 1) :
    ∃ c', ReachesPos machine c c' ∧ Rep (T v) c' := by
  cases h with
  | S zl zr h1 =>
    by_cases he : v % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 2 := ⟨v / 2 - 1, by omega⟩
      refine ⟨_, S_even k zl zr, ?_⟩
      have hT : T (2 * k + 2) = k + 1 := by unfold T; rw [if_pos (by omega)]; omega
      rw [hT]
      exact Rep.S _ _ _ (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 3 := ⟨(v - 3) / 2, by omega⟩
      obtain ⟨c', hc', hr⟩ := E_next (2 * k + 3) (zl + 1) (zr - 1) (by omega) (by omega)
      exact ⟨c', (S_odd k zl zr).trans hc'.reaches, hr⟩
  | E zl zr h3 hodd => exact E_next v zl zr h3 hodd
  | A zl zr h4 heven =>
    obtain ⟨j, rfl⟩ : ∃ j, v = 2 * j + 4 := ⟨v / 2 - 2, by omega⟩
    refine ⟨_, A_halve j zl zr, ?_⟩
    have hT : T (2 * j + 4) = j + 2 := by unfold T; rw [if_pos (by omega)]; omega
    rw [hT]
    exact Rep.S _ _ _ (by omega)

/-- The machine halts from a configuration that holds `v` exactly when the
    `T`-orbit of `v` reaches 1. -/
theorem halts_iff_of_rep (v : Nat) (c : Config 7 2) (h : Rep v c) :
    Halts machine c ↔ ∃ k, iter T k v = 1 := by
  rw [halts_iff_iter]
  have key := halts_iff_of_simulation T (step machine) (fun a => decide (a = 1)) Config.isHalted
    Rep (isHalted_step machine) ?_ ?_ ?_ h
  · rw [key]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, of_decide_eq_true hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, decide_eq_true hk⟩
  · intro a b hr ha
    have ha1 : a = 1 := of_decide_eq_true ha
    subst ha1
    cases hr with
    | S zl zr _ => exact (halts_iff_iter machine _).mp (S_one zl zr)
    | E zl zr h3 _ => exact absurd h3 (by decide)
    | A zl zr h4 _ => exact absurd h4 (by decide)
  · intro a b hr hb
    rw [hr.running] at hb
    exact absurd hb Bool.false_ne_true
  · intro a b hr ha
    have ha1 : a ≠ 1 := of_decide_eq_false ha
    obtain ⟨c', hc', hr'⟩ := rep_step a b hr ha1
    obtain ⟨k, hk, hc⟩ := hc'.iter
    exact ⟨k, hk, hc ▸ hr'⟩

/-- The tape `1^n` with the head on its first cell. -/
theorem ofList_ones (n : Nat) :
    (.running qA (Tape.ofList (replicate (n + 1) I)) : Config 7 2) = cS (n + 1) 0 0 := by
  simp [cS, Tape.ofList, Tape.atR, List.replicate_succ]

/-- Started in `A` on the first cell of `1^n`, the machine halts exactly when
    the orbit of `n` under `T` reaches 1. -/
theorem halts_iff (n : Nat) (h : 1 ≤ n) :
    HaltsFrom machine qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter T k n = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  show Halts machine (.running qA (Tape.ofList (replicate (n + 1) I))) ↔ _
  rw [ofList_ones]
  exact halts_iff_of_rep _ _ (Rep.S _ 0 0 (by omega))

/-! ## The same for the `3x+1` map itself -/

theorem T_even {v : Nat} (h : v % 2 = 0) : T v = collatz v := by
  unfold T collatz; rw [if_pos h, if_pos h]

theorem T_odd {v : Nat} (h : v % 2 = 1) : T v = collatz (collatz v) := by
  have h' : collatz v = 3 * v + 1 := by unfold collatz; rw [if_neg (by omega)]
  rw [h']
  unfold T collatz
  rw [if_neg (by omega), if_pos (by omega)]

theorem T_pos {v : Nat} (h : 1 ≤ v) : 1 ≤ T v := by
  unfold T
  split <;> omega

/-- The orbit under `T` reaches 1 exactly when the orbit under `3x+1` does. -/
theorem reaches_one_iff (n : Nat) (h : 1 ≤ n) :
    (∃ k, iter T k n = 1) ↔ ∃ k, iter collatz k n = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing n with
    | zero => exact ⟨0, hk⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih (T n) (T_pos h) hk
      by_cases he : n % 2 = 0
      · rw [T_even he] at hj
        exact ⟨j + 1, hj⟩
      · rw [T_odd (by omega)] at hj
        exact ⟨j + 1 + 1, hj⟩
  · rintro ⟨k, hk⟩
    induction k using Nat.strongRecOn generalizing n with
    | _ k ih =>
      by_cases h1 : n = 1
      · exact ⟨0, h1⟩
      · cases k with
        | zero => exact absurd hk h1
        | succ k =>
          have hk' : iter collatz k (collatz n) = 1 := hk
          by_cases he : n % 2 = 0
          · rw [← T_even he] at hk'
            obtain ⟨j, hj⟩ := ih k (by omega) (T n) (T_pos h) hk'
            exact ⟨j + 1, hj⟩
          · have hc : collatz n = 3 * n + 1 := by unfold collatz; rw [if_neg he]
            cases k with
            | zero =>
              have h0 : collatz n = 1 := hk'
              rw [hc] at h0
              exact absurd h0 (by omega)
            | succ k =>
              have hk'' : iter collatz k (collatz (collatz n)) = 1 := hk'
              rw [← T_odd (by omega)] at hk''
              obtain ⟨j, hj⟩ := ih k (by omega) (T n) (T_pos h) hk''
              exact ⟨j + 1, hj⟩

/-- **The halting problem of this machine on unary inputs is the `3x+1`
    problem.** Started in state `A` on the first cell of a block of `n ≥ 1`
    ones on a blank tape, it halts exactly when the `3x+1` orbit of `n`
    reaches 1. -/
theorem halts_iff_collatz (n : Nat) (h : 1 ≤ n) :
    HaltsFrom machine qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter collatz k n = 1 :=
  (halts_iff n h).trans (reaches_one_iff n h)

/-- A run the kernel evaluates: on `1^3` the machine is still running after
    85 steps and has halted after 86 (`3, 5, 8, 4, 2, 1` under `T`). -/
example : (run machine 85 (.running qA (Tape.ofList (replicate 3 I)))).isHalted = false ∧
    (run machine 86 (.running qA (Tape.ofList (replicate 3 I)))).isHalted = true := by
  decide +kernel

end Decidability.Collatz.M7N2
