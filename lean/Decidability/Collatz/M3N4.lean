import Decidability.Collatz.Ternary

/-!
# A three-state, four-symbol machine whose halting problem is the `3x+1` problem

`0RA0RB1LB1RC_3RC2RC1LA---_1LC2RC0LA0RZ`

Posted by Madison (@madis_sins) on 2026-12-26 with no encoding and no proof.
`halts_iff_collatz` is the claim: started in state `A` on the first cell of a
block of `n ≥ 1` ones on a blank tape, the machine halts exactly when the
`3x+1` orbit of `n` reaches 1. `decidability/collatz-unary.md` has the
account by hand, and `decidability/collatz/lean-3x4.md` what the proof
changed in it.

    A: 0 -> 0RA   1 -> 0RB   2 -> 1LB   3 -> 1RC
    B: 0 -> 3RC   1 -> 2RC   2 -> 1LA   3 -> ---  (never read)
    C: 0 -> 1LC   1 -> 2RC   2 -> 0LA   3 -> halt

Write `T v = v / 2` for even `v` and `(3 v + 1) / 2` for odd `v`. The machine
is unary. It holds a value `v ≥ 2` as a block of `m = v - 1` twos with `C` on
the blank to its right, the *gap*, and on `m` one step of `T` is

- `m` odd: `m ↦ (m - 1) / 2`;
- `m` even: `m ↦ 3 (m / 2) + 1`.

Both are one loop that takes two twos off the block and puts ones on the far
side of the gap, one for the first case and three for the second. The head is
in brackets below.

## Forms

- `cS n`: `[A] 1^n`, the value `n ≥ 1`. The start is `cS n`.
- `cR m`: `2^m [C] 0`, the value `m + 1`, for `m ≥ 1`.

Between them the tape is `2^j [C] 0 1^r`: `j` twos, the gap, `r` ones.

## Pieces

- `sweepC`: `C` makes a run of ones twos, rightward.
- `walk`, `walk_odd`: `A` and `B` in turn make a run of twos ones, leftward.
  `A` arrives at the far end of an even run and `B` of an odd one, so the
  state that meets the cell left of the block is the parity of the block.
- `turn`: `2 [C] 0 R → [A] · 0 1 R`. `C` fills the gap with a one and erases
  the last two, which is the new gap.

## Rules

- `odd_step`: `0 2^(2i+3) [C] 0 R → 0 0 0 2^(2i+1) [C] 0 1 R`. `A` meets the
  blank on the left, walks back over it, erases the first one, `B` makes the
  next a two and `C` the rest.
- `odd_end`: `0 2 [C] 0 R → 0 0 0 [A] 1 R`. With one two left `A` meets
  nothing but blanks on its way back and stops on the ones.
- `odd_loop`: `2^(2k+1) [C] 0 R → [A] 1^(k+1) R`, which is `cR (2k+1) → cS (k+1)`.
- `even_step`: `0 2^(2i+4) [C] 0 R → 2^(2i+2) [C] 0 1 1 1 R`, one cell to the
  left. `B` meets the blank on the left and writes a 3 there. Three sweeps
  follow, and the cell at the left end counts them: blank, 3, 1, and then 2,
  which is a two of the block again.
- `even_end`: `0 2 2 [C] 0 R → 2 [C] 1 1 1 R`. The third sweep has no two to
  erase: `C` fills the gap, finds the 1 at the left end and is back on the
  ones at once.
- `even_loop`: `2^(2k+2) [C] 0 R → 2 [C] 1^(3k+3) R`, and `sweepC` makes that
  `cR (2k+2) → cR (3k+4)`.
- `S_start`: `cS (v+2) → cR (v+1)`. `A` erases the first one, `B` makes the
  second a two, `C` the rest.
- `S_one`: `cS 1` halts. `A` erases the one, `B` writes a 3 on the blank, `C`
  writes a one on the next blank, steps back onto the 3 and halts.

The halt is `(C, 3)`. A 3 is written only by `B` on a blank, and in
`even_step` and `even_end` it is `A` that comes back to it.

## The entry `(B, 3)` is never read

No run from a start of the theorem gets to it: after `B` writes the 3 an odd
number of twos stand right of it, the turn erases one, and the walk back
over the rest ends in `A`.
Everything below is proved for any table `M` with `Agrees M`, which is the
table of `machine` except perhaps at `(B, 3)`, and
`halts_iff_collatz_of_agrees` is the theorem for all of them.

## Zeros

An erased cell is a written zero, and the tape type does not tell it from the
blank past the end of a list. So each form carries a count of written zeros
on either side (`zl`, `zr`), `Rep` holds for all of them, and a step that
reads the blank left of the block is stated for any list `L` whose first
cell, or the blank if it is empty, is a zero. The gap of `cR` is written out:
`Tape.atR L [] = Tape.atR L [0]` by `rfl` (`atR_zeros`).

`Rep` relates a value to its forms, and the theorem is
`Ternary.halts_iff_of_rounds` for `T` against the machine, then
`M7N2.reaches_one_iff` for `T` against the `3x+1` map itself.
-/

namespace Decidability.Collatz.M3N4

open Utmost
open List (replicate)
open Decidability.Collatz.M7N2 (ReachesPos step_atR_any_left step_atR_any_right
  step_atL_any_right T collatz reaches_one_iff)
open Decidability.Collatz.Ternary (halts_iff_of_rounds)

/-- Standard-format TM (3, 4): `0RA0RB1LB1RC_3RC2RC1LA---_1LC2RC0LA---` -/
def machine : Utmost.TM 3 4 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 0, 2 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 0, 3 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 0 => .step ⟨3, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 1, 2 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 3 => .halt
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 2, 1 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 2, 2 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 2, 3 => .halt
  | _, _ => .halt

/-! ## Symbols, states and the table -/

/-- A blank cell. -/
abbrev O : Fin 4 := 0
/-- A one: a cell of the input, and of the block past the gap. -/
abbrev I : Fin 4 := 1
/-- A two: a cell of the block that holds the value. -/
abbrev II : Fin 4 := 2
/-- The mark `B` leaves at the left end at the start of a tripling round. -/
abbrev III : Fin 4 := 3

abbrev qA : Fin 3 := 0
abbrev qB : Fin 3 := 1
abbrev qC : Fin 3 := 2

/-- `M` has the table of `machine`, except perhaps at `(B, 3)`. -/
def Agrees (M : TM 3 4) : Prop :=
  ∀ (q : Fin 3) (s : Fin 4), q ≠ qB ∨ s ≠ III → M.trans q s = machine.trans q s

theorem agrees_machine : Agrees machine := fun _ _ _ => rfl

/-- A run of `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 4) := replicate k O

theorem headD_zeros (k : Nat) : (zeros k).headD (blank 4) = O := by cases k <;> rfl

theorem tail_zeros (k : Nat) : (zeros k).tail = zeros (k - 1) := by cases k <;> rfl

/-- The head on the first of a run of zeros right of it, or on the blank past
    the end of the tape: either way it is on a zero. -/
theorem atR_zeros (L : List (Fin 4)) (k : Nat) :
    Tape.atR L (zeros k) = Tape.atR L (O :: zeros (k - 1)) := by cases k <;> rfl

section Machine

variable {M : TM 3 4} (hM : Agrees M)
include hM

theorem tA0 : M.trans qA O = .step O .R qA := hM qA O (Or.inl (by decide))
theorem tA1 : M.trans qA I = .step O .R qB := hM qA I (Or.inl (by decide))
theorem tA2 : M.trans qA II = .step I .L qB := hM qA II (Or.inl (by decide))
theorem tA3 : M.trans qA III = .step I .R qC := hM qA III (Or.inl (by decide))
theorem tB0 : M.trans qB O = .step III .R qC := hM qB O (Or.inr (by decide))
theorem tB1 : M.trans qB I = .step II .R qC := hM qB I (Or.inr (by decide))
theorem tB2 : M.trans qB II = .step I .L qA := hM qB II (Or.inr (by decide))
theorem tC0 : M.trans qC O = .step I .L qC := hM qC O (Or.inl (by decide))
theorem tC1 : M.trans qC I = .step II .R qC := hM qC I (Or.inl (by decide))
theorem tC2 : M.trans qC II = .step O .L qA := hM qC II (Or.inl (by decide))
theorem tC3 : M.trans qC III = .halt := hM qC III (Or.inl (by decide))

/-! ## Sweeps, the walk back and the turn -/

/-- `C` makes a run of ones twos. -/
theorem sweepC (k : Nat) (L R : List (Fin 4)) :
    Reaches M (.running qC (Tape.atR L (replicate k I ++ R)))
      (.running qC (Tape.atR (replicate k II ++ L) R)) := by
  have hl : M.loops .R qC I = true := by unfold TM.loops; rw [tC1 hM]; rfl
  have hw : M.write qC I = II := by unfold TM.write; rw [tC1 hM]
  have h := Reaches.sweepR M qC (replicate k I) (all_replicate_of hl k) L R
  rw [List.reverse_replicate, List.map_replicate, hw] at h
  exact h

/-- `A` and `B` make an even run of twos ones from the right, and `A` arrives. -/
theorem walk (k : Nat) (L : List (Fin 4)) : ∀ R : List (Fin 4),
    Reaches M (.running qA (Tape.atL (replicate (2 * k) II ++ L) R))
      (.running qA (Tape.atL L (replicate (2 * k) I ++ R))) := by
  induction k with
  | zero => intro R; exact Reaches.refl _ _
  | succ k ih =>
    intro R
    show Reaches M (.running qA (Tape.atL (II :: II :: (replicate (2 * k) II ++ L)) R)) _
    refine (Reaches.atL_left M (tA2 hM) _ _).trans ?_
    refine (Reaches.atL_left M (tB2 hM) _ _).trans ?_
    have h := ih (I :: I :: R)
    rw [replicate_append_cons, replicate_append_cons] at h
    exact h

/-- On an odd run it is `B` that arrives. -/
theorem walk_odd (k : Nat) (L R : List (Fin 4)) :
    Reaches M (.running qA (Tape.atL (replicate (2 * k + 1) II ++ L) R))
      (.running qB (Tape.atL L (replicate (2 * k + 1) I ++ R))) := by
  have e : replicate (2 * k + 1) II ++ L = replicate (2 * k) II ++ II :: L := by
    rw [replicate_append_cons]; rfl
  rw [e]
  refine (walk hM k (II :: L) R).trans ?_
  exact Reaches.atL_left M (tA2 hM) _ _

/-- `2 [C] 0 R → [A] · 0 1 R`: `C` fills the gap with a one and erases the
    last two of the block, which is the new gap. `A` is on the cell left of
    it. -/
theorem turn (L R : List (Fin 4)) :
    ReachesPos M (.running qC (Tape.atR (II :: L) (O :: R)))
      (.running qA (Tape.atL L (O :: I :: R))) :=
  ReachesPos.of_step (step_atR_left M (tC0 hM) _ _) (Reaches.atL_left M (tC2 hM) _ _)

/-! ## An odd block: the halving -/

/-- `0 2^(2i+3) [C] 0 R → 0 0 0 2^(2i+1) [C] 0 1 R`: two twos of the block for
    one one past the gap. `L` is the tape left of the block, and its first
    cell reads blank. -/
theorem odd_step (i : Nat) (L R : List (Fin 4)) (hL : L.headD (blank 4) = O) :
    ReachesPos M (.running qC (Tape.atR (replicate (2 * i + 3) II ++ L) (O :: R)))
      (.running qC (Tape.atR (replicate (2 * i + 1) II ++ O :: O :: L.tail) (O :: I :: R))) := by
  have hA : M.trans qA (L.headD (blank 4)) = .step O .R qA := by rw [hL]; exact tA0 hM
  refine (turn hM (replicate (2 * i + 2) II ++ L) R).trans ?_
  refine (walk hM (i + 1) L _).trans ?_
  -- `A` on the blank left of the block turns back
  refine (Reaches.of_step (step_atL_any_right M L _ hA)).trans ?_
  show Reaches M
    (.running qA (Tape.atR (O :: L.tail) (I :: I :: (replicate (2 * i) I ++ O :: I :: R)))) _
  refine (Reaches.atR_right M (tA1 hM) _ _).trans ?_
  refine (Reaches.atR_right M (tB1 hM) _ _).trans ?_
  have h := sweepC hM (2 * i) (II :: O :: O :: L.tail) (O :: I :: R)
  rw [replicate_append_cons] at h
  exact h

/-- `0 2 [C] 0 R → 0 0 0 [A] 1 R`: the last two. `A` walks back over the
    blank and the erased two and is on the one that fills the old gap. -/
theorem odd_end (L R : List (Fin 4)) (hL : L.headD (blank 4) = O) :
    ReachesPos M (.running qC (Tape.atR (II :: L) (O :: R)))
      (.running qA (Tape.atR (O :: O :: L.tail) (I :: R))) := by
  have hA : M.trans qA (L.headD (blank 4)) = .step O .R qA := by rw [hL]; exact tA0 hM
  refine (turn hM L R).trans ?_
  refine (Reaches.of_step (step_atL_any_right M L _ hA)).trans ?_
  exact Reaches.atR_right M (tA0 hM) _ _

/-- `2^(2k+1) [C] 0 R → [A] 1^(k+1) R`: an odd block is halved, rounded up. -/
theorem odd_loop (k : Nat) : ∀ (zl : Nat) (R : List (Fin 4)),
    ∃ zl', ReachesPos M (.running qC (Tape.atR (replicate (2 * k + 1) II ++ zeros zl) (O :: R)))
      (.running qA (Tape.atR (zeros zl') (replicate (k + 1) I ++ R))) := by
  induction k with
  | zero =>
    intro zl R
    have h := odd_end hM (zeros zl) R (headD_zeros zl)
    rw [tail_zeros] at h
    exact ⟨zl - 1 + 2, h⟩
  | succ k ih =>
    intro zl R
    have h1 := odd_step hM k (zeros zl) R (headD_zeros zl)
    rw [tail_zeros] at h1
    obtain ⟨zl', h2⟩ := ih (zl - 1 + 2) (I :: R)
    rw [replicate_append_cons] at h2
    exact ⟨zl', h1.trans h2.reaches⟩

/-! ## An even block: the tripling -/

/-- `0 2^(2i+4) [C] 0 R → 2^(2i+2) [C] 0 1 1 1 R`, one cell to the left: two
    twos of the block for three ones past the gap, in three sweeps. The cell
    left of the block counts them: blank, 3, 1, and then a two of the block. -/
theorem even_step (i : Nat) (L R : List (Fin 4)) (hL : L.headD (blank 4) = O) :
    Reaches M (.running qC (Tape.atR (replicate (2 * i + 4) II ++ L) (O :: R)))
      (.running qC (Tape.atR (replicate (2 * i + 2) II ++ L.tail) (O :: I :: I :: I :: R))) := by
  have hB : M.trans qB (L.headD (blank 4)) = .step III .R qC := by rw [hL]; exact tB0 hM
  -- first sweep: `B` arrives at the blank and writes a 3
  refine (turn hM (replicate (2 * i + 3) II ++ L) R).reaches.trans ?_
  refine (walk_odd hM (i + 1) L _).trans ?_
  refine (Reaches.of_step (step_atL_any_right M L _ hB)).trans ?_
  refine (sweepC hM (2 * i + 3) _ _).trans ?_
  -- second sweep: `A` arrives at the 3 and makes it a 1
  refine (turn hM (replicate (2 * i + 2) II ++ III :: L.tail) _).reaches.trans ?_
  refine (walk hM (i + 1) _ _).trans ?_
  refine (Reaches.atL_right M (tA3 hM) _ _).trans ?_
  refine (sweepC hM (2 * i + 2) _ _).trans ?_
  -- third sweep: `B` arrives at the 1 and makes it a 2
  refine (turn hM (replicate (2 * i + 1) II ++ I :: L.tail) _).reaches.trans ?_
  refine (walk_odd hM i _ _).trans ?_
  refine (Reaches.atL_right M (tB1 hM) _ _).trans ?_
  have h := sweepC hM (2 * i + 1) (II :: L.tail) (O :: I :: I :: I :: R)
  rw [replicate_append_cons] at h
  exact h

/-- `0 2 2 [C] 0 R → 2 [C] 1 1 1 R`: the last two twos. The third sweep has
    no two to erase: `C` fills the gap, steps left onto the 1 at the left end,
    makes it a 2 and is on the first of the ones. -/
theorem even_end (L R : List (Fin 4)) (hL : L.headD (blank 4) = O) :
    ReachesPos M (.running qC (Tape.atR (II :: II :: L) (O :: R)))
      (.running qC (Tape.atR (II :: L.tail) (I :: I :: I :: R))) := by
  have hB : M.trans qB (L.headD (blank 4)) = .step III .R qC := by rw [hL]; exact tB0 hM
  -- first sweep
  refine (turn hM (II :: L) R).trans ?_
  refine (Reaches.atL_left M (tA2 hM) _ _).trans ?_
  refine (Reaches.of_step (step_atL_any_right M L _ hB)).trans ?_
  refine (Reaches.atR_right M (tC1 hM) _ _).trans ?_
  -- second sweep
  refine (turn hM (III :: L.tail) _).reaches.trans ?_
  refine (Reaches.atL_right M (tA3 hM) _ _).trans ?_
  -- third sweep
  refine (Reaches.atR_left M (tC0 hM) _ _).trans ?_
  exact Reaches.atL_right M (tC1 hM) _ _

/-- `2^(2k+2) [C] 0 R → 2 [C] 1^(3k+3) R`: an even block run down to its last
    cell, with three ones past the gap for every two twos. -/
theorem even_loop (k : Nat) : ∀ (zl : Nat) (R : List (Fin 4)),
    ∃ zl', ReachesPos M (.running qC (Tape.atR (replicate (2 * k + 2) II ++ zeros zl) (O :: R)))
      (.running qC (Tape.atR (II :: zeros zl') (replicate (3 * k + 3) I ++ R))) := by
  induction k with
  | zero =>
    intro zl R
    have h := even_end hM (zeros zl) R (headD_zeros zl)
    rw [tail_zeros] at h
    exact ⟨zl - 1, h⟩
  | succ k ih =>
    intro zl R
    have h1 := even_step hM k (zeros zl) R (headD_zeros zl)
    rw [tail_zeros] at h1
    obtain ⟨zl', h2⟩ := ih (zl - 1) (I :: I :: I :: R)
    rw [replicate_append_cons, replicate_append_cons, replicate_append_cons] at h2
    exact ⟨zl', ReachesPos.after h1 h2⟩

/-! ## The two forms -/

omit hM in
/-- `[A] 1^n` between written blanks: the value `n`. -/
def cS (n zl zr : Nat) : Config 3 4 :=
  .running qA (Tape.atR (zeros zl) (replicate n I ++ zeros zr))

omit hM in
/-- `2^m [C] 0` between written blanks: the value `m + 1`. -/
def cR (m zl zr : Nat) : Config 3 4 :=
  .running qC (Tape.atR (replicate m II ++ zeros zl) (O :: zeros zr))

/-- `cS 1` halts, in four steps. -/
theorem S_one (zl zr : Nat) : Halts M (cS 1 zl zr) := by
  have hB : M.trans qB ((zeros zr).headD (blank 4)) = .step III .R qC := by
    rw [headD_zeros]; exact tB0 hM
  have hC : M.trans qC ((zeros zr).tail.headD (blank 4)) = .step I .L qC := by
    rw [tail_zeros, headD_zeros]; exact tC0 hM
  show Halts M (.running qA (Tape.atR (zeros zl) (I :: zeros zr)))
  refine ((Reaches.atR_right M (tA1 hM) _ _).trans
    ((Reaches.of_step (step_atR_any_right M _ (zeros zr) hB)).trans
      (Reaches.of_step (step_atR_any_left M _ (zeros zr).tail hC)))).halts_of ?_
  exact ⟨1, step_atL_halt M (tC3 hM) _ _⟩

/-- `cS (v+2) → cR (v+1)`: the input becomes a block of twos, one cell
    shorter. -/
theorem S_start (v zl zr : Nat) :
    ReachesPos M (cS (v + 2) zl zr) (cR (v + 1) (zl + 1) (zr - 1)) := by
  show ReachesPos M (.running qA (Tape.atR (zeros zl) (I :: I :: (replicate v I ++ zeros zr))))
    (.running qC (Tape.atR (II :: (replicate v II ++ O :: zeros zl)) (O :: zeros (zr - 1))))
  refine ReachesPos.of_step (step_atR_right M (tA1 hM) _ _) ?_
  refine (Reaches.atR_right M (tB1 hM) _ _).trans ?_
  have h := sweepC hM v (II :: O :: zeros zl) (zeros zr)
  rw [replicate_append_cons, atR_zeros] at h
  exact h

/-- `cR (2k+1) → cS (k+1)`: `T (2k+2) = k+1`. -/
theorem R_odd (k zl zr : Nat) :
    ∃ zl', ReachesPos M (cR (2 * k + 1) zl zr) (cS (k + 1) zl' zr) :=
  odd_loop hM k zl (zeros zr)

/-- `cR (2k+2) → cR (3k+4)`: `T (2k+3) = 3k+5`. -/
theorem R_even (k zl zr : Nat) :
    ∃ zl', ReachesPos M (cR (2 * k + 2) zl zr) (cR (3 * k + 4) zl' (zr - 1)) := by
  obtain ⟨zl', h⟩ := even_loop hM k zl (zeros zr)
  refine ⟨zl', h.trans ?_⟩
  have h2 := sweepC hM (3 * k + 3) (II :: zeros zl') (zeros zr)
  rw [replicate_append_cons, atR_zeros] at h2
  exact h2

/-! ## The simulation -/

omit hM in
/-- A value and the configurations that hold it. -/
inductive Rep : Nat → Config 3 4 → Prop
  | S (n zl zr : Nat) (h : 1 ≤ n) : Rep n (cS n zl zr)
  | R (m zl zr : Nat) (h : 1 ≤ m) : Rep (m + 1) (cR m zl zr)

omit hM in
theorem Rep.running {v : Nat} {c : Config 3 4} (h : Rep v c) : c.isHalted = false := by
  cases h <;> rfl

/-- A configuration that holds 1 halts. -/
theorem Rep.halts_one {v : Nat} {c : Config 3 4} (h : Rep v c) (hv : v = 1) :
    Halts M c := by
  cases h with
  | S _ zl zr _ => subst hv; exact S_one hM zl zr
  | R m zl zr h1 =>
    obtain rfl : m = 0 := by omega
    exact absurd h1 (by decide)

/-- From `cR m` the machine reaches a configuration that holds `T (m + 1)`. -/
theorem R_next (m zl zr : Nat) (h : 1 ≤ m) :
    ∃ c, ReachesPos M (cR m zl zr) c ∧ Rep (T (m + 1)) c := by
  by_cases ho : m % 2 = 1
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    obtain ⟨zl', h'⟩ := R_odd hM k zl zr
    refine ⟨_, h', ?_⟩
    have hT : T (2 * k + 1 + 1) = k + 1 := by unfold T; rw [if_pos (by omega)]; omega
    rw [hT]
    exact Rep.S _ _ _ (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 2 := ⟨m / 2 - 1, by omega⟩
    obtain ⟨zl', h'⟩ := R_even hM k zl zr
    refine ⟨_, h', ?_⟩
    have hT : T (2 * k + 2 + 1) = 3 * k + 4 + 1 := by unfold T; rw [if_neg (by omega)]; omega
    rw [hT]
    exact Rep.R _ _ _ (by omega)

/-- One step of `T` is a positive number of steps of the machine. -/
theorem rep_step (v : Nat) (c : Config 3 4) (h : Rep v c) (hv : v ≠ 1) :
    ∃ c', ReachesPos M c c' ∧ Rep (T v) c' := by
  cases h with
  | S _ zl zr h1 =>
    obtain ⟨u, rfl⟩ : ∃ u, v = u + 2 := ⟨v - 2, by omega⟩
    obtain ⟨c', hc', hr⟩ := R_next hM (u + 1) (zl + 1) (zr - 1) (by omega)
    exact ⟨c', (S_start hM u zl zr).trans hc'.reaches, hr⟩
  | R m zl zr h1 => exact R_next hM m zl zr h1

/-- The machine halts from a configuration that holds `v` exactly when the
    `T`-orbit of `v` reaches 1. -/
theorem halts_iff_of_rep (v : Nat) (c : Config 3 4) (h : Rep v c) :
    Halts M c ↔ ∃ k, iter T k v = 1 :=
  halts_iff_of_rounds M Rep (fun _ hc => hc.halts_one hM rfl)
    (fun _ _ hr hc => absurd (hr.running.symm.trans hc) Bool.false_ne_true)
    (rep_step hM) h

end Machine

/-! ## The start and the theorem -/

/-- The tape `1^n` with the head on its first cell. -/
theorem ofList_ones (n : Nat) :
    (.running qA (Tape.ofList (replicate (n + 1) I)) : Config 3 4) = cS (n + 1) 0 0 := by
  simp [cS, Tape.ofList, Tape.atR, List.replicate_succ]

/-- Started in `A` on the first cell of `1^n`, a machine with this table off
    `(B, 3)` halts exactly when the orbit of `n` under `T` reaches 1. -/
theorem halts_iff_of_agrees {M : TM 3 4} (hM : Agrees M) (n : Nat) (h : 1 ≤ n) :
    HaltsFrom M qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter T k n = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  show Halts M (.running qA (Tape.ofList (replicate (n + 1) I))) ↔ _
  rw [ofList_ones]
  exact halts_iff_of_rep hM _ _ (Rep.S _ 0 0 (by omega))

/-- The theorem below for every table that agrees with `machine` off the
    entry `(B, 3)`: that entry is free. -/
theorem halts_iff_collatz_of_agrees {M : TM 3 4} (hM : Agrees M) (n : Nat) (h : 1 ≤ n) :
    HaltsFrom M qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter collatz k n = 1 :=
  (halts_iff_of_agrees hM n h).trans (reaches_one_iff n h)

/-- **The halting problem of this machine on unary inputs is the `3x+1`
    problem.** Started in state `A` on the first cell of a block of `n ≥ 1`
    ones on a blank tape, it halts exactly when the `3x+1` orbit of `n`
    reaches 1. -/
theorem halts_iff_collatz (n : Nat) (h : 1 ≤ n) :
    HaltsFrom machine qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter collatz k n = 1 :=
  halts_iff_collatz_of_agrees agrees_machine n h

/-! ## Runs the kernel evaluates -/

/-- The run from `1^n` halts at step `s` and not before. -/
def haltsAtStep (n s : Nat) : Bool :=
  !(run machine (s - 1) (.running qA (Tape.ofList (replicate n I)))).isHalted &&
    (run machine s (.running qA (Tape.ofList (replicate n I)))).isHalted

/-- Steps to the halt, the halting step included, for `n = 1, …, 9`. -/
example : [(1, 4), (2, 10), (3, 115), (4, 25), (5, 104), (6, 143), (7, 1693), (8, 70),
    (9, 1929)].all (fun p => haltsAtStep p.1 p.2) = true := by
  decide +kernel

end Decidability.Collatz.M3N4
