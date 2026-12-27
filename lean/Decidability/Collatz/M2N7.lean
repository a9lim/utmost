import Decidability.Collatz.M5N3
import Decidability.Collatz.Ternary

/-!
# A two-state, seven-symbol machine whose halting problem is the `3x+1` problem

`5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB`

Posted by Madison (@madis_sins) on 2026-12-26 with no encoding and no proof.
`halts_iff_collatz` is the claim: started in state `A` on the first cell of a
block of `n ≥ 1` ones on a blank tape, the machine halts exactly when the
`3x+1` orbit of `n` reaches 1. `decidability/collatz-unary.md` has the
account by hand, and `decidability/collatz/lean-2x7.md` how the proof went
against it.

    A: 0 -> 5RB   1 -> 2RB   2 -> 6LA   3 -> 4LB   4 -> 0RA   5 -> halt   6 -> ---  (never read)
    B: 0 -> 1LA   1 -> 3RB   2 -> 0RA   3 -> 1LB   4 -> 1LA   5 -> 1RB    6 -> 5RB

Write `T v = v / 2` for even `v` and `(3 v + 1) / 2` for odd `v`. The machine
is unary and has one rest form, with the head in brackets:

- `cS v`: `[A] 1^v`, `A` on the first cell of a block of `v` ones and nothing
  else on the tape. The start is `cS n`.

From `cS v` with `v ≥ 2` it reaches `cS (T v)`, and from `cS 1` it halts.
Between two rest forms the ones are `1^a 4 1^p`: what is left of the block,
a separator, and what has crossed it.

## Pieces

- `sweepOut`, `sweepBack`: `B` runs right over ones and leaves threes, and
  runs left over threes and leaves ones.
- `bounce`: `[B] 1 1^a S → [B] · 1^a 4 1 S'`, the head one cell to the left of
  where it began. `S` begins with a separator, a 4 or a blank, on which `B`
  writes a one and turns; `A` makes the last three a 4, and `B` runs back.
  One cell has crossed the separator, and the separator is one cell further
  left. `Sep S` says that the first cell of `S` reads blank or is a 4; a
  blank past the end of the written tape and one written out are alike.

## Rules

Halving. `A` marks the first one of the block as 2, a bounce follows, and `B`
erases the mark: two cells off the block and one across.

- `halve_step`: `[A] 1 1^(j+2) S → 0 [A] 1^(j+1) 4 1 S'`;
- `halve_end`: `[A] 1 1 S → 0 0 [A] 1 S'`, where `A` finds the 4 after the
  erased mark and erases it too; together `halve`,
  `[A] 1^(2k+2) S → [A] 1^(k+1) S'`, which is `cS (2k+2) → cS (k+1)`;
- `halve_odd`: `[A] 1^(2r+1) S → [A] 2 1^(r+1) S'`. The last round has one
  cell before the separator: `A` marks it, `B` is on the separator at once
  and steps back onto the mark in `A`. Meeting its own mark is how the
  machine sees that the block was odd.

Tripling. An odd block `2r + 1` has come to `[A] 2 1^(r+1)` and becomes a
block of `3r + 2`. A 5 at the left end is used up for two cells across the
separator and laid again for one, so a one before the separator is three
after it: the count to three is the 5, there or not.

- `triple_start`: `0 [A] 2 1^(r+1) S → 5 [B] 5 1^r 4 1 S'`. `A` makes the mark
  a 6 and writes a 5 on the blank to its left, `B` makes the 6 a 5, and a
  bounce follows.
- `on5_step`: `[B] 5 1^(a+1) 4 R → [B] · 1^a 4 1 1 R`, one cell to the left.
  `B` makes the 5 a one, and two bounces follow.
- `on5_end`: `[B] 5 4 R → [A] 1 1 R`. With no one before the separator `B`
  makes the 5 and the 4 ones, and `A` is on the first cell of a block.
- `on_blank`: `0 [B] 0 1^a 4 R → [B] 5 1^a 4 1 R`, one cell to the left. `B`
  writes a one, `A` writes a 5 on the blank to its left, and a bounce
  follows.
- `triple_loop`: `on_blank` and a rule on a 5 in turn, to the end:
  `[B] 0 1^a 4 R → [A] 1^(3a+3) R` with blanks on the left.

So `cS 3 → cS 5` (`S_three`: the second 5 is met with the separator next to
it) and `cS (2j+5) → cS (3j+8)` (`S_odd`: each of the two 5s of
`triple_start` takes two cells across, and `triple_loop` does the rest).

## The halt

The halt is `(A, 5)`. From `cS 1` the block is one cell, and after
`triple_start` the first 5 is met with the separator next to it while the
second 5 is still on the tape: `on5_end` gives `5 [A] 1 1 1`, a block of
three with a 5 against its left end (`halts_one`). That 5 is never cleared
(`halts_stray`). The block of three becomes a block of five to the right of
it, the block of five is halved to `5 0 0 [A] 2 1 1 1`, and its tripling
comes to `5 [B] 0 4 1^5`. There `B` writes a one and steps left as in
`on_blank`, and the cell it steps onto is the 5 and not a blank. From the
start `1` this takes 86 steps. `halts_stray` holds with any list left of the
5: no rule in the chain asks anything of it.

From `cS v` with `v ≥ 2` no 5 is left behind: the first 5 has a one between
it and the separator.

## The entry `(A, 6)` is never read

`A` writes a 6 in `triple_start` and steps left onto a blank; the next
state to read the 6 is `B`. So everything below is proved for any table `M`
with `Agrees M`, which is the table of `machine` except perhaps at `(A, 6)`,
and `halts_iff_collatz_of_agrees` is the theorem for all of them. Twelve
instructions and the halt are read.

## The proof

The erased cells are zeros written on the tape, and in the tripling the
block grows left into cells that may be written zeros or may never have been
written, so `cS v zl zr` carries a count of written zeros on either side and
`Rep v c` says that `c` is `cS v zl zr` for some `zl` and `zr`. The step
lemmas for a cell that may lie past the written tape are those of `M7N2` and
`M5N3`. `rep_step` takes a form for `v ≠ 1` to a form for `T v`, and the
theorem is `Ternary.halts_iff_of_rounds`, then `M7N2.reaches_one_iff` for
`T` against the `3x+1` map itself.
-/

namespace Decidability.Collatz.M2N7

open Utmost
open List (replicate)
open Decidability.Collatz.M7N2 (ReachesPos step_atR_any_left step_atL_any_right T collatz
  reaches_one_iff)
open Decidability.Collatz.M5N3 (step_atL_any_left)
open Decidability.Collatz.Ternary (halts_iff_of_rounds)

/-- Standard-format TM (2, 7): `5RB2RB6LA4LB0RA------_1LA3RB0RA1LB1LA1RB5RB` -/
def machine : Utmost.TM 2 7 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨5, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨2, by omega⟩ .R ⟨1, by omega⟩
  | 0, 2 => .step ⟨6, by omega⟩ .L ⟨0, by omega⟩
  | 0, 3 => .step ⟨4, by omega⟩ .L ⟨1, by omega⟩
  | 0, 4 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 0, 5 => .halt
  | 0, 6 => .halt
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨3, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 1, 3 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 4 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 1, 5 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 6 => .step ⟨5, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-! ## Symbols, states and the table -/

/-- A blank cell. -/
abbrev O : Fin 7 := 0
/-- A one: a cell of the block. -/
abbrev I : Fin 7 := 1
/-- The mark `A` puts on the first one of a round. -/
abbrev s2 : Fin 7 := 2
/-- A one that `B` has passed on its way right. -/
abbrev s3 : Fin 7 := 3
/-- The separator. -/
abbrev s4 : Fin 7 := 4
/-- The counter of the tripling. -/
abbrev s5 : Fin 7 := 5
/-- The mark while the first 5 is laid. -/
abbrev s6 : Fin 7 := 6

abbrev qA : Fin 2 := 0
abbrev qB : Fin 2 := 1

/-- `M` has the table of `machine`, except perhaps at `(A, 6)`. -/
def Agrees (M : TM 2 7) : Prop :=
  ∀ (q : Fin 2) (s : Fin 7), q ≠ qA ∨ s ≠ s6 → M.trans q s = machine.trans q s

theorem agrees_machine : Agrees machine := fun _ _ _ => rfl

/-- The first cell of `S` is a separator: a blank, written out or not, or a 4. -/
def Sep (S : List (Fin 7)) : Prop := S.headD (blank 7) = O ∨ S.headD (blank 7) = s4

theorem headD_zeros (k : Nat) : (replicate k O).headD (blank 7) = O := by cases k <;> rfl

theorem tail_zeros (k : Nat) : (replicate k O).tail = replicate (k - 1) O := by cases k <;> rfl

theorem sep_zeros (k : Nat) : Sep (replicate k O) := Or.inl (headD_zeros k)

theorem sep_four (R : List (Fin 7)) : Sep (s4 :: R) := Or.inr rfl

/-- `[A] 1^v` between written blanks: the value `v`. -/
def cS (v zl zr : Nat) : Config 2 7 :=
  .running qA (Tape.atR (replicate zl O) (replicate v I ++ replicate zr O))

/-- A value and the configurations that hold it. -/
inductive Rep : Nat → Config 2 7 → Prop
  | mk (v zl zr : Nat) (h : 1 ≤ v) : Rep v (cS v zl zr)

section Machine

variable {M : TM 2 7} (hM : Agrees M)
include hM

theorem tA0 : M.trans qA O = .step s5 .R qB := hM qA O (Or.inr (by decide))
theorem tA1 : M.trans qA I = .step s2 .R qB := hM qA I (Or.inr (by decide))
theorem tA2 : M.trans qA s2 = .step s6 .L qA := hM qA s2 (Or.inr (by decide))
theorem tA3 : M.trans qA s3 = .step s4 .L qB := hM qA s3 (Or.inr (by decide))
theorem tA4 : M.trans qA s4 = .step O .R qA := hM qA s4 (Or.inr (by decide))
theorem tA5 : M.trans qA s5 = .halt := hM qA s5 (Or.inr (by decide))
theorem tB0 : M.trans qB O = .step I .L qA := hM qB O (Or.inl (by decide))
theorem tB1 : M.trans qB I = .step s3 .R qB := hM qB I (Or.inl (by decide))
theorem tB2 : M.trans qB s2 = .step O .R qA := hM qB s2 (Or.inl (by decide))
theorem tB3 : M.trans qB s3 = .step I .L qB := hM qB s3 (Or.inl (by decide))
theorem tB4 : M.trans qB s4 = .step I .L qA := hM qB s4 (Or.inl (by decide))
theorem tB5 : M.trans qB s5 = .step I .R qB := hM qB s5 (Or.inl (by decide))
theorem tB6 : M.trans qB s6 = .step s5 .R qB := hM qB s6 (Or.inl (by decide))

/-- On a separator `B` writes a one and steps left in `A`. -/
theorem sep_trans {S : List (Fin 7)} (hS : Sep S) :
    M.trans qB (S.headD (blank 7)) = .step I .L qA := by
  rcases hS with h | h <;> rw [h]
  · exact tB0 hM
  · exact tB4 hM

/-! ## The bounce -/

/-- `B` runs right over ones and leaves threes. -/
theorem sweepOut (k : Nat) (L R : List (Fin 7)) :
    Reaches M (.running qB (Tape.atR L (replicate k I ++ R)))
      (.running qB (Tape.atR (replicate k s3 ++ L) R)) := by
  have hl : M.loops .R qB I = true := by unfold TM.loops; rw [tB1 hM]; rfl
  have hw : M.write qB I = s3 := by unfold TM.write; rw [tB1 hM]
  have h := Reaches.sweepR M qB (replicate k I) (all_replicate_of hl k) L R
  rw [List.reverse_replicate, List.map_replicate, hw] at h
  exact h

/-- `B` runs left over threes and leaves ones. -/
theorem sweepBack (k : Nat) (L R : List (Fin 7)) :
    Reaches M (.running qB (Tape.atL (replicate k s3 ++ L) R))
      (.running qB (Tape.atL L (replicate k I ++ R))) := by
  have hl : M.loops .L qB s3 = true := by unfold TM.loops; rw [tB3 hM]; rfl
  have hw : M.write qB s3 = I := by unfold TM.write; rw [tB3 hM]
  have h := Reaches.sweepL M qB (replicate k s3) (all_replicate_of hl k) L R
  rw [List.reverse_replicate, List.map_replicate, hw] at h
  exact h

/-- The bounce: `[B] 1 1^a S → [B] _ 1^a 4 1 S'`, the head one cell to the left
    of where it began. `B` runs right, writes a one on the separator, `A`
    makes the last three a 4, and `B` runs back. One cell has crossed the
    separator, which is now one cell further left. -/
theorem bounce (a : Nat) (L S : List (Fin 7)) (hS : Sep S) :
    Reaches M (.running qB (Tape.atR L (replicate (a + 1) I ++ S)))
      (.running qB (Tape.atL L (replicate a I ++ s4 :: I :: S.tail))) := by
  refine (sweepOut hM (a + 1) L S).trans ?_
  refine (Reaches.of_step (step_atR_any_left M _ S (sep_trans hM hS))).trans ?_
  show Reaches M (.running qA (Tape.atL (s3 :: (replicate a s3 ++ L)) (I :: S.tail))) _
  refine (Reaches.atL_left M (tA3 hM) _ _).trans ?_
  exact sweepBack hM a L _

/-! ## Halving -/

/-- `[A] 1 1^(j+2) S → 0 [A] 1^(j+1) 4 1 S'`: one round. `A` marks the first
    one, the bounce takes one cell across the separator, `B` erases the mark. -/
theorem halve_step (j : Nat) (L S : List (Fin 7)) (hS : Sep S) :
    ReachesPos M (.running qA (Tape.atR L (I :: (replicate (j + 2) I ++ S))))
      (.running qA (Tape.atR (O :: L) (replicate (j + 1) I ++ s4 :: I :: S.tail))) := by
  refine ReachesPos.of_step (step_atR_right M (tA1 hM) _ _) ?_
  refine (bounce hM (j + 1) (s2 :: L) S hS).trans ?_
  exact Reaches.atL_right M (tB2 hM) _ _

/-- `[A] 1 1 S → 0 0 [A] 1 S'`: the last round of an even block. After the
    mark is erased `A` is on the 4 and erases it too. -/
theorem halve_end (L S : List (Fin 7)) (hS : Sep S) :
    ReachesPos M (.running qA (Tape.atR L (I :: I :: S)))
      (.running qA (Tape.atR (O :: O :: L) (I :: S.tail))) := by
  refine ReachesPos.of_step (step_atR_right M (tA1 hM) _ _) ?_
  refine (bounce hM 0 (s2 :: L) S hS).trans ?_
  refine (Reaches.atL_right M (tB2 hM) _ _).trans ?_
  exact Reaches.atR_right M (tA4 hM) _ _

/-- `[A] 1^(2k+2) S → 0^(k+2) [A] 1^(k+1) S'`: an even block is halved. -/
theorem halve (k : Nat) : ∀ L S : List (Fin 7), Sep S →
    ReachesPos M (.running qA (Tape.atR L (replicate (2 * k + 2) I ++ S)))
      (.running qA (Tape.atR (replicate (k + 2) O ++ L) (replicate (k + 1) I ++ S.tail))) := by
  induction k with
  | zero => intro L S hS; exact halve_end hM L S hS
  | succ k ih =>
    intro L S hS
    have h1 := halve_step hM (2 * k + 1) L S hS
    have h2 := (ih (O :: L) (s4 :: I :: S.tail) (sep_four _)).reaches
    rw [replicate_append_cons] at h2
    have e2 : replicate (k + 1) I ++ (s4 :: I :: S.tail).tail =
        replicate (k + 1 + 1) I ++ S.tail := by
      show replicate (k + 1) I ++ I :: S.tail = _
      rw [replicate_append_cons]; rfl
    rw [e2] at h2
    exact h1.trans h2

/-- `[A] 1^(2r+1) S → 0^r [A] 2 1^(r+1) S'`: an odd block. After `r` rounds
    one cell is left before the separator; `A` marks it, `B` is on the
    separator at once and steps back onto the mark in `A`. -/
theorem halve_odd (r : Nat) : ∀ L S : List (Fin 7), Sep S →
    ReachesPos M (.running qA (Tape.atR L (replicate (2 * r + 1) I ++ S)))
      (.running qA (Tape.atL (s2 :: (replicate r O ++ L)) (replicate (r + 1) I ++ S.tail))) := by
  induction r with
  | zero =>
    intro L S hS
    refine ReachesPos.of_step (step_atR_right M (tA1 hM) _ _) ?_
    exact Reaches.of_step (step_atR_any_left M _ S (sep_trans hM hS))
  | succ r ih =>
    intro L S hS
    have h1 := halve_step hM (2 * r) L S hS
    have h2 := (ih (O :: L) (s4 :: I :: S.tail) (sep_four _)).reaches
    rw [replicate_append_cons] at h2
    have e2 : replicate (r + 1) I ++ (s4 :: I :: S.tail).tail =
        replicate (r + 1 + 1) I ++ S.tail := by
      show replicate (r + 1) I ++ I :: S.tail = _
      rw [replicate_append_cons]; rfl
    rw [e2] at h2
    exact h1.trans h2

/-! ## Tripling -/

/-- `0 [A] 2 1^(r+1) S → 5 [B] 5 1^r 4 1 S'`. `A` makes the mark a 6 and
    steps left, writes a 5 on the blank there and steps right, `B` makes the
    6 a 5, and a bounce follows. -/
theorem triple_start (r : Nat) (Lz S : List (Fin 7)) (hL : Lz.headD (blank 7) = O)
    (hS : Sep S) :
    Reaches M (.running qA (Tape.atL (s2 :: Lz) (replicate (r + 1) I ++ S)))
      (.running qB (Tape.atL (s5 :: s5 :: Lz.tail) (replicate r I ++ s4 :: I :: S.tail))) := by
  have hA : M.trans qA (Lz.headD (blank 7)) = .step s5 .R qB := by rw [hL]; exact tA0 hM
  refine (Reaches.atL_left M (tA2 hM) _ _).trans ?_
  refine (Reaches.of_step (step_atL_any_right M Lz _ hA)).trans ?_
  refine (Reaches.atR_right M (tB6 hM) _ _).trans ?_
  exact bounce hM r _ S hS

/-- On a 5 with ones before the separator:
    `[B] 5 1^(a+1) 4 R → [B] _ 1^a 4 1 1 R`, one cell to the left. `B` makes
    the 5 a one, and two bounces follow, the second from the new one. -/
theorem on5_step (a : Nat) (Lc R : List (Fin 7)) :
    Reaches M (.running qB (Tape.atL (s5 :: Lc) (replicate (a + 1) I ++ s4 :: R)))
      (.running qB (Tape.atL Lc (replicate a I ++ s4 :: I :: I :: R))) := by
  refine (Reaches.atL_right M (tB5 hM) _ _).trans ?_
  refine (bounce hM a (I :: Lc) (s4 :: R) (sep_four _)).trans ?_
  exact bounce hM a Lc (s4 :: I :: R) (sep_four _)

/-- On a 5 with the separator next to it: `[B] 5 4 R → [A] 1 1 R`. -/
theorem on5_end (Lc R : List (Fin 7)) :
    Reaches M (.running qB (Tape.atL (s5 :: Lc) (s4 :: R)))
      (.running qA (Tape.atR Lc (I :: I :: R))) := by
  refine (Reaches.atL_right M (tB5 hM) _ _).trans ?_
  exact Reaches.atR_left M (tB4 hM) _ _

/-- On a blank with a blank to its left: `0 [B] 0 1^a 4 R → [B] 5 1^a 4 1 R`,
    one cell to the left. `B` writes a one and steps left, `A` writes a 5 on
    the blank there and steps right, and a bounce follows. -/
theorem on_blank (a : Nat) (Lc R : List (Fin 7)) (h0 : Lc.headD (blank 7) = O)
    (h1 : Lc.tail.headD (blank 7) = O) :
    Reaches M (.running qB (Tape.atL Lc (replicate a I ++ s4 :: R)))
      (.running qB (Tape.atL (s5 :: Lc.tail.tail) (replicate a I ++ s4 :: I :: R))) := by
  have hB : M.trans qB (Lc.headD (blank 7)) = .step I .L qA := by rw [h0]; exact tB0 hM
  have hA : M.trans qA (Lc.tail.headD (blank 7)) = .step s5 .R qB := by rw [h1]; exact tA0 hM
  refine (Reaches.of_step (step_atL_any_left M Lc _ hB)).trans ?_
  refine (Reaches.of_step (step_atL_any_right M Lc.tail _ hA)).trans ?_
  exact bounce hM a _ (s4 :: R) (sep_four _)

/-- The two rules in turn, to the end: with blanks on the left,
    `[B] 0 1^a 4 R → [A] 1^(3a+3) R`, the block `2a + 2` cells further left. -/
theorem triple_loop (a : Nat) : ∀ (k : Nat) (R : List (Fin 7)),
    Reaches M (.running qB (Tape.atL (replicate k O) (replicate a I ++ s4 :: R)))
      (.running qA (Tape.atR (replicate (k - 2 * a - 2) O) (replicate (3 * a + 3) I ++ R))) := by
  induction a with
  | zero =>
    intro k R
    have h1 := on_blank hM 0 (replicate k O) R (headD_zeros k)
      (by rw [tail_zeros]; exact headD_zeros _)
    rw [tail_zeros, tail_zeros] at h1
    have h2 := on5_end hM (replicate (k - 1 - 1) O) (I :: R)
    have e : k - 2 * 0 - 2 = k - 1 - 1 := by omega
    rw [e]
    exact h1.trans h2
  | succ a ih =>
    intro k R
    have h1 := on_blank hM (a + 1) (replicate k O) R (headD_zeros k)
      (by rw [tail_zeros]; exact headD_zeros _)
    rw [tail_zeros, tail_zeros] at h1
    have h2 := on5_step hM a (replicate (k - 1 - 1) O) (I :: R)
    have h3 := ih (k - 1 - 1) (I :: I :: I :: R)
    rw [replicate_append_cons, replicate_append_cons, replicate_append_cons] at h3
    have e : k - 2 * (a + 1) - 2 = k - 1 - 1 - 2 * a - 2 := by omega
    rw [e]
    exact h1.trans (h2.trans h3)

/-! ## The form `cS` and one step of `T` -/

/-- `cS (2k+2) → cS (k+1)`. -/
theorem S_even (k zl zr : Nat) :
    ReachesPos M (cS (2 * k + 2) zl zr) (cS (k + 1) (k + 2 + zl) (zr - 1)) := by
  have h := halve hM k (replicate zl O) (replicate zr O) (sep_zeros zr)
  rw [tail_zeros, List.replicate_append_replicate] at h
  exact h

/-- `cS 3 → cS 5`: both 5s are used up on the way, the second with the
    separator next to it. -/
theorem S_three (zl zr : Nat) : ReachesPos M (cS 3 zl zr) (cS 5 zl (zr - 1 - 1)) := by
  have h1 := halve_odd hM 1 (replicate zl O) (replicate zr O) (sep_zeros zr)
  rw [tail_zeros] at h1
  have h2 := triple_start hM 1 (O :: replicate zl O) (replicate (zr - 1) O) rfl (sep_zeros _)
  rw [tail_zeros] at h2
  have h3 := on5_step hM 0 (s5 :: replicate zl O) (I :: replicate (zr - 1 - 1) O)
  have h4 := on5_end hM (replicate zl O) (I :: I :: I :: replicate (zr - 1 - 1) O)
  exact h1.trans (h2.trans (h3.trans h4))

/-- `cS (2j+5) → cS (3j+8)`: the two 5s take two cells each across, and the
    two rules do the rest. -/
theorem S_odd (j zl zr : Nat) :
    ReachesPos M (cS (2 * j + 5) zl zr) (cS (3 * j + 8) (zl - j - 1) (zr - 1 - 1)) := by
  have h1 := halve_odd hM (j + 2) (replicate zl O) (replicate zr O) (sep_zeros zr)
  rw [tail_zeros, List.replicate_append_replicate] at h1
  have h2 := triple_start hM (j + 2) (replicate (j + 2 + zl) O) (replicate (zr - 1) O)
    (headD_zeros _) (sep_zeros _)
  rw [tail_zeros, tail_zeros] at h2
  have h3 := on5_step hM (j + 1) (s5 :: replicate (j + 2 + zl - 1) O)
    (I :: replicate (zr - 1 - 1) O)
  have h4 := on5_step hM j (replicate (j + 2 + zl - 1) O)
    (I :: I :: I :: replicate (zr - 1 - 1) O)
  have h5 := triple_loop hM j (j + 2 + zl - 1) (I :: I :: I :: I :: I :: replicate (zr - 1 - 1) O)
  rw [replicate_append_cons, replicate_append_cons, replicate_append_cons,
    replicate_append_cons, replicate_append_cons] at h5
  have e : j + 2 + zl - 1 - 2 * j - 2 = zl - j - 1 := by omega
  rw [e] at h5
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-! ## The halt -/

/-- A block of three with a 5 against its left end halts. The 5 is not
    cleared: the block becomes a block of five to the right of it, and when
    that block triples and grows to the left, `A` steps onto the 5. -/
theorem halts_stray (L : List (Fin 7)) (zr : Nat) :
    Halts M (.running qA (Tape.atR (s5 :: L) (I :: I :: I :: replicate zr O))) := by
  have h1 := halve_odd hM 1 (s5 :: L) (replicate zr O) (sep_zeros zr)
  rw [tail_zeros] at h1
  have h2 := triple_start hM 1 (O :: s5 :: L) (replicate (zr - 1) O) rfl (sep_zeros _)
  rw [tail_zeros] at h2
  have h3 := on5_step hM 0 (s5 :: s5 :: L) (I :: replicate (zr - 1 - 1) O)
  have h4 := on5_end hM (s5 :: L) (I :: I :: I :: replicate (zr - 1 - 1) O)
  have h5 := halve_odd hM 2 (s5 :: L) (replicate (zr - 1 - 1) O) (sep_zeros _)
  rw [tail_zeros] at h5
  have h6 := triple_start hM 2 (O :: O :: s5 :: L) (replicate (zr - 1 - 1 - 1) O) rfl
    (sep_zeros _)
  rw [tail_zeros] at h6
  have h7 := on5_step hM 1 (s5 :: O :: s5 :: L) (I :: replicate (zr - 1 - 1 - 1 - 1) O)
  have h8 := on5_step hM 0 (O :: s5 :: L) (I :: I :: I :: replicate (zr - 1 - 1 - 1 - 1) O)
  have h9 := Reaches.atL_left M (tB0 hM) (s5 :: L)
    (s4 :: I :: I :: I :: I :: I :: replicate (zr - 1 - 1 - 1 - 1) O)
  refine (h1.reaches.trans (h2.trans (h3.trans (h4.trans (h5.reaches.trans
    (h6.trans (h7.trans (h8.trans h9)))))))).halts_of ?_
  exact ⟨1, step_atL_halt M (tA5 hM) _ _⟩

/-- `cS 1` halts. The first 5 is used with the separator next to it while
    the second is still there, and that one is left against a block of three. -/
theorem halts_one (zl zr : Nat) : Halts M (cS 1 zl zr) := by
  have h1 := halve_odd hM 0 (replicate zl O) (replicate zr O) (sep_zeros zr)
  rw [tail_zeros] at h1
  have h2 := triple_start hM 0 (replicate zl O) (replicate (zr - 1) O) (headD_zeros zl)
    (sep_zeros _)
  rw [tail_zeros, tail_zeros] at h2
  have h3 := on5_end hM (s5 :: replicate (zl - 1) O) (I :: replicate (zr - 1 - 1) O)
  exact (h1.reaches.trans (h2.trans h3)).halts_of (halts_stray hM _ _)

/-! ## The simulation -/

/-- One step of `T` is a positive number of steps of the machine. -/
theorem rep_step (v : Nat) (c : Config 2 7) (h : Rep v c) (hv : v ≠ 1) :
    ∃ c', ReachesPos M c c' ∧ Rep (T v) c' := by
  cases h with
  | mk zl zr h1 =>
    by_cases he : v % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, v = 2 * k + 2 := ⟨v / 2 - 1, by omega⟩
      refine ⟨_, S_even hM k zl zr, ?_⟩
      have hT : T (2 * k + 2) = k + 1 := by unfold T; rw [if_pos (by omega)]; omega
      rw [hT]
      exact Rep.mk _ _ _ (by omega)
    · by_cases h3 : v = 3
      · subst h3
        exact ⟨_, S_three hM zl zr, Rep.mk 5 _ _ (by decide)⟩
      · obtain ⟨j, rfl⟩ : ∃ j, v = 2 * j + 5 := ⟨(v - 5) / 2, by omega⟩
        refine ⟨_, S_odd hM j zl zr, ?_⟩
        have hT : T (2 * j + 5) = 3 * j + 8 := by unfold T; rw [if_neg (by omega)]; omega
        rw [hT]
        exact Rep.mk _ _ _ (by omega)

/-- The machine halts from a configuration that holds `v` exactly when the
    `T`-orbit of `v` reaches 1. -/
theorem halts_iff_of_rep (v : Nat) (c : Config 2 7) (h : Rep v c) :
    Halts M c ↔ ∃ k, iter T k v = 1 := by
  refine halts_iff_of_rounds M Rep ?_ ?_ (rep_step hM) h
  · intro c hc
    cases hc with
    | mk zl zr _ => exact halts_one hM zl zr
  · intro v c hc hh
    cases hc with
    | mk zl zr _ => exact absurd hh Bool.false_ne_true

end Machine

/-! ## The start and the theorem -/

/-- The tape `1^n` with the head on its first cell. -/
theorem ofList_ones (n : Nat) :
    (.running qA (Tape.ofList (replicate (n + 1) I)) : Config 2 7) = cS (n + 1) 0 0 := by
  simp [cS, Tape.ofList, Tape.atR, List.replicate_succ]

/-- Started in `A` on the first cell of `1^n`, a machine with this table off
    `(A, 6)` halts exactly when the `3x+1` orbit of `n` reaches 1: that entry
    is free. -/
theorem halts_iff_collatz_of_agrees {M : TM 2 7} (hM : Agrees M) (n : Nat) (h : 1 ≤ n) :
    HaltsFrom M qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter collatz k n = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  show Halts M (.running qA (Tape.ofList (replicate (n + 1) I))) ↔ _
  rw [ofList_ones]
  exact (halts_iff_of_rep hM _ _ (Rep.mk _ 0 0 (by omega))).trans (reaches_one_iff _ h)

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
example : [(1, 86), (2, 92), (3, 233), (4, 107), (5, 207), (6, 261), (7, 1888), (8, 152),
    (9, 2151)].all (fun p => haltsAtStep p.1 p.2) = true := by
  decide +kernel

/-- The stray 5, from the start `1`: after 10 steps the tape is `5 [A] 1 1 1`,
    after 36 it is `5 [A] 1^5`, after 84 it is `5 [B] 0 4 1^5`, and the
    machine halts on that 5 at step 86. -/
example :
    let c : Config 2 7 := .running qA (Tape.ofList [I])
    run machine 10 c = .running qA ⟨[s5], I, [I, I]⟩ ∧
    run machine 36 c = .running qA ⟨[s5], I, [I, I, I, I]⟩ ∧
    run machine 84 c = .running qB ⟨[s5], O, [s4, I, I, I, I, I]⟩ ∧
    run machine 86 c = .halted ⟨[], s5, [I, s4, I, I, I, I, I]⟩ := by
  decide +kernel

end Decidability.Collatz.M2N7
