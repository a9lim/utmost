import Decidability.Collatz.Ternary

/-!
# A four-state, three-symbol machine whose halting problem is the `3x+1` problem

`1LD0RB0RZ_2RC1RC0RB_2LA0RC1LC_1LA1LB1RB`

Posted by Madison (@madis_sins) on 2026-12-26 with no encoding and no proof.
`halts_iff_collatz` is the claim: started in state `A` on the first cell of a
block of `n ≥ 1` ones on a blank tape, the machine halts exactly when the
`3x+1` orbit of `n` reaches 1. `decidability/collatz-unary.md` has the
account, and `decidability/collatz/lean-4x3.md` the notes of this proof.

Write `T v = v / 2` for even `v` and `(3 v + 1) / 2` for odd `v`. Symbol `0`
is the blank (`O`), `1` a one (`I`) and `2` a mark (`Mk`). The machine holds
a value `v ≥ 2` as `z = v - 2` erased cells between a lone one and the head.
There are two forms (the head in brackets):

- `cS n`: `[A] 1^n`, the start;
- `cQ z`: `1 0^z [C] 0`, the value `z + 2`.

From `cS n` with `n ≥ 2` the machine erases its way to `cQ (n - 2)`, and from
there it passes through a `cQ` for every later value of the `T`-orbit of `n`,
down to 2. It halts on `(A, 2)` only: inside the round from the value 2, and
in the four steps from `cS 1`. So no configuration of the run holds the value
1 after 2, and `Rep` relates 1 to the halted configurations.

## Pieces

`C` erases a run of ones to the right (`sweepC`). `A` and `D` write ones over
a run of erased cells from the right, taking turns (`fill`, `fill_odd`), so
the state that arrives at the left end of the run is its parity: this is
where the machine reads the parity of `z`.

## Rules

Between two forms `cQ` the tape is `1^a 2 1^r`, the mark between a left block
that shrinks and a right block that grows.

- `turn_even`, `turn_odd`: from `1 0^z [C] 0` the mark is written and the
  erased cells are filled: `[A] 1 1^z 2` for even `z`, `[B] 0 1^(z+1) 2` for
  odd `z`;
- `halve_step`: `[A] 1 1^(2i+2) 2 R → 0 [A] 1 1^(2i) 2 1 R`, two ones of the
  left block for one of the right block; `halve` is the loop;
- `halve_end`: `[A] 1 2 1 1^r → 0 0 1 0^r [C]`, a form `cQ` again;
- `halve_halt`: `[A] 1 2` on blanks halts, which is the round from 2;
- `triple_step`: `0 [B] 0 1^(2i+4) 2 R → [B] 0 1^(2i+2) 2 1 1 1 R`, one cell
  to the left, in three sweeps: two ones of the left block for three of the
  right block; `triple` is the loop;
- `triple_end`: `[B] 0 1 1 2 1^r → 1 0^(r+3) [C]`, a form `cQ` again;
- `start_big`: `[A] 1 1 1^k → 0 1 0^k [C]`; `start_one`: `[A] 1` halts.

Together: `cQ 0` halts (`Q_zero`), `cQ (2j+2)` goes to `cQ j` (`Q_even`) and
`cQ (2j+1)` to `cQ (3j+3)` (`Q_odd`). On the values `z + 2` that is `T`.

A cell that reads blank is a written zero or lies past the end of the
written tape. The step lemmas of `M7N2.lean` treat both alike, and the forms
carry a count of written zeros on either side (`zl`, `zr`); `Rep` holds for
every count. The `z` erased cells that are the number are all written zeros.

The theorem is `Ternary.halts_iff_of_rounds` for `T` against the machine, then
`M7N2.reaches_one_iff` for `T` against the `3x+1` map itself.
-/

namespace Decidability.Collatz.M4N3

open Utmost
open List (replicate)
open Decidability.Collatz.M7N2 (T collatz ReachesPos reaches_one_iff step_atR_any_left
  step_atR_any_right step_atL_any_right)
open Decidability.Collatz.Ternary (halts_iff_of_rounds)

/-- Standard-format TM (4, 3): `1LD0RB---_2RC1RC0RB_2LA0RC1LC_1LA1LB1RB` -/
def machine : Utmost.TM 4 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 0, 2 => .halt
  | 1, 0 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 2 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 2, 2 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 2 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-! ## Symbols, states and the table -/

/-- A blank cell. -/
abbrev O : Fin 3 := 0
/-- A one. -/
abbrev I : Fin 3 := 1
/-- The mark between the two blocks. -/
abbrev Mk : Fin 3 := 2

abbrev qA : Fin 4 := 0
abbrev qB : Fin 4 := 1
abbrev qC : Fin 4 := 2
abbrev qD : Fin 4 := 3

theorem tA0 : machine.trans qA O = .step I .L qD := rfl
theorem tA1 : machine.trans qA I = .step O .R qB := rfl
theorem tA2 : machine.trans qA Mk = .halt := rfl
theorem tB0 : machine.trans qB O = .step Mk .R qC := rfl
theorem tB1 : machine.trans qB I = .step I .R qC := rfl
theorem tB2 : machine.trans qB Mk = .step O .R qB := rfl
theorem tC0 : machine.trans qC O = .step Mk .L qA := rfl
theorem tC1 : machine.trans qC I = .step O .R qC := rfl
theorem tC2 : machine.trans qC Mk = .step I .L qC := rfl
theorem tD0 : machine.trans qD O = .step I .L qA := rfl
theorem tD1 : machine.trans qD I = .step I .L qB := rfl
theorem tD2 : machine.trans qD Mk = .step I .R qB := rfl

theorem headD_zeros (k : Nat) : (replicate k O).headD (blank 3) = O := by cases k <;> rfl

theorem tail_zeros (k : Nat) : (replicate k O).tail = replicate (k - 1) O := by cases k <;> rfl

/-! ## The sweep and the fill -/

/-- `C` erases a run of ones. -/
theorem sweepC (k : Nat) (L R : List (Fin 3)) :
    Reaches machine (.running qC (Tape.atR L (replicate k I ++ R)))
      (.running qC (Tape.atR (replicate k O ++ L) R)) := by
  have h := Reaches.sweepR machine qC (replicate k I) (all_replicate_of (by rfl) k) L R
  rw [List.reverse_replicate, List.map_replicate] at h
  exact h

/-- `A` and `D` fill an even run of erased cells from the right, and `A`
    arrives. -/
theorem fill (j : Nat) (L : List (Fin 3)) : ∀ R : List (Fin 3),
    Reaches machine (.running qA (Tape.atL (replicate (2 * j) O ++ L) R))
      (.running qA (Tape.atL L (replicate (2 * j) I ++ R))) := by
  induction j with
  | zero => intro R; exact Reaches.refl _ _
  | succ j ih =>
    intro R
    show Reaches machine (.running qA (Tape.atL (O :: O :: (replicate (2 * j) O ++ L)) R)) _
    refine (Reaches.atL_left machine tA0 _ _).trans ?_
    refine (Reaches.atL_left machine tD0 _ _).trans ?_
    have h := ih (I :: I :: R)
    rw [replicate_append_cons, replicate_append_cons] at h
    exact h

/-- On an odd run it is `D` that arrives. -/
theorem fill_odd (j : Nat) (L R : List (Fin 3)) :
    Reaches machine (.running qA (Tape.atL (replicate (2 * j + 1) O ++ L) R))
      (.running qD (Tape.atL L (replicate (2 * j + 1) I ++ R))) := by
  have e : replicate (2 * j + 1) O ++ L = replicate (2 * j) O ++ O :: L := by
    rw [replicate_append_cons]; rfl
  rw [e]
  refine (fill j (O :: L) R).trans ?_
  exact Reaches.atL_left machine tA0 _ _

/-! ## The rules -/

/-- `1 0^(2j) [C] 0 → [A] 1 1^(2j) 2`: the mark is written, the erased cells
    are filled, and `A` is on the lone one. -/
theorem turn_even (j : Nat) (L S : List (Fin 3)) (hS : S.headD (blank 3) = O) :
    ReachesPos machine (.running qC (Tape.atR (replicate (2 * j) O ++ I :: L) S))
      (.running qA (Tape.atR L (I :: (replicate (2 * j) I ++ Mk :: S.tail)))) := by
  have hC : machine.trans qC (S.headD (blank 3)) = .step Mk .L qA := by rw [hS]; rfl
  refine ReachesPos.of_step (step_atR_any_left machine _ S hC) ?_
  exact fill j _ _

/-- `1 0^(2j+1) [C] 0 → [B] 1^(2j+2) 2`: on an odd run `D` is on the lone one
    and steps off it, and `B` is on the cell to its left. -/
theorem turn_odd (j : Nat) (L S : List (Fin 3)) (hS : S.headD (blank 3) = O) :
    ReachesPos machine (.running qC (Tape.atR (replicate (2 * j + 1) O ++ I :: L) S))
      (.running qB (Tape.atL L (replicate (2 * j + 2) I ++ Mk :: S.tail))) := by
  have hC : machine.trans qC (S.headD (blank 3)) = .step Mk .L qA := by rw [hS]; rfl
  refine ReachesPos.of_step (step_atR_any_left machine _ S hC) ?_
  refine (fill_odd j _ _).trans ?_
  exact Reaches.atL_left machine tD1 _ _

/-- `[A] 1 1^(2i+2) 2 R → 0 [A] 1 1^(2i) 2 1 R`: one round of the halving. -/
theorem halve_step (i : Nat) (L R : List (Fin 3)) :
    ReachesPos machine (.running qA (Tape.atR L (I :: (replicate (2 * i + 2) I ++ Mk :: R))))
      (.running qA (Tape.atR (O :: L) (I :: (replicate (2 * i) I ++ Mk :: I :: R)))) := by
  -- `A` erases the first one, `B` keeps the next, `C` erases the rest
  refine ReachesPos.of_step (step_atR_right machine tA1 _ _) ?_
  show Reaches machine
    (.running qB (Tape.atR (O :: L) (I :: (replicate (2 * i + 1) I ++ Mk :: R)))) _
  refine (Reaches.atR_right machine tB1 _ _).trans ?_
  refine (sweepC _ _ _).trans ?_
  -- the mark moves one cell left
  refine (Reaches.atR_left machine tC2 _ _).trans ?_
  show Reaches machine
    (.running qC (Tape.atL (O :: (replicate (2 * i) O ++ I :: O :: L)) (I :: R))) _
  refine (Reaches.atL_left machine tC0 _ _).trans ?_
  exact fill i _ _

/-- The halving run to its end: `2i` ones of the left block become `i` of the
    right block. -/
theorem halve (i : Nat) : ∀ (L R : List (Fin 3)),
    Reaches machine (.running qA (Tape.atR L (I :: (replicate (2 * i) I ++ Mk :: R))))
      (.running qA (Tape.atR (replicate i O ++ L) (I :: Mk :: (replicate i I ++ R)))) := by
  induction i with
  | zero => intro L R; exact Reaches.refl _ _
  | succ i ih =>
    intro L R
    have h1 := (halve_step i L R).reaches
    have h2 := ih (O :: L) (I :: R)
    rw [replicate_append_cons, replicate_append_cons] at h2
    exact h1.trans h2

/-- `[A] 1 2 1 1^r S → 0 0 1 0^r [C] S`: with the left block used up, `A`
    erases its one, `B` erases the mark and keeps the next one, and `C` erases
    the rest of the right block. -/
theorem halve_end (r : Nat) (L S : List (Fin 3)) :
    ReachesPos machine (.running qA (Tape.atR L (I :: Mk :: I :: (replicate r I ++ S))))
      (.running qC (Tape.atR (replicate r O ++ I :: O :: O :: L) S)) := by
  refine ReachesPos.of_step (step_atR_right machine tA1 _ _) ?_
  refine (Reaches.atR_right machine tB2 _ _).trans ?_
  refine (Reaches.atR_right machine tB1 _ _).trans ?_
  exact sweepC _ _ _

/-- `[A] 1 2` on blanks halts: `B` finds no one to keep, writes a mark, `C`
    writes another and steps back onto the first, and `A` on a mark halts. -/
theorem halve_halt (L S : List (Fin 3)) (hS : S.headD (blank 3) = O)
    (hS' : S.tail.headD (blank 3) = O) :
    ∃ c, ReachesPos machine (.running qA (Tape.atR L (I :: Mk :: S))) c ∧ c.isHalted = true := by
  have hB : machine.trans qB (S.headD (blank 3)) = .step Mk .R qC := by rw [hS]; rfl
  have hC : machine.trans qC (S.tail.headD (blank 3)) = .step Mk .L qA := by rw [hS']; rfl
  refine ⟨_, ?_, step_atL_halt machine tA2 (O :: O :: L) (Mk :: S.tail.tail)⟩
  refine ReachesPos.of_step (step_atR_right machine tA1 _ _) ?_
  refine (Reaches.atR_right machine tB2 _ _).trans ?_
  refine (Reaches.of_step (step_atR_any_right machine _ S hB)).trans ?_
  refine (Reaches.of_step (step_atR_any_left machine _ S.tail hC)).trans ?_
  exact Reaches.of_step rfl

/-- `0 [B] 0 1^(2i+4) 2 R → [B] 0 1^(2i+2) 2 1 1 1 R`, one cell to the left:
    two ones of the left block for three of the right block, in three sweeps.
    `Lc` is the tape from the head's cell leftward, and its first cell reads
    blank. -/
theorem triple_step (i : Nat) (Lc R : List (Fin 3)) (hL : Lc.headD (blank 3) = O) :
    ReachesPos machine (.running qB (Tape.atL Lc (replicate (2 * i + 4) I ++ Mk :: R)))
      (.running qB (Tape.atL Lc.tail (replicate (2 * i + 2) I ++ Mk :: I :: I :: I :: R))) := by
  have hB : machine.trans qB (Lc.headD (blank 3)) = .step Mk .R qC := by rw [hL]; rfl
  -- first sweep: `B` writes a mark on its blank and `C` erases the whole block
  refine ReachesPos.of_step (step_atL_any_right machine Lc _ hB) ?_
  refine (sweepC _ _ _).trans ?_
  refine (Reaches.atR_left machine tC2 _ _).trans ?_
  show Reaches machine
    (.running qC (Tape.atL (O :: (replicate (2 * (i + 1) + 1) O ++ Mk :: Lc.tail)) (I :: R))) _
  refine (Reaches.atL_left machine tC0 _ _).trans ?_
  refine (fill_odd (i + 1) _ _).trans ?_
  -- `D` is on the left mark, makes it a one and turns right
  refine (Reaches.atL_right machine tD2 _ _).trans ?_
  -- second sweep: `B` keeps the first one, `C` erases the others
  show Reaches machine
    (.running qB (Tape.atR (I :: Lc.tail) (I :: (replicate (2 * i + 2) I ++ Mk :: I :: R)))) _
  refine (Reaches.atR_right machine tB1 _ _).trans ?_
  refine (sweepC _ _ _).trans ?_
  refine (Reaches.atR_left machine tC2 _ _).trans ?_
  show Reaches machine
    (.running qC (Tape.atL (O :: (replicate (2 * i + 1) O ++ I :: I :: Lc.tail)) (I :: I :: R))) _
  refine (Reaches.atL_left machine tC0 _ _).trans ?_
  refine (fill_odd i _ _).trans ?_
  -- `D` is on the kept one and steps left onto the one that was the mark
  refine (Reaches.atL_left machine tD1 _ _).trans ?_
  -- third sweep: `B` keeps that one, `C` erases the kept one and the others
  refine (Reaches.atL_right machine tB1 _ _).trans ?_
  show Reaches machine
    (.running qC (Tape.atR (I :: Lc.tail) (replicate (2 * i + 2) I ++ Mk :: I :: I :: R))) _
  refine (sweepC _ _ _).trans ?_
  refine (Reaches.atR_left machine tC2 _ _).trans ?_
  show Reaches machine
    (.running qC (Tape.atL (O :: (replicate (2 * i + 1) O ++ I :: Lc.tail)) (I :: I :: I :: R))) _
  refine (Reaches.atL_left machine tC0 _ _).trans ?_
  refine (fill_odd i _ _).trans ?_
  -- `D` is on the one that was the mark and steps left onto a blank
  exact Reaches.atL_left machine tD1 _ _

/-- The tripling run to its last round: `2i` ones of the left block become
    `3i` of the right block, `i` cells further left. -/
theorem triple (i : Nat) : ∀ (zl : Nat) (R : List (Fin 3)),
    Reaches machine (.running qB (Tape.atL (replicate zl O) (replicate (2 * i + 2) I ++ Mk :: R)))
      (.running qB
        (Tape.atL (replicate (zl - i) O) (I :: I :: Mk :: (replicate (3 * i) I ++ R)))) := by
  induction i with
  | zero => intro zl R; exact Reaches.refl _ _
  | succ i ih =>
    intro zl R
    have h1 := (triple_step i (replicate zl O) R (headD_zeros zl)).reaches
    rw [tail_zeros] at h1
    have h2 := ih (zl - 1) (I :: I :: I :: R)
    have e1 : zl - 1 - i = zl - (i + 1) := by omega
    rw [replicate_append_cons, replicate_append_cons, replicate_append_cons, e1] at h2
    exact h1.trans h2

/-- `[B] 0 1 1 2 1^r S → 1 0^(r+3) [C] S`: the last round. The first sweep is
    as before; in the second `C` is on the mark at once, makes it a one, steps
    back onto the kept one and erases it and everything after it. -/
theorem triple_end (r : Nat) (Lc S : List (Fin 3)) (hL : Lc.headD (blank 3) = O) :
    ReachesPos machine (.running qB (Tape.atL Lc (I :: I :: Mk :: (replicate r I ++ S))))
      (.running qC (Tape.atR (replicate (r + 3) O ++ I :: Lc.tail) S)) := by
  have hB : machine.trans qB (Lc.headD (blank 3)) = .step Mk .R qC := by rw [hL]; rfl
  refine ReachesPos.of_step (step_atL_any_right machine Lc _ hB) ?_
  refine (Reaches.atR_right machine tC1 _ _).trans ?_
  refine (Reaches.atR_right machine tC1 _ _).trans ?_
  refine (Reaches.atR_left machine tC2 _ _).trans ?_
  refine (Reaches.atL_left machine tC0 _ _).trans ?_
  refine (Reaches.atL_left machine tA0 _ _).trans ?_
  refine (Reaches.atL_right machine tD2 _ _).trans ?_
  refine (Reaches.atR_right machine tB1 _ _).trans ?_
  refine (Reaches.atR_left machine tC2 _ _).trans ?_
  refine (Reaches.atL_right machine tC1 _ _).trans ?_
  show Reaches machine (.running qC (Tape.atR (O :: I :: Lc.tail) (replicate (r + 2) I ++ S))) _
  refine (sweepC _ _ _).trans ?_
  rw [replicate_append_cons]
  exact Reaches.refl _ _

/-- `[A] 1 1 1^k S → 0 1 0^k [C] S`: from the start `A` erases the first one,
    `B` keeps the second and `C` erases the rest. -/
theorem start_big (k : Nat) (L S : List (Fin 3)) :
    ReachesPos machine (.running qA (Tape.atR L (I :: I :: (replicate k I ++ S))))
      (.running qC (Tape.atR (replicate k O ++ I :: O :: L) S)) := by
  refine ReachesPos.of_step (step_atR_right machine tA1 _ _) ?_
  refine (Reaches.atR_right machine tB1 _ _).trans ?_
  exact sweepC _ _ _

/-- `[A] 1` on blanks halts. -/
theorem start_one (L S : List (Fin 3)) (hS : S.headD (blank 3) = O)
    (hS' : S.tail.headD (blank 3) = O) :
    Halts machine (.running qA (Tape.atR L (I :: S))) := by
  have hB : machine.trans qB (S.headD (blank 3)) = .step Mk .R qC := by rw [hS]; rfl
  have hC : machine.trans qC (S.tail.headD (blank 3)) = .step Mk .L qA := by rw [hS']; rfl
  refine ((Reaches.atR_right machine tA1 _ _).trans
    ((Reaches.of_step (step_atR_any_right machine _ S hB)).trans
      (Reaches.of_step (step_atR_any_left machine _ S.tail hC)))).halts_of ?_
  exact ⟨1, step_atL_halt machine tA2 (O :: L) (Mk :: S.tail.tail)⟩

/-! ## The forms -/

/-- `[A] 1^n` between written blanks: the start, the value `n`. -/
def cS (n zl zr : Nat) : Config 4 3 :=
  .running qA (Tape.atR (replicate zl O) (replicate n I ++ replicate zr O))

/-- `1 0^z [C] 0` between written blanks: the value `z + 2`. -/
def cQ (z zl zr : Nat) : Config 4 3 :=
  .running qC (Tape.atR (replicate z O ++ I :: replicate zl O) (replicate zr O))

/-- `cS (k+2) → cQ k`. -/
theorem S_big (k zl zr : Nat) : ReachesPos machine (cS (k + 2) zl zr) (cQ k (zl + 1) zr) :=
  start_big k (replicate zl O) (replicate zr O)

/-- `cS 1` halts. -/
theorem S_one (zl zr : Nat) : Halts machine (cS 1 zl zr) :=
  start_one (replicate zl O) (replicate zr O) (headD_zeros zr)
    (by rw [tail_zeros]; exact headD_zeros _)

/-- `cQ 0` halts: the value 2. -/
theorem Q_zero (zl zr : Nat) : ∃ c, ReachesPos machine (cQ 0 zl zr) c ∧ c.isHalted = true := by
  have h1 := turn_even 0 (replicate zl O) (replicate zr O) (headD_zeros zr)
  rw [tail_zeros] at h1
  obtain ⟨c, h2, hc⟩ := halve_halt (replicate zl O) (replicate (zr - 1) O) (headD_zeros _)
    (by rw [tail_zeros]; exact headD_zeros _)
  exact ⟨c, h1.trans h2.reaches, hc⟩

/-- `cQ (2j+2) → cQ j`: the value `2j + 4` goes to `j + 2`. -/
theorem Q_even (j zl zr : Nat) :
    ReachesPos machine (cQ (2 * j + 2) zl zr) (cQ j (j + 1 + zl + 2) (zr - 1)) := by
  have h1 := turn_even (j + 1) (replicate zl O) (replicate zr O) (headD_zeros zr)
  rw [tail_zeros] at h1
  have h2 := halve (j + 1) (replicate zl O) (replicate (zr - 1) O)
  have h3 := halve_end j (replicate (j + 1) O ++ replicate zl O) (replicate (zr - 1) O)
  rw [List.replicate_append_replicate] at h2 h3
  exact (h1.trans h2).trans h3.reaches

/-- `cQ (2j+1) → cQ (3j+3)`: the value `2j + 3` goes to `3j + 5`. -/
theorem Q_odd (j zl zr : Nat) :
    ReachesPos machine (cQ (2 * j + 1) zl zr) (cQ (3 * j + 3) (zl - j - 1) (zr - 1)) := by
  have h1 := turn_odd j (replicate zl O) (replicate zr O) (headD_zeros zr)
  rw [tail_zeros] at h1
  have h2 := triple j zl (replicate (zr - 1) O)
  have h3 := triple_end (3 * j) (replicate (zl - j) O) (replicate (zr - 1) O) (headD_zeros _)
  rw [tail_zeros] at h3
  exact (h1.trans h2).trans h3.reaches

/-! ## The simulation -/

/-- A value and the configurations that hold it: the start, a form `cQ`, or
    for the value 1 a halted configuration. -/
def Rep (v : Nat) (c : Config 4 3) : Prop :=
  (v = 1 ∧ c.isHalted = true) ∨ (∃ zl zr, 1 ≤ v ∧ c = cS v zl zr) ∨
    ∃ z zl zr, v = z + 2 ∧ c = cQ z zl zr

/-- From `cQ z` the machine reaches a configuration that holds `T (z + 2)`. -/
theorem Q_next (z zl zr : Nat) : ∃ c, ReachesPos machine (cQ z zl zr) c ∧ Rep (T (z + 2)) c := by
  by_cases he : z % 2 = 0
  · by_cases h0 : z = 0
    · subst h0
      obtain ⟨c, hc, hh⟩ := Q_zero zl zr
      exact ⟨c, hc, Or.inl ⟨rfl, hh⟩⟩
    · obtain ⟨j, rfl⟩ : ∃ j, z = 2 * j + 2 := ⟨z / 2 - 1, by omega⟩
      refine ⟨_, Q_even j zl zr, Or.inr (Or.inr ⟨j, _, _, ?_, rfl⟩)⟩
      unfold T; rw [if_pos (by omega)]; omega
  · obtain ⟨j, rfl⟩ : ∃ j, z = 2 * j + 1 := ⟨z / 2, by omega⟩
    refine ⟨_, Q_odd j zl zr, Or.inr (Or.inr ⟨3 * j + 3, _, _, ?_, rfl⟩)⟩
    unfold T; rw [if_neg (by omega)]; omega

/-- The machine halts from a configuration that holds `v` exactly when the
    `T`-orbit of `v` reaches 1. -/
theorem halts_iff_of_rep {v : Nat} {c : Config 4 3} (h : Rep v c) :
    Halts machine c ↔ ∃ k, iter T k v = 1 := by
  refine halts_iff_of_rounds machine Rep ?_ ?_ ?_ h
  · rintro c (⟨_, hh⟩ | ⟨zl, zr, _, rfl⟩ | ⟨z, zl, zr, hv, rfl⟩)
    · exact ⟨0, hh⟩
    · exact S_one zl zr
    · exact absurd hv (by omega)
  · rintro v c (⟨hv, _⟩ | ⟨zl, zr, _, rfl⟩ | ⟨z, zl, zr, _, rfl⟩) hh
    · exact hv
    · exact absurd hh Bool.false_ne_true
    · exact absurd hh Bool.false_ne_true
  · rintro v c (⟨hv1, _⟩ | ⟨zl, zr, h1, rfl⟩ | ⟨z, zl, zr, rfl, rfl⟩) hv
    · exact absurd hv1 hv
    · obtain ⟨k, rfl⟩ : ∃ k, v = k + 2 := ⟨v - 2, by omega⟩
      obtain ⟨c', hc', hr⟩ := Q_next k (zl + 1) zr
      exact ⟨c', (S_big k zl zr).trans hc'.reaches, hr⟩
    · exact Q_next z zl zr

/-- The tape `1^n` with the head on its first cell. -/
theorem ofList_ones (n : Nat) :
    (.running qA (Tape.ofList (replicate (n + 1) I)) : Config 4 3) = cS (n + 1) 0 0 := by
  simp [cS, Tape.ofList, Tape.atR, List.replicate_succ]

/-- Started in `A` on the first cell of `1^n`, the machine halts exactly when
    the orbit of `n` under `T` reaches 1. -/
theorem halts_iff (n : Nat) (h : 1 ≤ n) :
    HaltsFrom machine qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter T k n = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  show Halts machine (.running qA (Tape.ofList (replicate (n + 1) I))) ↔ _
  rw [ofList_ones]
  exact halts_iff_of_rep (Or.inr (Or.inl ⟨0, 0, by omega, rfl⟩))

/-- **The halting problem of this machine on unary inputs is the `3x+1`
    problem.** Started in state `A` on the first cell of a block of `n ≥ 1`
    ones on a blank tape, it halts exactly when the `3x+1` orbit of `n`
    reaches 1. -/
theorem halts_iff_collatz (n : Nat) (h : 1 ≤ n) :
    HaltsFrom machine qA (Tape.ofList (replicate n I)) ↔ ∃ k, iter collatz k n = 1 :=
  (halts_iff n h).trans (reaches_one_iff n h)

/-! ## Runs the kernel evaluates -/

/-- From `1^n` the machine is still running after `s - 1` steps and has halted
    after `s`. -/
def haltsAt (n s : Nat) : Bool :=
  !(run machine (s - 1) (.running qA (Tape.ofList (replicate n I)))).isHalted &&
    (run machine s (.running qA (Tape.ofList (replicate n I)))).isHalted

/-- Steps to the halt, the halting step included, for `n = 1, …, 9`. -/
example : [(1, 4), (2, 8), (3, 119), (4, 21), (5, 106), (6, 145), (7, 1805), (8, 64),
    (9, 2059)].all (fun p => haltsAt p.1 p.2) = true := by
  decide +kernel

end Decidability.Collatz.M4N3
