import Utmost.WordQueue

/-!
# The bit queue

The layer between the word queue of `Utmost/WordQueue.lean` and the two
machines of `haskallcurry/UTMs` (2026) that run it, the one with 14 states
and 2 symbols (`Universality/M14N2.lean`) and the one with 4 states and 5
symbols (`Universality/M4N5.lean`). This file is about lists only: no machine
here. It is section 1 of `docs/Binary14.md` there, and the parts of
`UTMs/Binary14/Queue.lean`, `Runs.lean`, `Words.lean` and `Interpreter.lean`
that do not mention a machine.

The queue is a list of bits made of the words `1` and `0 1` (`Valid`), and
the program is a cyclic string of two commands, written as bits:

- `false`, *append*: the first bit `b` of the queue stays, and `unit b` is
  added at the end, `1` for a `0` and `0 1` for a `1`;
- `true`, *delete*: the first bit goes.

A *run* is `k` appends and a delete, `cmds k`: it reads and removes one bit
`b` and adds `k` copies of `unit b`. `Chunk p u v` says that the runs `p`, one
for each bit of `u`, add `v` in all.

A bit of the word queue is written as a *block* of `n` pairs, `1 1` for a
`0` and `0 1` for a `1` (`pair`, `block`, `data`). The pair that a letter `x`
of a site uses gets `2 n` appends, on its first cell if `x` is a `0` and on
its second if `x` is a `1` (`sample`), and a pair that no letter uses gets two
deletes (`idle`). The second cell of a pair is always a `1`, so `2 n` appends
there add two blocks of a `1`, the `1 1` that a letter `1` owes. The first
cell is the bit inverted: on the block of a `0` the appends again add two
blocks of a `1`, and on the block of a `1` they add `2 n` ones, one block of
a `0` (`output`). That is `emit` (`samples`). In which order a site puts its
letters and its idle pairs is left to the machine.

The file ends with the sizes: a program of price `2 ^ z` is written with
blocks of `half z = 2 ^ (z + 1)` pairs and has `2 ^ depth z` commands.
-/

namespace Utmost

namespace BitQueue

open List (replicate)
open WordQueue (Word Program atom emit emit_cons price price_cons)

/-! ## The queue -/

/-- A queue made of the words `1` and `0 1`. -/
inductive Valid : List Bool → Prop
  | nil : Valid []
  | one {xs : List Bool} : Valid xs → Valid (true :: xs)
  | pair {xs : List Bool} : Valid xs → Valid (false :: true :: xs)

theorem Valid.tail {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) : Valid xs := by
  cases h with
  | one h => exact h
  | pair h => exact .one h

theorem Valid.append {xs ys : List Bool} (h : Valid xs) (g : Valid ys) : Valid (xs ++ ys) := by
  induction h with
  | nil => exact g
  | one _ ih => exact .one ih
  | pair _ ih => exact .pair ih

theorem Valid.copies {u : List Bool} (h : Valid u) (n : Nat) : Valid (copies n u) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [copies_succ]
    exact h.append ih

/-- What an append adds when the first bit of the queue is `b`. -/
def unit : Bool → List Bool
  | false => [true]
  | true => [false, true]

theorem valid_unit (b : Bool) : Valid (unit b) := by
  cases b
  · exact .one .nil
  · exact .pair .nil

/-! ## Runs and chunks -/

/-- A run: `k` appends and a delete. -/
def cmds (k : Nat) : List Bool := replicate k false ++ [true]

theorem cmds_zero : cmds 0 = [true] := rfl

theorem cmds_succ (k : Nat) : cmds (k + 1) = false :: cmds k := by
  rw [cmds, List.replicate_succ]
  rfl

/-- `Chunk p u v`: the runs `p` read the bits `u`, one run a bit, and add
    `v`. -/
inductive Chunk : List Bool → List Bool → List Bool → Prop
  | nil : Chunk [] [] []
  | cons {p u v : List Bool} (k : Nat) (b : Bool) : Chunk p u v →
      Chunk (cmds k ++ p) (b :: u) (copies k (unit b) ++ v)

namespace Chunk

variable {p u v p' u' v' : List Bool}

theorem single (k : Nat) (b : Bool) : Chunk (cmds k) [b] (copies k (unit b)) := by
  simpa only [List.append_nil] using cons k b nil

theorem append (h : Chunk p u v) (h' : Chunk p' u' v') :
    Chunk (p ++ p') (u ++ u') (v ++ v') := by
  induction h with
  | nil => exact h'
  | cons k b _ ih =>
    rw [List.append_assoc, List.cons_append, List.append_assoc]
    exact cons k b ih

end Chunk

/-! ## Blocks -/

/-- A bit of the word queue on the tape: `1 1` for a `0`, `0 1` for a
    `1`. -/
def pair (b : Bool) : List Bool := [!b, true]

/-- `n` pairs for one bit. -/
def block (n : Nat) (b : Bool) : List Bool := copies n (pair b)

/-- The queue of the word queue, a block for each bit. -/
def data (n : Nat) (xs : Word) : List Bool := xs.flatMap (block n)

theorem data_cons (n : Nat) (b : Bool) (xs : Word) : data n (b :: xs) = block n b ++ data n xs :=
  rfl

@[simp] theorem data_append (n : Nat) (xs ys : Word) :
    data n (xs ++ ys) = data n xs ++ data n ys :=
  List.flatMap_append

theorem valid_block (n : Nat) (b : Bool) : Valid (block n b) := by
  apply Valid.copies
  cases b
  · exact .one (.one .nil)
  · exact .pair .nil

theorem valid_data (n : Nat) (xs : Word) : Valid (data n xs) := by
  induction xs with
  | nil => exact .nil
  | cons b _ ih => exact (valid_block n b).append ih

/-- `2 n` appends on a first bit `x` add the blocks of `atom x`. -/
theorem output (n : Nat) (x : Bool) : copies (n + n) (unit x) = data n (atom x) := by
  cases x with
  | false =>
    show copies (n + n) [true] = copies n [true, true] ++ []
    rw [List.append_nil, copies_singleton]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show n + 1 + (n + 1) = n + n + 1 + 1 by omega, List.replicate_succ,
        List.replicate_succ, copies_succ, ← ih]
      rfl
  | true =>
    show copies (n + n) (unit true) = block n true ++ (block n true ++ [])
    rw [List.append_nil, copies_add]
    rfl

/-! ## The runs of a site -/

/-- The runs for a pair that no letter uses: two deletes. -/
def idle : List Bool := cmds 0 ++ cmds 0

/-- The runs for the pair that the letter `x` uses: `2 n` appends on the
    first cell for a `0`, on the second for a `1`. -/
def sample (n : Nat) : Bool → List Bool
  | false => cmds (n + n) ++ cmds 0
  | true => cmds 0 ++ cmds (n + n)

theorem idle_chunk (k : Nat) (b : Bool) : Chunk (copies k idle) (block k b) [] := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [copies_succ, block, copies_succ]
    exact ((Chunk.single 0 (!b)).append (Chunk.single 0 true)).append ih

theorem sample_chunk (n : Nat) (b x : Bool) :
    Chunk (sample n x) (pair b) (data n (atom (!b || x))) := by
  rw [← output]
  cases x
  · have h := (Chunk.single (n + n) (!b)).append (Chunk.single 0 true)
    rw [copies_zero, List.append_nil] at h
    rw [Bool.or_false]
    exact h
  · have h := (Chunk.single 0 (!b)).append (Chunk.single (n + n) true)
    rw [copies_zero, List.nil_append] at h
    rw [Bool.or_true]
    exact h

/-- The runs for the letters of `w` read a pair a letter and add the blocks
    of what the site `w` emits. -/
theorem samples (n : Nat) (b : Bool) (w : Word) :
    Chunk (w.flatMap (sample n)) (block w.length b) (data n (emit b w)) := by
  induction w with
  | nil => exact .nil
  | cons x w ih =>
    rw [List.flatMap_cons, emit_cons, data_append, List.length_cons, block, copies_succ]
    exact (sample_chunk n b x).append ih

theorem sample_length (n : Nat) (x : Bool) : (sample n x).length = n + n + 2 := by
  cases x <;> simp only [sample, cmds, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil] <;> omega

theorem samples_length (n : Nat) (w : Word) :
    (w.flatMap (sample n)).length = w.length * (n + n + 2) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul, sample_length]
    omega

/-! ## Sizes -/

/-- The number of pairs in a block, for a program of price `2 ^ z`. -/
def half (z : Nat) : Nat := 2 ^ (z + 1)

/-- The register for a program of price `2 ^ z` has `2 ^ depth z` cells. -/
def depth (z : Nat) : Nat := z + (z + 2)

theorem half_gt (z : Nat) : 2 ^ z < half z := by
  rw [half, Nat.pow_succ]
  have := Nat.two_pow_pos z
  omega

/-- A site of a program of price `2 ^ z` has fewer letters than a block has
    pairs. -/
theorem site_fits {z : Nat} {w : Word} {ps : Program} (hp : price (w :: ps) = 2 ^ z) :
    w.length < half z := by
  rw [price_cons] at hp
  have := half_gt z
  omega

/-- `Nat.log2_two_pow` of core, without `Classical.choice`. -/
theorem log2_two_pow (z : Nat) : (2 ^ z).log2 = z := by
  refine (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.two_pow_pos z))).mpr ⟨Nat.le_refl _, ?_⟩
  have := Nat.two_pow_pos z
  rw [Nat.pow_succ]
  omega

end BitQueue

end Utmost
