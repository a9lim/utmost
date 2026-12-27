import Universality.M14N2.Runs

/-!
# A word queue step as a block of runs

`UTMs/Binary14/Words.lean` of `haskallcurry/UTMs`, from `pair` on; the word
queue itself is `Utmost/WordQueue.lean`.

A bit of the word queue is written on the tape as a *block* of `n` pairs:
`1 1` for a `0`, `0 1` for a `1` (`pair`, `block`, `data`). A site `w` of
the word queue program, with `w.length ≤ n`, is written as `2 n` runs, a run
for each cell of the block (`site`): the first `n - w.length` pairs get two
empty runs each, which only delete (`idle`), and the pair for a letter `x` of
`w` gets one run of `2 n` appends, on its first cell if `x` is a `0` and on
its second if `x` is a `1`, and an empty run on the other cell (`sample`).

An append adds `0 1` when the cell it reads is a `1` and `1` when it is a
`0` (`unit`). The second cell of a pair is always a `1`, so `2 n` appends
there add `0 1` `2 n` times: two blocks of a `1`, the `1 1` that a letter `1`
owes. The first cell is the bit inverted. On the block of a `0` it is a `1`,
and the appends again add two blocks of a `1`. On the block of a `1` it is a
`0`, and the appends add `2 n` ones: one block of a `0`, the letter `0`
(`output`). That is `emit` (`site_chunk`).

`commands n p` is the whole program in runs, of length `price p * (2 n)`
when every site fits (`commands_length`).
-/

namespace Utmost

namespace M14N2

open WordQueue (Word Program atom emit emit_cons price price_cons)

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

theorem samples (n : Nat) (b : Bool) (w : Word) :
    Chunk (w.flatMap (sample n)) (block w.length b) (data n (emit b w)) := by
  induction w with
  | nil => exact .nil
  | cons x w ih =>
    rw [List.flatMap_cons, emit_cons, data_append, List.length_cons, block, copies_succ]
    exact (sample_chunk n b x).append ih

/-- The runs for a site `w` on blocks of `n` pairs. -/
def site (n : Nat) (w : Word) : List Bool :=
  copies (n - w.length) idle ++ w.flatMap (sample n)

/-- The runs of a site read one block and add the blocks of what the site
    emits. -/
theorem site_chunk {n : Nat} (b : Bool) (w : Word) (h : w.length ≤ n) :
    Chunk (site n w) (block n b) (data n (emit b w)) := by
  have t := (idle_chunk (n - w.length) b).append (samples n b w)
  rw [block, block, ← copies_add, Nat.sub_add_cancel h, List.nil_append] at t
  exact t

/-- A site shorter than the block begins with a delete: the test for an
    empty queue. -/
theorem first_pop {n : Nat} {w : Word} (h : w.length < n) : ∃ rest, site n w = true :: rest := by
  obtain ⟨k, hk⟩ : ∃ k, n - w.length = k + 1 := ⟨n - w.length - 1, by omega⟩
  rw [site, hk, copies_succ]
  exact ⟨_, rfl⟩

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

theorem site_length {n : Nat} (w : Word) (h : w.length ≤ n) :
    (site n w).length = (w.length + 1) * (n + n) := by
  have e : w.length * (n + n + 2) = w.length * (n + n) + w.length * 2 := Nat.mul_add _ _ _
  rw [site, List.length_append, length_copies, samples_length, Nat.succ_mul, e]
  show (n - w.length) * 2 + _ = _
  omega

/-- The program of the word queue in runs. -/
def commands (n : Nat) (p : Program) : List Bool := p.flatMap (site n)

theorem commands_cons (n : Nat) (w : Word) (p : Program) :
    commands n (w :: p) = site n w ++ commands n p :=
  rfl

theorem commands_append (n : Nat) (p q : Program) :
    commands n (p ++ q) = commands n p ++ commands n q :=
  List.flatMap_append

theorem commands_length {n : Nat} (p : Program) (h : price p < n) :
    (commands n p).length = price p * (n + n) := by
  induction p with
  | nil => simp [commands]
  | cons w p ih =>
    rw [price_cons] at h ⊢
    rw [commands_cons, List.length_append, site_length w (by omega), ih (by omega),
      Nat.add_mul (w.length + 1)]

end M14N2

end Utmost
