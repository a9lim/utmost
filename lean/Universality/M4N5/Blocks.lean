import Universality.M4N5.Runs

/-!
# A word queue step as a block of runs

The word queue is `Utmost/WordQueue.lean`, and its bits as blocks of pairs
and the runs for a pair are in `Utmost/BitQueue.lean`, shared with the
machine with 14 states and 2 symbols. What is here is this machine's own: the
order of the runs in a site, and the data as digits.

A site `w` of the word queue program, with fewer than `n` letters, is written
as `2 n` runs, a run for each cell of a block (`site`): first the pair of
runs for each letter of `w`, one of which is `2 n` appends (`sample`), then
two empty runs, which only delete, for each of the `n - w.length` pairs left
(`idle`). The machine with 14 states has the idle pairs first, so that a site
begins with a delete. Here they are last, so that every append has three
deletes after it in the site: its own run's, and the two of an idle pair
(`safe_site`). That is what `process` asks for. The site reads one block and
adds the blocks of what it emits (`site_chunk`), and it ends with a delete
(`commands_last`), the one that the tape has at the front.

On the tape a pair `1 1` is two low zeros and a pair `0 1` one low one
(`digits`), so the block of a `0` is `2 n` cells `1` and the block of a `1`
is `n` cells `2` (`cells`, `stream_cells`).
-/

namespace Utmost

namespace M4N5

open List (replicate)
open WordQueue (Word Program emit price price_cons)
open BitQueue (Chunk unit cmds pair block data data_cons idle sample idle_chunk samples
  samples_length)

/-! ## Sites -/

/-- The runs for a site `w` on blocks of `n` pairs: the letters first, then
    the pairs that no letter uses. -/
def site (n : Nat) (w : Word) : List Bool :=
  w.flatMap (sample n) ++ copies (n - w.length) idle

/-- The runs of a site read one block and add the blocks of what the site
    emits. -/
theorem site_chunk {n : Nat} (b : Bool) (w : Word) (h : w.length ≤ n) :
    Chunk (site n w) (block n b) (data n (emit b w)) := by
  have t := (samples n b w).append (idle_chunk (n - w.length) b)
  rw [block, block, ← copies_add, Nat.add_sub_of_le h, List.append_nil] at t
  exact t

theorem copies_idle (j : Nat) : copies j idle = replicate (j + j) true := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [copies_succ, ih, show j + 1 + (j + 1) = j + j + 1 + 1 by omega]
    rfl

/-- In the runs for the letters every append has a delete after it. -/
theorem safe_samples (n : Nat) (w : Word) : Safe 1 (w.flatMap (sample n)) := by
  induction w with
  | nil => trivial
  | cons x w ih =>
    rw [List.flatMap_cons]
    cases x
    · show Safe 1 (cmds (n + n) ++ cmds 0 ++ _)
      rw [List.append_assoc]
      exact ((ih.run 0 (by omega)).run (n + n) (by omega))
    · show Safe 1 (cmds 0 ++ cmds (n + n) ++ _)
      rw [List.append_assoc]
      exact ((ih.run (n + n) (by omega)).run 0 (by omega))

/-- In a site with fewer letters than a block has pairs every append has
    three deletes after it. -/
theorem safe_site {n : Nat} {w : Word} (h : w.length < n) : Safe 3 (site n w) := by
  rw [site, copies_idle]
  exact ((safe_samples n w).deletes_right _).mono (by omega)

theorem site_length {n : Nat} (w : Word) (h : w.length ≤ n) :
    (site n w).length = (w.length + 1) * (n + n) := by
  have e : w.length * (n + n + 2) = w.length * (n + n) + w.length * 2 := Nat.mul_add _ _ _
  rw [site, List.length_append, length_copies, samples_length, Nat.succ_mul, e]
  show _ + (n - w.length) * 2 = _
  omega

/-- A site with fewer letters than a block has pairs ends with a delete. -/
theorem site_last {n : Nat} {w : Word} (h : w.length < n) : ∃ q, site n w = q ++ [true] := by
  obtain ⟨k, hk⟩ : ∃ k, n - w.length = k + 1 := ⟨n - w.length - 1, by omega⟩
  refine ⟨w.flatMap (sample n) ++ replicate (k + k + 1) true, ?_⟩
  rw [site, hk, copies_idle, show k + 1 + (k + 1) = k + k + 1 + 1 by omega,
    List.replicate_succ', List.append_assoc]

/-! ## The program -/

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

/-- The program ends with a delete. -/
theorem commands_last {n : Nat} : ∀ {p : Program}, p ≠ [] → price p < n →
    ∃ q, commands n p = q ++ [true]
  | [], h, _ => absurd rfl h
  | [w], _, h => by
    rw [price_cons] at h
    obtain ⟨q, hq⟩ := site_last (n := n) (w := w) (by omega)
    exact ⟨q, by rw [commands_cons, hq]; exact List.append_nil _⟩
  | w :: v :: p, _, h => by
    rw [price_cons] at h
    obtain ⟨q, hq⟩ := commands_last (n := n) (p := v :: p) (by simp) (by omega)
    exact ⟨site n w ++ q, by rw [commands_cons, hq, List.append_assoc]⟩

/-! ## The data as digits -/

/-- The low digits for a pair of the block of `b`: two zeros for `1 1`, a
    one for `0 1`. -/
def digits : Bool → List Bool
  | false => [false, false]
  | true => [true]

/-- The data of the word queue in low digits, `n` pairs a bit. -/
def cells (n : Nat) (xs : Word) : List Bool := xs.flatMap fun b => copies n (digits b)

theorem flatMap_unit_digits (n : Nat) (b : Bool) :
    (copies n (digits b)).flatMap unit = block n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies_succ, List.flatMap_append, ih]
    show _ = copies (n + 1) (pair b)
    rw [copies_succ]
    cases b <;> rfl

/-- Behind a closed gate the digits stand for the blocks of the data. -/
theorem stream_cells (n : Nat) (xs : Word) : stream false (cells n xs) = data n xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have e : cells n (b :: xs) = copies n (digits b) ++ cells n xs := rfl
    rw [e, stream_append, data_cons, ← ih]
    exact congrArg (· ++ _) (flatMap_unit_digits n b)

end M4N5

end Utmost
