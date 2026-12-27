import Universality.M14N2.Runs

/-!
# A word queue step as a block of runs

`UTMs/Binary14/Words.lean` of `haskallcurry/UTMs`, from `pair` on; the word
queue itself is `Utmost/WordQueue.lean`, and the blocks and the runs for a
pair are in `Utmost/BitQueue.lean`, which the machine with 4 states and 5
symbols shares.

A bit of the word queue is written on the tape as a *block* of `n` pairs:
`1 1` for a `0`, `0 1` for a `1` (`pair`, `block`, `data`). A site `w` of
the word queue program, with `w.length ≤ n`, is written as `2 n` runs, a run
for each cell of the block (`site`): the first `n - w.length` pairs get two
empty runs each, which only delete (`idle`), and the pair for a letter `x` of
`w` gets one run of `2 n` appends, on its first cell if `x` is a `0` and on
its second if `x` is a `1`, and an empty run on the other cell (`sample`).
So the site reads one block and adds the blocks of what it emits
(`site_chunk`), and it begins with a delete (`first_pop`).

`commands n p` is the whole program in runs, of length `price p * (2 n)`
when every site fits (`commands_length`).
-/

namespace Utmost

namespace M14N2

open WordQueue (Word Program emit price price_cons)
open BitQueue (Chunk cmds block data idle sample idle_chunk samples samples_length)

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
