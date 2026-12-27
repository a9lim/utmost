import Utmost.OptStep

/-!
# A cyclic queue with word instructions

The first of the intermediate systems between Genera Tag and the machine
with 14 states and 2 symbols (`Universality/M14N2.lean`); the construction is
from `haskallcurry/UTMs` (2026), where it is section 2 of
`docs/Binary14.md` and the file `UTMs/Binary14/Words.lean`.

A program is a cyclic list of *sites*, each a word of bits, and the data is a
queue of bits. A step removes the first bit `b` of the queue, appends a word
that depends on `b` and on the site `w` the program is at, and moves on to
the next site:

- on a `1`, the word `w` with every `1` doubled (`0 ↦ 0`, `1 ↦ 11`);
- on a `0`, two `1`s for every letter of `w`.

So both bits append, a word of different length, and an empty site only
removes. The system halts when the queue is empty.

This differs from a cyclic tag system in what a `0` does: there it appends
nothing. The `1`s it appends here are what `Utmost/CounterQueue.lean` is
built to live with.

This file is the model only, and the form a machine's simulation of it takes
(`WordQueueWitness`): the machine is asked to be right on programs whose
*price*, the number of sites plus the number of letters in them, is a power
of two.
-/

namespace Utmost

/-- `n` copies of a list, one after another. -/
def copies {α : Type} (n : Nat) (u : List α) : List α := (List.replicate n u).flatten

section Copies

variable {α : Type}

@[simp] theorem copies_zero (u : List α) : copies 0 u = [] := rfl

theorem copies_succ (n : Nat) (u : List α) : copies (n + 1) u = u ++ copies n u := by
  simp [copies, List.replicate_succ]

theorem copies_add (m n : Nat) (u : List α) : copies (m + n) u = copies m u ++ copies n u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, copies_succ, copies_succ, ih, List.append_assoc]

theorem copies_singleton (n : Nat) (a : α) : copies n [a] = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ, ih, List.replicate_succ]; rfl

@[simp] theorem length_copies (n : Nat) (u : List α) : (copies n u).length = n * u.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

end Copies

namespace WordQueue

/-- A word of bits: a site of the program, or the data. -/
abbrev Word := List Bool

/-- A program: the sites, the current one first. -/
abbrev Program := List Word

/-- What one letter of a site appends: `0` for a `0`, `11` for a `1`. -/
def atom (x : Bool) : Word := if x then [true, true] else [false]

/-- What the site `w` appends when the bit `b` is read: on a `1`, `w` with
    its `1`s doubled; on a `0`, two `1`s for every letter. -/
def emit (b : Bool) (w : Word) : Word := w.flatMap fun x => atom (!b || x)

@[simp] theorem emit_append (b : Bool) (w v : Word) : emit b (w ++ v) = emit b w ++ emit b v :=
  List.flatMap_append

@[simp] theorem emit_nil (b : Bool) : emit b [] = [] := rfl

theorem emit_cons (b c : Bool) (w : Word) : emit b (c :: w) = atom (!b || c) ++ emit b w := rfl

/-- The program, rotated so that the current site is first, and the data. -/
structure Cfg where
  program : Program
  data : Word
  deriving DecidableEq, Repr

/-- One step: remove the first bit, append what the current site emits on it,
    and move the site to the back. The empty queue halts. -/
def tick : Cfg → Option Cfg
  | ⟨w :: p, b :: xs⟩ => some ⟨p ++ [w], xs ++ emit b w⟩
  | _ => none

/-- The number of sites plus the number of their letters. -/
def price (p : Program) : Nat := p.length + p.flatten.length

@[simp] theorem price_nil : price [] = 0 := rfl

@[simp] theorem price_cons (w : Word) (p : Program) :
    price (w :: p) = (w.length + 1) + price p := by
  simp only [price, List.length_cons, List.flatten_cons, List.length_append]
  omega

@[simp] theorem price_append (p q : Program) : price (p ++ q) = price p + price q := by
  simp only [price, List.length_append, List.flatten_append]
  omega

/-- A program whose price is a power of two has a site. -/
theorem price_ne_nil {z : Nat} {p : Program} (h : price p = 2 ^ z) : p ≠ [] := by
  rintro rfl
  exact absurd h (Nat.ne_of_lt (Nat.two_pow_pos z))

/-- The program `p` empties the data `w`. -/
def Halts (p : Program) (w : Word) : Prop := Opt.Halts tick ⟨p, w⟩

end WordQueue

/-- Computable witness that `U` simulates the word queue from one start
    state: on the finite tape `encodeTape p w`, for a program `p` whose price
    is a power of two, `U` halts exactly when `p` empties the data `w`. -/
structure WordQueueWitness {m n : Nat} [NeZero n] (U : TM m n) where
  startState : Fin m
  encodeTape : WordQueue.Program → WordQueue.Word → Tape n
  correct : ∀ (p : WordQueue.Program) (w : WordQueue.Word), (∃ z, WordQueue.price p = 2 ^ z) →
    (HaltsFrom U startState (encodeTape p w) ↔ WordQueue.Halts p w)

end Utmost
