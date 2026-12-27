import Utmost.GeneraTag
import Utmost.GeneraToCounter.Pass

/-!
# Expanding a Genera Tag symbol over eighteen passes

The table that a Genera Tag system (`Utmost/GeneraTag.lean`) compiles to, and
its arithmetic. From `UTMs/Binary14/Expansion.lean` of `haskallcurry/UTMs`,
section 4 of its `docs/Binary14.md`.

The position `false` is the counter 0 and `true` is 9 (`phase`). A symbol `x`
of the word is a *block* of `n` packets, `18 ≤ n ≤ 35`; the packet at index
`j` is `cell x n j`, so it knows its symbol, the length of its block and its
own place in it (`part`, `block`). One generation is eighteen turns of the
queue, for `n = 18, …, 35`.

* The first eighteen packets of a block have displacement `+1` and the rest
  0, so a block moves the counter once round and appends one packet more
  than it has: the block for `n` writes the block for `n + 1`.
* On the last turn, `n = 35`, the 36 packets written are the blocks of
  length 18 of the two symbols of `x`'s production. If `x` has odd width its
  last nine packets have displacement `+1` too (`toggle`), which moves the
  counter between 0 and 9, the other position. Started at 9 this wraps the
  counter a second time, on the last packet, and the extra packet written is
  a `space`. Spaces lie between blocks, have displacement 0 and copy
  themselves.

A packet at index `j` knows how far the counter has moved since the start of
its block (`bumps`), so the counter it is read at tells it the position at
the start of the block (`cursor`), and which packets of the output are its
own to write (`index`, `slot`). For each `j` the two counters it can be read
at are nine apart (`cursor_distinct`).

The halt symbol is the exception: the first packet of its block has
displacement 0 and writes a `drain`. That leaves the counter one behind for
everything after it. A packet read at a counter that is neither of its two
writes only `drain`, and a `drain` has displacement `-1` and writes `drain`
(`Drain.lean`, `Stop.lean`).

The table is `table G`; `move_part` and `write_part` are what it does on a
packet of a block that is read at the counter it expects.
-/

namespace Utmost.GeneraToCounter

open List CounterQueue

/-- The packets: a cell of a block, for a symbol, a block length and an
    index, both below 36; a spacer; a drain packet. -/
inductive Item (k : Nat) where
  | cell (letter : Fin k) (stage index : Fin 36)
  | space
  | drain
  deriving DecidableEq, Repr

open Item

variable {k : Nat}

def digit (i : Nat) : Fin 36 := ⟨i % 36, Nat.mod_lt _ (by decide)⟩

/-- The packet at index `i` of the block of length `n` for `x`. -/
def part (x : Fin k) (n i : Nat) : Item k := cell x (digit n) (digit i)

/-- The block of length `n` for `x`. -/
def block (x : Fin k) (n : Nat) : List (Item k) := (range n).map (part x n)

@[simp] theorem length_block (x : Fin k) (n : Nat) : (block x n).length = n := by simp [block]

/-- The counter of a position. -/
def phase (p : Bool) : Nat := if p then 9 else 0

/-- Whether a block of length `n` for a symbol of width parity `b` changes
    the position: on the last turn, for odd width. -/
def toggle (b : Bool) (n : Nat) : Bool := b && n == 35

/-- Number of advancing packets strictly before index `j`. -/
def bumps (b : Bool) (n j : Nat) : Nat :=
  min j 18 + if toggle b n then j - 26 else 0

def displacement (b : Bool) (n j : Nat) : Shift :=
  if j < 18 ∨ (toggle b n ∧ 26 ≤ j) then .up else .same

/-- The counter at which the packet at index `j` is read, in a block that
    starts at the position `p`. -/
def cursor (p b : Bool) (n j : Nat) : Nat := (phase p + bumps b n j) % 18

/-- The first output index for the packet at `j`, including the extra
    packets written at all previous wraps. -/
def index (p b : Bool) (n j : Nat) : Nat := j + (phase p + bumps b n j) / 18

theorem phase_lt (p : Bool) : phase p < 18 := by cases p <;> decide

theorem cursor_zero (p b : Bool) (n : Nat) : cursor p b n 0 = phase p := by
  simp [cursor, bumps, Nat.mod_eq_of_lt (phase_lt p)]

theorem index_zero (p b : Bool) (n : Nat) : index p b n 0 = 0 := by
  simp [index, bumps, Nat.div_eq_of_lt (phase_lt p)]

theorem cursor_distinct (b : Bool) (n j : Nat) :
    cursor false b n j ≠ cursor true b n j := by
  unfold cursor
  simp only [phase, Bool.false_eq_true, ↓reduceIte]
  omega

theorem bumps_next (b : Bool) (n j : Nat) :
    bumps b n (j+1) + 1 = bumps b n j + (displacement b n j).code := by
  unfold bumps displacement
  cases toggle b n <;> simp only [Bool.false_eq_true, false_and, or_false, true_and, ↓reduceIte]
  all_goals split <;> simp only [Shift.code] <;> omega

theorem cursor_next (p b : Bool) (n j : Nat) :
    advance (cursor p b n j) (displacement b n j) = cursor p b n (j+1) := by
  unfold cursor advance
  have := bumps_next b n j
  omega

theorem index_next (p b : Bool) (n j : Nat) :
    index p b n j + countOut (cursor p b n j) (displacement b n j) =
      index p b n (j+1) := by
  unfold index cursor countOut
  have := bumps_next b n j
  omega

/-- Before the last turn a block leaves the counter where it found it and
    writes one packet more than it has. -/
theorem early (p b : Bool) {n : Nat} (h : 18 ≤ n) (hn : n < 35) :
    cursor p b n n = phase p ∧ index p b n n = n+1 := by
  have ht : toggle b n = false := by simp [toggle, show n ≠ 35 by omega]
  simp only [cursor, index, bumps, ht, Bool.false_eq_true, ↓reduceIte]
  have := phase_lt p
  constructor <;> omega

/-- On the last turn a block of odd width changes the position. -/
theorem final_phase (p b : Bool) : cursor p b 35 35 = phase (p ^^ b) := by
  cases p <;> cases b <;> decide

/-- On the last turn a block writes 36 packets, and one more if it has odd
    width and started at the position `true`. -/
theorem final_index (p b : Bool) : index p b 35 35 = 36 + (p && b).toNat := by
  cases p <;> cases b <;> decide

/-- What a block of length `n` for `x`, started at the position `p`, writes
    at output index `i`. On the last turn the first 36 are the blocks of the
    two symbols of the production. -/
def slot (G : Genera k) (p : Bool) (x : Fin k) (n i : Nat) : Item k :=
  if n < 35 then part x (n+1) i
  else if i < 18 then part (G.prod x p).1 18 i
  else if i < 36 then part (G.prod x p).2 18 (i-18)
  else space

/-- Every packet, listed. -/
def alphabet (k : Nat) : List (Item k) :=
  space :: drain :: (finRange k).flatMap fun x =>
    (finRange 36).flatMap fun n => (finRange 36).map (cell x n)

theorem covered (a : Item k) : a ∈ alphabet k := by
  cases a with
  | space => exact mem_cons_self
  | drain => exact mem_cons_of_mem _ mem_cons_self
  | cell x n i =>
    refine mem_cons_of_mem _ (mem_cons_of_mem _ ?_)
    exact mem_flatMap.mpr ⟨x, mem_finRange _, mem_flatMap.mpr
      ⟨n, mem_finRange _, mem_map.mpr ⟨i, mem_finRange _, rfl⟩⟩⟩

variable (G : Genera k)

/-- The displacement of a packet. -/
def move : Item k → Shift
  | .space => .same
  | .drain => .down
  | .cell x n j =>
    if x = G.halt ∧ j.val = 0 then .same else displacement (G.odd x) n.val j.val

/-- The `t`-th packet that a packet appends at the counter `q`. -/
def write : Item k → Nat → Nat → Item k
  | .space, q, _ => if q = 0 ∨ q = 9 then space else drain
  | .drain, _, _ => drain
  | .cell x n j, q, t =>
    if x = G.halt ∧ j.val = 0 then drain
    else if q = cursor false (G.odd x) n.val j.val then
      slot G false x n.val (index false (G.odd x) n.val j.val + t)
    else if q = cursor true (G.odd x) n.val j.val then
      slot G true x n.val (index true (G.odd x) n.val j.val + t)
    else drain

/-- The counter-queue table of a Genera Tag system. -/
def table : Table (Item k) := ⟨alphabet k, covered, move G, write G⟩

theorem digit_val {n : Nat} (hn : n < 36) : (digit n).val = n := Nat.mod_eq_of_lt hn

theorem move_part (x : Fin k) {n j : Nat} (hn : n < 36) (hj : j < n)
    (hx : ¬(x = G.halt ∧ j = 0)) :
    (table G).move (part x n j) = displacement (G.odd x) n j := by
  simp only [table, move, part, digit_val hn, digit_val (Nat.lt_trans hj hn), hx, ↓reduceIte]

theorem write_part (p : Bool) (x : Fin k) {n j : Nat} (t : Nat)
    (hn : n < 36) (hj : j < n) (hx : x ≠ G.halt) :
    (table G).write (part x n j) (cursor p (G.odd x) n j) t =
      slot G p x n (index p (G.odd x) n j + t) := by
  cases p <;> simp [table, write, part, digit_val hn, digit_val (Nat.lt_trans hj hn), hx,
    (cursor_distinct (G.odd x) n j).symm]

end Utmost.GeneraToCounter
