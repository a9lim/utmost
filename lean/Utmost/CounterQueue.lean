import Utmost.OptStep

/-!
# A queue of packets with a counter of eighteen positions

The second of the intermediate systems between Genera Tag and the machine
with 14 states and 2 symbols (`Universality/M14N2.lean`); the construction is
from `haskallcurry/UTMs` (2026), section 3 of `docs/Binary14.md` and the file
`UTMs/Binary14/Counter.lean`.

The data is a queue of *packets* from a finite alphabet, and the system keeps
a counter `q` in `0 … 17`. Every packet `x` has a displacement of `-1`, `0`
or `+1` (`Shift`). A step removes the first packet `x`, moves the counter by
its displacement modulo 18, and appends packets that may depend in any way on
`x` and on the old `q`:

- one packet in general;
- two when the counter wraps forward, from 17 to 0;
- none when it wraps backward, from 0 to 17.

The system halts when the queue is empty.

What this buys: the table `write` is an arbitrary lookup, where the word
queue below it (`Utmost/WordQueue.lean`) can only choose the length of what
it appends. `Utmost/CounterToWord.lean` compiles a table to a word queue, and
`Utmost/GeneraToCounter.lean` compiles a Genera Tag system to a table.
-/

namespace Utmost

namespace CounterQueue

/-- The displacement of a packet. -/
inductive Shift where
  | down
  | same
  | up
  deriving DecidableEq, Repr

/-- The displacement plus one. -/
def Shift.code : Shift → Nat
  | .down => 0
  | .same => 1
  | .up => 2

theorem Shift.bound (a : Shift) : a.code ≤ 2 := by cases a <;> decide

/-- The counter after a packet of displacement `a`. -/
def advance (q : Nat) (a : Shift) : Nat := (17 + q + a.code) % 18

/-- The number of packets appended: 0 on a backward wrap, 2 on a forward
    wrap, 1 otherwise. -/
def countOut (q : Nat) (a : Shift) : Nat := (17 + q + a.code) / 18

theorem advance_lt (q : Nat) (a : Shift) : advance q a < 18 := Nat.mod_lt _ (by decide)

theorem advance_count (q : Nat) (a : Shift) :
    18 * countOut q a + advance q a = 17 + q + a.code :=
  Nat.div_add_mod _ _

/-- A table: the alphabet, listed; the displacement of a packet; and the
    `t`-th packet that the packet `x` appends at the counter `q`,
    `write x q t`. -/
structure Table (α : Type) where
  letters : List α
  covers : ∀ x, x ∈ letters
  move : α → Shift
  write : α → Nat → Nat → α

/-- The counter and the queue. -/
structure Cfg (α : Type) where
  pos : Nat
  data : List α
  deriving DecidableEq, Repr

variable {α : Type}

namespace Table

variable (T : Table α)

/-- The packets that `x` appends at the counter `q`. -/
def out (x : α) (q : Nat) : List α :=
  (List.range (countOut q (T.move x))).map (T.write x q)

@[simp] theorem length_out (x : α) (q : Nat) :
    (T.out x q).length = countOut q (T.move x) := by simp [out]

theorem get_out (x : α) (q t : Nat) (ht : t < (T.out x q).length) :
    (T.out x q)[t] = T.write x q t := by simp [out]

/-- One step. The empty queue halts. -/
def tick : Cfg α → Option (Cfg α)
  | ⟨_, []⟩ => none
  | ⟨q, x :: xs⟩ => some ⟨advance q (T.move x), xs ++ T.out x q⟩

end Table

/-- The table `T` empties the queue of `c`. -/
def Halts (T : Table α) (c : Cfg α) : Prop := Opt.Halts T.tick c

end CounterQueue

end Utmost
