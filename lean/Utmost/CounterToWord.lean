import Utmost.CounterToWord.Packet

/-!
# A word queue simulates a counter queue

The compilation of section 3 of `docs/Binary14.md` in `haskallcurry/UTMs`
(2026): a table of a counter queue (`Utmost/CounterQueue.lean`), with its
arbitrary lookup, becomes a program of a word queue (`Utmost/WordQueue.lean`),
which can only choose the length of what it appends.

* `T.program` is the program, of `period = 144 * h` sites, and `T.packet x`
  the `period` bits of the packet `x` (`CounterToWord/Packet.lean`).
* `program_cost`: the price of the program is `2 ^ T.costExp`, as the machine
  below the word queue asks.
* `simulate`: a step of the table is one pass of the program over the first
  packet of the queue.
* `halts_iff`: from the counter 0, the program empties the encoded queue
  exactly when the table empties the queue.

## The proof

The scales are in `CounterToWord/Sizes.lean`. A packet is `period` bits, of
which only the `samples = 2 r + 33` bits at `140 h + 16 i` matter
(`T.Packet`); every other site of the program is empty, so the other bits are
removed and nothing is appended for them (`CounterToWord/Sites.lean`,
`read_packet`). The counter `q` is the number of units of `8 h` bits at the
end of the queue that belong to no packet yet; nothing is asked of those bits
(`T.Represents`).

One pass over a packet `x` appends `T.raw x`, of `17 + (move x).code` units
(`CounterToWord/Controls.lean`). After the `q` units already there this
completes exactly the `countOut q (move x)` packets of the table and leaves
`advance q (move x)` units (`output_length`), and the bits at the sample
sites of the completed packets are those of `T.out x q` (`output_at`,
`CounterToWord/Output.lean`): each lies in one of 17 fixed words
(`CounterToWord/Schedule.lean`), at the first bit of a tile
(`CounterToWord/Tiles.lean`) whose index determines `x`, `q`, the packet and
the sample (`CounterToWord/Lookup.lean`). `packed_of_samples` reads the
packets back off the bits.

When the queue of packets is empty the `q < 18` units left fall on the
`140 h` empty sites at the start of the program and drain (`drain_pad`).

The file is the port of `UTMs/Binary14/CounterCompiler.lean`. The two
statements about the machine there (`input`, `input_correct`) are
`represents_init` and `halts_iff` here, about the word queue alone; the
machine that simulates the word queue is a separate layer
(`WordQueueWitness` in `Utmost/WordQueue.lean`).

`rank` and `logJ` are `Nat.log2 _ + 1` here, where the source has
`Nat.clog 2 _`, so `r` is twice the source's when the size of the alphabet
is 0 or a power of two (`CounterToWord/Sizes.lean`); the proof asks only that
`r` and `spacing` are powers of two with `letters.length ≤ r` and
`samples < spacing`.
-/

namespace Utmost

namespace CounterQueue

namespace Table

open List WordQueue

variable {α : Type} [DecidableEq α] (T : Table α)

/-- The word `w` is the queue `xs`, packet by packet. -/
inductive Packed : List α → Word → Prop
  | nil : Packed [] []
  | cons {x : α} {xs : List α} {p rest : Word} :
      T.Packet x p → Packed xs rest → Packed (x :: xs) (p ++ rest)

theorem Packed.append {T : Table α} {xs ys : List α} {u v : Word}
    (hu : T.Packed xs u) (hv : T.Packed ys v) : T.Packed (xs ++ ys) (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => rw [cons_append, append_assoc]; exact .cons h ih

theorem packed_input (xs : List α) : T.Packed xs (xs.flatMap T.packet) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (T.packet_ok x) ih

/-- A word whose sample sites hold the codes of `xs`, period after period,
    is `xs` packed, and then `e` more bits. -/
theorem packed_of_samples {xs : List α} {w : Word} {e : Nat}
    (hl : w.length = xs.length * T.period + e)
    (hs : ∀ t (ht : t < xs.length), ∀ i < T.samples,
      w[t * T.period + (T.before + 16 * i)]? = (T.code xs[t])[i]?) :
    ∃ u v, T.Packed xs u ∧ v.length = e ∧ w = u ++ v := by
  induction xs generalizing w with
  | nil => exact ⟨[], w, .nil, by simpa using hl, rfl⟩
  | cons x xs ih =>
    rw [length_cons, Nat.succ_mul] at hl
    have hp : T.Packet x (w.take T.period) := by
      refine ⟨by rw [length_take, Nat.min_eq_left (by omega)], ?_⟩
      intro i hi
      have hb := T.sizes
      rw [getElem?_take, if_pos (by omega)]
      have h0 := hs 0 (by simp) i hi
      rw [Nat.zero_mul, Nat.zero_add] at h0
      exact h0
    obtain ⟨u, v, hu, hv, he⟩ := ih (w := w.drop T.period) (by rw [length_drop]; omega) (by
      intro t ht i hi
      have h := hs (t + 1) (by rw [length_cons]; omega) i hi
      rw [Nat.succ_mul, Nat.add_comm (t * T.period), Nat.add_assoc, getElem_cons_succ] at h
      rw [getElem?_drop]
      exact h)
    refine ⟨_, v, .cons hp hu, hv, ?_⟩
    rw [append_assoc, ← he, take_append_drop]

/-- The word queue holds the program at its first site, the packets of the
    counter queue, and then as many units of bits as the counter says. -/
def Represents (c : CounterQueue.Cfg α) (s : WordQueue.Cfg) : Prop :=
  c.pos < 18 ∧ ∃ u tail, T.Packed c.data u ∧ tail.length = c.pos * T.unitSize ∧
    s = ⟨T.program, u ++ tail⟩

/-- A step of the table is one pass of the program, and when the table has
    emptied the queue the program drains what is left. -/
theorem simulate : Opt.Simulates T.tick WordQueue.tick T.Represents where
  step := by
    rintro ⟨q, xs⟩ _ _ ⟨hq, u, tail, hu, htail, rfl⟩ hstep
    change T.Packed xs u at hu
    cases hu with
    | nil => cases hstep
    | @cons x xs p rest hp hrest =>
      cases hstep
      obtain ⟨v, e, hv, he, hout⟩ := T.packed_of_samples
        (T.output_length x q htail) (fun _ ht _ hi => T.output_at x htail hq ht hi)
      have hr := (T.read_packet hp).cycle (rest ++ tail) (price_ne_nil T.program_cost)
      rw [append_assoc rest, hout, ← append_assoc rest] at hr
      rw [append_assoc p]
      exact ⟨_, ⟨advance_lt _ _, _, _, hrest.append hv, he, rfl⟩, hr⟩
  stop := by
    rintro ⟨q, xs⟩ _ ⟨hq, u, tail, hu, htail, rfl⟩ hs
    change T.Packed xs u at hu
    cases hu with
    | nil => exact T.drain_pad hq htail
    | cons => cases hs

/-- The encoded queue represents the queue at the counter 0. -/
theorem represents_init (xs : List α) :
    T.Represents ⟨0, xs⟩ ⟨T.program, xs.flatMap T.packet⟩ :=
  ⟨Nat.zero_lt_succ 17, _, [], T.packed_input xs, by simp, by simp⟩

/-- The program empties the encoded queue exactly when the table empties the
    queue, from the counter 0. -/
theorem halts_iff (xs : List α) :
    WordQueue.Halts T.program (xs.flatMap T.packet) ↔ CounterQueue.Halts T ⟨0, xs⟩ :=
  T.simulate.halts_iff (T.represents_init xs)

end Table

end CounterQueue

end Utmost
