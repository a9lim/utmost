import Utmost.GeneraToCounter.Generation

/-!
# Displacing the counter

The halt symbol's block leaves out one increment: its first packet has
displacement 0, not `+1`. For every packet index the two counters at which a
packet expects to be read are nine apart, so a counter one behind is neither,
and the packet writes only drain packets. Its displacement is unchanged, so
the counter stays one behind for everything after it.

* `halt_drain`: a queue of drain packets empties. Each has displacement `-1`
  and writes a drain packet, or none on a backward wrap, so 18 times the
  queue length plus the counter goes down by one at every step.
* `displaced_space`: a spacer read one behind (`off p`) writes a drain
  packet and leaves the counter.
* `broken_block`: a block before the last turn, read one behind, writes only
  drain packets and leaves the counter one behind; the halt symbol's block,
  read at the counter of a position, does the same.

From `UTMs/Binary14/Drain.lean` of `haskallcurry/UTMs`.
-/

namespace Utmost.GeneraToCounter

open List CounterQueue Item

variable {k : Nat} (G : Genera k)

/-- Every drain step subtracts one from 18 times the queue length plus the
    counter. This also covers a backward wrap on the last packet. -/
theorem halt_drain (n q : Nat) :
    Opt.Halts (table G).tick ⟨q, replicate n drain⟩ := by
  cases n with
  | zero => exact Opt.halts_now rfl
  | succ n =>
    have he : (table G).out drain q = replicate (countOut q .down) drain := by
      rw [Table.out, show (table G).write drain q = fun _ => drain by rfl, map_const',
        length_range]
      rfl
    refine Opt.halts_of_reaches (.single ?_)
      (halt_drain (n + countOut q .down) (advance q .down))
    rw [replicate_succ, Table.tick, he, replicate_append_replicate]
    rfl
termination_by 18*n + q
decreasing_by
  have he := advance_count q .down
  rw [Shift.code] at he
  omega

/-- The counter one behind the position `p`. -/
def off (p : Bool) : Nat := (phase p + 17) % 18

theorem displaced_space (p : Bool) :
    Pass (table G) (off p) [space] [drain] (off p) := by
  have h := Pass.single (table G) space (off p)
  have he : (table G).out space (off p) = [drain] := by
    cases p <;> simp [Table.out, table, write, move, off, phase, countOut, Shift.code]
  have hq : advance (off p) ((table G).move space) = off p := by
    cases p <;> simp [advance, table, move, off, phase, Shift.code]
  rwa [he, hq] at h

/-- One behind the counter at which the packet at index `i` expects to be
    read. -/
def shifted (p b : Bool) (n i : Nat) : Nat := (cursor p b n i + 17) % 18

theorem shifted_ne (p p' b : Bool) (n i : Nat) :
    shifted p b n i ≠ cursor p' b n i := by
  cases p <;> cases p' <;>
    simp only [shifted, cursor, phase, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The counter at which the packet at index `i` of a block is read, in a
    block that the halt symbol has put one behind, or in the halt symbol's
    own block. Only the first packet of the halt symbol's block is still on
    phase. -/
def broken (p : Bool) (x : Fin k) (n i : Nat) : Nat :=
  if x = G.halt ∧ i = 0 then phase p else shifted p (G.odd x) n i

theorem broken_write (p : Bool) (x : Fin k) {n j : Nat} (hn : n < 36) (hj : j < n) :
    (table G).out (part x n j) (broken G p x n j) =
      replicate (countOut (broken G p x n j) ((table G).move (part x n j))) drain := by
  have hw : (table G).write (part x n j) (broken G p x n j) = fun _ => drain := by
    funext t
    by_cases h : x = G.halt ∧ j = 0
    · simp only [table, write, part, digit_val hn, digit_val (Nat.lt_trans hj hn), if_pos h]
    · simp only [table, write, part, digit_val hn, digit_val (Nat.lt_trans hj hn), broken,
        if_neg h, if_neg (shifted_ne p false _ _ _), if_neg (shifted_ne p true _ _ _)]
  rw [Table.out, hw, map_const', length_range]

theorem broken_next (p : Bool) (x : Fin k) {n j : Nat} (hn : n < 36) (hj : j < n) :
    advance (broken G p x n j) ((table G).move (part x n j)) = broken G p x n (j+1) := by
  by_cases h : x = G.halt ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hc : bumps (G.odd G.halt) n 1 = 1 := by simp [bumps]
    simp only [broken, table, move, part, digit_val (Nat.lt_trans hj hn),
      shifted, cursor, hc, and_self, ↓reduceIte, Nat.succ_ne_zero, and_false]
    have := phase_lt p
    rw [advance, Shift.code]; omega
  · rw [move_part G x hn hj h, broken, if_neg h, broken,
      if_neg (by simp), shifted, shifted, ← cursor_next]
    unfold advance
    omega

theorem broken_prefix (p : Bool) (x : Fin k) {n : Nat} (hn : n < 36) (i : Nat) (hi : i ≤ n) :
    ∃ m, Pass (table G) (broken G p x n 0) ((range i).map (part x n))
      (replicate m drain) (broken G p x n i) := by
  induction i with
  | zero => exact ⟨0, .nil _⟩
  | succ i ih =>
    obtain ⟨m, hm⟩ := ih (by omega)
    have h := hm.append (Pass.single (table G) (part x n i) (broken G p x n i))
    rw [broken_write G p x hn hi, replicate_append_replicate, broken_next G p x hn hi] at h
    rw [range_succ, map_append, map_singleton]
    exact ⟨_, h⟩

theorem broken_block (p : Bool) (x : Fin k) {n : Nat} (h : 18 ≤ n) (hn : n < 35) :
    ∃ m, Pass (table G) (if x = G.halt then phase p else off p)
      (block x n) (replicate m drain) (off p) := by
  obtain ⟨m, hm⟩ := broken_prefix G p x (n := n) (by omega) n (Nat.le_refl _)
  simp only [broken, and_true, shifted, cursor_zero, (early p (G.odd x) h hn).1,
    show n ≠ 0 by omega, and_false, ↓reduceIte] at hm
  exact ⟨m, hm⟩

end Utmost.GeneraToCounter
