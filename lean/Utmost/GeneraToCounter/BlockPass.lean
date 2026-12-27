import Utmost.GeneraToCounter.Expansion

/-!
# Each block prints its slots in order

One block, read from the counter of a position, as a `Pass` of the table
(`Expansion.lean`). From `UTMs/Binary14/BlockPass.lean` of
`haskallcurry/UTMs`.

* `pass_prefix`: the first `i` packets of a block write its slots up to
  `index … i` and leave the counter at `cursor … i`.
* `grow`: before the last turn, the block of length `n` for `x` writes the
  block of length `n + 1` for `x`, and the counter is back where it was.
* `children`: on the last turn, the block of length 35 writes the blocks of
  length 18 of the two symbols of the production, and a spacer if `x` has
  odd width and the position was `true`; the counter is at the position
  after `x`.
* `spacer`: a spacer read at the counter of a position writes itself.

None of these is for the halt symbol.
-/

namespace Utmost.GeneraToCounter

open List CounterQueue Item

variable {k : Nat} (G : Genera k)

/-- Split a list of consecutive slots at the first new output index. -/
theorem map_range_add {β : Type} (f : Nat → β) (m n : Nat) :
    (range (m+n)).map f = (range m).map f ++ (range n).map (fun i => f (m+i)) := by
  rw [range_add, map_append, map_map]
  rfl

theorem child_slots (x : Fin k) (p : Bool) :
    (range 36).map (slot G p x 35) =
      block (G.prod x p).1 18 ++ block (G.prod x p).2 18 := by
  have h₁ : (range 18).map (slot G p x 35) = block (G.prod x p).1 18 := by
    apply map_congr_left
    intro i hi
    have := mem_range.mp hi
    simp [slot, this]
  have h₂ : (range 18).map (fun i => slot G p x 35 (18+i)) = block (G.prod x p).2 18 := by
    apply map_congr_left
    intro i hi
    have := mem_range.mp hi
    simp [slot, show 18+i < 36 by omega, show ¬18+i < 18 by omega]
  rw [map_range_add _ 18 18, h₁, h₂]

theorem all_slots (x : Fin k) (p : Bool) :
    (range (index p (G.odd x) 35 35)).map (slot G p x 35) =
      block (G.prod x p).1 18 ++ block (G.prod x p).2 18 ++
        (if p && G.odd x then [space] else []) := by
  rw [final_index, map_range_add, child_slots]
  cases p && G.odd x <;> rfl

theorem pass_prefix (x : Fin k) (p : Bool) {n : Nat} (hn : n < 36)
    (hx : x ≠ G.halt) (i : Nat) (hi : i ≤ n) :
    Pass (table G) (phase p) ((range i).map (part x n))
      ((range (index p (G.odd x) n i)).map (slot G p x n)) (cursor p (G.odd x) n i) := by
  induction i with
  | zero => rw [cursor_zero, index_zero]; exact .nil _
  | succ i ih =>
    have h := (ih (by omega)).append
      (Pass.single (table G) (part x n i) (cursor p (G.odd x) n i))
    have hj : i < n := hi
    have hf : (table G).write (part x n i) (cursor p (G.odd x) n i) =
        fun t => slot G p x n (index p (G.odd x) n i + t) :=
      funext (fun t => write_part G p x t hn hj hx)
    rw [Table.out, hf, move_part G x hn hj (fun he => hx he.1), cursor_next,
      ← map_range_add, index_next] at h
    rw [range_succ, map_append, map_singleton]
    exact h

theorem grow (x : Fin k) (p : Bool) {n : Nat} (h : 18 ≤ n) (hn : n < 35) (hx : x ≠ G.halt) :
    Pass (table G) (phase p) (block x n) (block x (n+1)) (phase p) := by
  have t := pass_prefix G x p (n := n) (by omega) hx n (Nat.le_refl _)
  obtain ⟨hc, hi⟩ := early p (G.odd x) h hn
  rw [hc, hi] at t
  have hs : slot G p x n = part x (n+1) := by funext i; simp [slot, hn]
  rw [hs] at t
  exact t

theorem children (x : Fin k) (p : Bool) (hx : x ≠ G.halt) :
    Pass (table G) (phase p) (block x 35)
      (block (G.prod x p).1 18 ++ block (G.prod x p).2 18 ++
        (if p && G.odd x then [space] else [])) (phase (p ^^ G.odd x)) := by
  have t := pass_prefix G x p (n := 35) (by decide) hx 35 (Nat.le_refl _)
  rw [final_phase, all_slots] at t
  exact t

theorem spacer (p : Bool) :
    Pass (table G) (phase p) [space] [space] (phase p) := by
  have h := Pass.single (table G) space (phase p)
  have he : (table G).out space (phase p) = [space] := by
    cases p <;> simp [Table.out, table, write, move, phase, countOut, Shift.code]
  have hq : advance (phase p) ((table G).move space) = phase p := by
    cases p <;> simp [advance, table, move, phase, Shift.code]
  rw [he, hq] at h
  exact h

end Utmost.GeneraToCounter
