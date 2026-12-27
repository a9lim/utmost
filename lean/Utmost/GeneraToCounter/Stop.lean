import Utmost.GeneraToCounter.Drain

/-!
# Termination after one halt symbol

A row of 18 for a word with the halt symbol exactly once empties
(`Row.stop`). The blocks before the halt symbol's grow as usual, to length
19. The halt symbol's block writes drain packets and leaves the counter one
behind; so the blocks after it, read one behind, write drain packets
(`Row.displaced`), and so do the blocks of length 19 when they come to the
front. What is left is a queue of drain packets, which empties
(`halt_drain`).

From `UTMs/Binary14/Stop.lean` of `haskallcurry/UTMs`.
-/

namespace Utmost.GeneraToCounter.Row

open List CounterQueue Item

variable {k : Nat} {G : Genera k}
variable {n : Nat} {xs : List (Fin k)} {us : List (Item k)}

/-- A row without the halt symbol, read one behind, writes only drain
    packets and leaves the counter one behind. -/
theorem displaced (h : Row n xs us) (p : Bool) (hn : 18 ≤ n) (ht : n < 35)
    (hx : G.halt ∉ xs) :
    ∃ m, Pass (table G) (off p) us (replicate m drain) (off p) := by
  induction h with
  | nil => exact ⟨0, .nil _⟩
  | spacer _ ih =>
    obtain ⟨m, hm⟩ := ih hx
    refine ⟨m+1, ?_⟩
    rw [replicate_succ]
    exact (displaced_space G p).append hm
  | letter x _ ih =>
    rw [mem_cons, not_or] at hx
    obtain ⟨m, hm⟩ := ih hx.2
    obtain ⟨l, hl⟩ := broken_block G p x hn ht
    rw [if_neg (Ne.symm hx.1)] at hl
    refine ⟨l+m, ?_⟩
    rw [← replicate_append_replicate]
    exact hl.append hm

/-- A row for a word with the halt symbol once splits around that symbol's
    block. -/
theorem locate (h : Row n xs us) (hc : count G.halt xs = 1) :
    ∃ l r a b, Row n l a ∧ Row n r b ∧ G.halt ∉ l ∧ G.halt ∉ r ∧
      us = a ++ (block G.halt n ++ b) := by
  induction h with
  | nil => cases hc
  | spacer _ ih =>
    obtain ⟨l, r, a, b, hl, hr, h₁, h₂, rfl⟩ := ih hc
    exact ⟨_, _, _, _, .spacer hl, hr, h₁, h₂, rfl⟩
  | @letter x ys vs h ih =>
    by_cases he : x = G.halt
    · subst x
      rw [count_cons_self] at hc
      exact ⟨_, _, _, _, .nil, h, not_mem_nil, count_eq_zero.mp (by omega), rfl⟩
    · rw [count_cons_of_ne he] at hc
      obtain ⟨l, r, a, b, hl, hr, h₁, h₂, rfl⟩ := ih hc
      refine ⟨_, _, _, _, .letter x hl, hr, ?_, h₂, ?_⟩
      · exact fun hz => (mem_cons.mp hz).elim (Ne.symm he) h₁
      · rw [append_assoc]

/-- A row of 18 for a word with the halt symbol exactly once empties. -/
theorem stop (h : Row 18 xs us) (p : Bool) (hc : count G.halt xs = 1) :
    Opt.Halts (table G).tick ⟨phase p, us⟩ := by
  obtain ⟨l, r, a, b, hl, hr, h₁, h₂, rfl⟩ := h.locate hc
  obtain ⟨a', ha', hp⟩ := hl.expand p (Nat.le_refl _) (by decide) h₁
  obtain ⟨i, hi⟩ := broken_block G p G.halt (n := 18) (Nat.le_refl _) (by decide)
  rw [if_pos rfl] at hi
  obtain ⟨m, hm⟩ := hr.displaced p (Nat.le_refl _) (by decide) h₂
  obtain ⟨s, hs⟩ := ha'.displaced p (by decide) (by decide) h₁
  apply Opt.halts_of_reaches (hp.append (hi.append hm)).turn
  apply Opt.halts_of_reaches (hs.reach _)
  rw [replicate_append_replicate, replicate_append_replicate]
  exact halt_drain G _ _

end Utmost.GeneraToCounter.Row
