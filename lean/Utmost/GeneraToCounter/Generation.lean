import Utmost.GeneraToCounter.BlockPass

/-!
# The eighteen passes of one generation

`Row n xs us`: the queue `us` is the word `xs` with every symbol a block of
length `n`, and spacers anywhere between blocks or at either end. Spacers
stay at block boundaries while the rest of the queue grows.

* `Row.expand`: one turn of the queue before the last takes a row of `n` to
  a row of `n + 1` for the same word, with the counter back at the position.
* `Row.split`: the last turn takes a row of 35 to a row of 18 for the next
  generation's word, and the counter to the next generation's position.
* `Row.generation`: so a row of 18 for a word that is not empty and has no
  halt symbol reaches, in at least one step, a row of 18 for the next
  generation.

From `UTMs/Binary14/Generation.lean` of `haskallcurry/UTMs`.
-/

namespace Utmost.GeneraToCounter

open List CounterQueue Item

variable {k : Nat}

/-- The queue is the word in blocks of length `n`, with spacers between
    blocks. -/
inductive Row (n : Nat) : List (Fin k) → List (Item k) → Prop
  | nil : Row n [] []
  | spacer {xs us} : Row n xs us → Row n xs (space :: us)
  | letter (x : Fin k) {xs us} : Row n xs us → Row n (x :: xs) (block x n ++ us)

namespace Row

variable {n : Nat} {xs ys : List (Fin k)} {us vs : List (Item k)}

/-- The word in blocks, with no spacer. -/
theorem start (n : Nat) (xs : List (Fin k)) : Row n xs (xs.flatMap fun x => block x n) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .letter x ih

theorem append (h : Row n xs us) (g : Row n ys vs) : Row n (xs ++ ys) (us ++ vs) := by
  induction h with
  | nil => exact g
  | spacer _ ih => exact .spacer ih
  | letter x _ ih => rw [append_assoc]; exact .letter x ih

theorem nonempty (h : Row n xs us) (hn : 0 < n) (hx : xs ≠ []) : us ≠ [] := by
  cases h with
  | nil => contradiction
  | spacer => simp
  | letter x =>
    intro he
    have := congrArg List.length he
    rw [length_append, length_block, length_nil] at this
    omega

variable {G : Genera k}

theorem expand (h : Row n xs us) (p : Bool) (hn : 18 ≤ n) (ht : n < 35)
    (hx : G.halt ∉ xs) :
    ∃ vs, Row (n+1) xs vs ∧ Pass (table G) (phase p) us vs (phase p) := by
  induction h with
  | nil => exact ⟨[], .nil, .nil _⟩
  | spacer _ ih =>
    obtain ⟨vs, hv, hp⟩ := ih hx
    exact ⟨_, .spacer hv, (GeneraToCounter.spacer G p).append hp⟩
  | letter x _ ih =>
    rw [mem_cons, not_or] at hx
    obtain ⟨vs, hv, hp⟩ := ih hx.2
    exact ⟨_, .letter x hv, (grow G x p hn ht (Ne.symm hx.1)).append hp⟩

theorem split (h : Row 35 xs us) (p : Bool) (hx : G.halt ∉ xs) :
    ∃ vs, Row 18 (G.gen xs p).1 vs ∧
      Pass (table G) (phase p) us vs (phase (G.gen xs p).2) := by
  induction h generalizing p with
  | nil => exact ⟨_, .nil, .nil _⟩
  | spacer _ ih =>
    obtain ⟨vs, hv, hp⟩ := ih p hx
    exact ⟨_, .spacer hv, (GeneraToCounter.spacer G p).append hp⟩
  | @letter x xs us _ ih =>
    rw [mem_cons, not_or] at hx
    obtain ⟨vs, hv, hp⟩ := ih (p ^^ G.odd x) hx.2
    refine ⟨_, ?_, (children G x p (Ne.symm hx.1)).append hp⟩
    show Row 18 ((G.prod x p).1 :: (G.prod x p).2 :: (G.gen xs (p ^^ G.odd x)).1) _
    rw [append_assoc, append_assoc]
    apply Row.letter
    apply Row.letter
    split
    · exact .spacer hv
    · exact hv

theorem to_last {n : Nat} {us : List (Item k)} (h : Row n xs us) (p : Bool) (hn : 18 ≤ n)
    (ht : n ≤ 35) (hx : G.halt ∉ xs) :
    ∃ vs, Row 35 xs vs ∧ Opt.Reaches (table G).tick ⟨phase p, us⟩ ⟨phase p, vs⟩ := by
  by_cases he : n = 35
  · subst n; exact ⟨_, h, .refl _ _⟩
  obtain ⟨u, hu, hp⟩ := h.expand p hn (by omega) hx
  obtain ⟨v, hv, hr⟩ := to_last hu p (by omega) (by omega) hx
  exact ⟨_, hv, hp.turn.trans hr⟩
termination_by 35 - n

/-- One generation, for a word that is not empty and has no halt symbol. -/
theorem generation (h : Row 18 xs us) (p : Bool) (hne : xs ≠ []) (hx : G.halt ∉ xs) :
    ∃ vs, Row 18 (G.gen xs p).1 vs ∧ Opt.Reaches₁ (table G).tick
      ⟨phase p, us⟩ ⟨phase (G.gen xs p).2, vs⟩ := by
  obtain ⟨w, hw, hr⟩ := h.to_last p (Nat.le_refl _) (by decide) hx
  obtain ⟨v, hv, hp⟩ := hw.split p hx
  exact ⟨_, hv, .trans_right hr (hp.cycle (hw.nonempty (by decide) hne))⟩

end Row

end Utmost.GeneraToCounter
