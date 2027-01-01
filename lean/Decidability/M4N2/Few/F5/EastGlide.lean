import Decidability.M4N2.Few.F5.EastBlocks

/-!
# The glider at the end of a block prefix in #5

The pattern 0001 slides until it meets another one. Each two zeros
it crosses add an X to the result. If it runs out of complete blocks,
the leftover tail starts at the last zero left by the collision.
-/

namespace Decidability.M4N2.Few.F5.East

open Utmost

open Exit Letter

abbrev slide (w : Word) := Z (one w)

variable {r w x : Word} {u t : Exit Word}

theorem Scan.slide_hit (h : Scan (slide (one w)) t) :
    t = b (Y0 (Z w)) := by
  obtain ⟨_, s, p⟩ := h.stride_inv
  cases s
  cases p
  rfl

theorem Scan.slide_step (h : Scan (slide (zero w)) t) :
    ∃ u, Scan (slide w) u ∧ t = M u := by
  obtain ⟨_, s, p⟩ := h.stride_inv
  cases s
  cases p with
  | again g => exact ⟨_, g, rfl⟩

theorem Scan.slide_pair (h : Scan (slide (X0 w)) t) :
    ∃ u, Scan (slide w) u ∧ t = u.map X0 := by
  obtain ⟨_, s, rfl⟩ := h.slide_step
  obtain ⟨u, g, rfl⟩ := s.slide_step
  exact ⟨_, g, by cases u <;> rfl⟩

theorem Scan.slide_small (h : Scan (slide r) t) : Small (cost r) t.val := by
  induction r generalizing t with
  | nil =>
    obtain ⟨_, s, _⟩ := h.stride_inv
    cases s
  | cons i r ih =>
    have bit : ∀ i : Fin 2, i = O ∨ i = I := by decide
    rcases bit i with rfl | rfl
    · obtain ⟨_, s, rfl⟩ := h.slide_step
      exact ((ih s).flip).mono (Nat.le_of_lt (cost_lt (by simp)))
    · rw [h.slide_hit]
      have lt : cost (O :: r) < cost (I :: r) := by simp [cost, O, I]
      exact (small lt).pushX.pushY

theorem Scan.glide (p : Letters) (h : Scan (slide (zero (pack r p))) t) :
    Small (cost r) t.val ∨ ∃ x, G p x ∧ t = b (pack r x) := by
  induction p generalizing t with
  | nil =>
    obtain ⟨_, s, rfl⟩ := h.slide_step
    exact .inl s.slide_small.flip
  | cons c p ih =>
    cases c with
    | X =>
      obtain ⟨u, s, rfl⟩ := h.slide_pair
      rcases ih s with g | ⟨x, g, rfl⟩
      · exact .inl (by cases u <;> exact g.pushX)
      · exact .inr ⟨_, .more g, rfl⟩
    | Y =>
      obtain ⟨u, s, rfl⟩ := h.slide_pair
      rw [s.slide_hit]
      exact .inr ⟨_, .last, rfl⟩

end Decidability.M4N2.Few.F5.East
