import Decidability.M4N2.Few.F5.EastGlide

/-!
# Where a right scan of #5 first meets the unparsed tail

The boundary may fall just after X or XX. In both cases the next
operation on the tail reduces its cost. Processing a pending 101
preserves the improved bound, including when it starts a new scan.
-/

namespace Decidability.M4N2.Few.F5.East

open Utmost

open Exit Letter

def Bound (n : Nat) : Prop :=
  ∀ {w t}, Scan w t → w.length ≤ n → Good w t

variable {n k : Nat} {r w x : Word} {u t : Exit Word}

theorem Pass.small (p : Pass u t) (ih : Bound n) (le : size u + 1 ≤ n)
    (s : Small k u.val) : Small k t.val := by
  cases p with
  | pass => exact s.pushY
  | again g => exact ((ih g (by exact le)).small s.pushX).flip

theorem Pass.lift {e : Exit Letters} (p : Pass (e.map (pack r)) t)
    (ih : Bound n) (le : size (e.map (pack r)) + 1 ≤ n) :
    Small (cost r) t.val ∨ ∃ f, N e f ∧ t = f.map (pack r) := by
  cases e with
  | b y =>
    cases p
    exact .inr ⟨_, .pass, rfl⟩
  | a y =>
    cases p with
    | again g =>
      rcases ih g le r (X :: y) rfl with s | ⟨f, h, rfl⟩
      · exact .inl s.flip
      · exact .inr ⟨_, .again h, (Exit.map_m r f).symm⟩

theorem Scan.raw (s : Scan w t) (ih : Bound n) (le : w.length ≤ n + 1) :
    Small (cost w) t.val := by
  cases s with
  | first => exact small (by simp [Exit.val, cost, O, I])
  | both => exact (small (cost_lt (by simp))).pushX
  | merge h =>
    have g := ih h (by simp only [X0, List.length_cons] at *; omega)
    exact g.raw.flip.mono (Nat.le_of_lt (cost_lt (by simp [X0])))
  | pass h =>
    have g := ih h (by simp only [Z, List.length_cons] at *; omega)
    exact g.raw.pushY.mono (Nat.le_of_lt (cost_lt (by simp [Z]; omega)))
  | again h f =>
    have g := ih h (by simp only [Z, List.length_cons] at *; omega)
    have j := ih f (by
      have l := h.size_eq
      simp only [size, Z, X0, List.length_cons] at *
      omega)
    exact (j.small g.raw.pushX).flip.mono (Nat.le_of_lt (cost_lt (by simp [Z]; omega)))

theorem Scan.x_end (s : Scan (X0 r) t) (ih : Bound n) (le : r.length + 1 ≤ n) :
    Small (cost r) t.val := by
  rcases split r with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · cases s
  · obtain ⟨_, g, p⟩ := s.stride_inv
    apply p.small ih (by rw [g.size_eq]; exact le)
    exact (ih g (by simp only [List.length_cons] at le; omega)).raw.mono
      (Nat.le_of_lt (cost_lt (by simp)))
  · obtain ⟨_, g, rfl⟩ := s.merge_inv
    -- The merge leaves 00 before the rest of the tail. Consume
    -- these two cells together before comparing costs.
    rcases split w with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩
    · cases g
    · obtain ⟨_, h, p⟩ := g.stride_inv
      simp only [List.length_cons] at le
      apply Small.flip
      apply p.small ih (by rw [h.size_eq]; omega)
      exact (ih h (by omega)).raw.mono (Nat.le_of_lt (cost_lt (by simp; omega)))
    · obtain ⟨_, h, rfl⟩ := g.merge_inv
      have d := ih h (by simp only [X0, List.length_cons] at *; omega)
      exact d.raw.flip.flip.mono (by simp [cost, O, I])

theorem Scan.xx_end (s : Scan (X0 (X0 r)) t) (ih : Bound n) (le : r.length + 3 ≤ n) :
    Small (cost r) t.val := by
  obtain ⟨_, g, p⟩ := s.stride_inv
  apply p.small ih (by rw [g.size_eq]; exact le)
  rcases split r with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · cases g
  · exact (g.x_end ih (by simp only [List.length_cons] at le; omega)).mono
      (Nat.le_of_lt (cost_lt (by simp)))
  · cases g

end Decidability.M4N2.Few.F5.East
