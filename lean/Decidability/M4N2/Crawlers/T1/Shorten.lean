import Decidability.M4N2.Crawlers.T1.Pass

/-!
# One or two passes expose a removable prefix

Write F for a successful pass, F(0w) = 01 Q(w) and
F²(0w) = 01 H(w). Every Q and H starts with a bit and a 1.
Q adds at most two letters, H at most three. Keeping the two
results together deals with a read beyond the last letter
even when it occurs inside the nested rule.
-/

namespace Decidability.M4N2.Crawlers.T1

variable {w x : Word}

def Short (n : Nat) (w : Word) : Prop :=
  Stop w ∨ ∃ i u, Pass w (P (P (i :: I :: u))) ∧ u.length + 1 ≤ n

inductive Summary (w : Word) : Prop where
  | stop : Stop (O :: w) → Summary w
  | left : Pass (O :: w) (P (P (i :: I :: u))) → u.length + 2 ≤ w.length → Summary w
  | right : Pass (O :: w) (P (I :: I :: v)) → v.length ≤ w.length →
      Short w.length (P (I :: I :: v)) → Summary w

theorem Summary.q (h : Summary w) :
    Stop (O :: w) ∨ ∃ i u, Pass (O :: w) (P (i :: I :: u)) ∧ u.length ≤ w.length := by
  cases h with
  | stop s => exact .inl s
  | left p b => exact .inr ⟨O, _, p, by simp only [List.length_cons]; omega⟩
  | right p b _ => exact .inr ⟨I, _, p, b⟩

theorem Summary.h (h : Summary w) :
    Stop (O :: w) ∨ ∃ x, Pass (O :: w) x ∧
      (Stop x ∨ ∃ i u, Pass x (P (i :: I :: u)) ∧ u.length ≤ w.length + 1) := by
  cases h with
  | stop s => exact .inl s
  | left p b =>
    exact .inr ⟨_, p, .inr ⟨I, _, .ten, by simp only [List.length_cons]; omega⟩⟩
  | right p _ a =>
    refine .inr ⟨_, p, ?_⟩
    rcases a with s | ⟨i, u, r, b⟩
    · exact .inl s
    exact .inr ⟨O, _, r, by simp only [List.length_cons]; omega⟩

theorem turn11 (h : Summary w) : Summary (I :: I :: w) := by
  rcases h.q with s | ⟨i, u, p, b⟩
  · exact .stop (.turn s)
  exact .left (.turn p) (by simp only [List.length_cons]; omega)

theorem turn010 (h : Summary w) : Summary (O :: I :: O :: w) := by
  rcases h.h with s | ⟨x, p, s | ⟨i, u, r, b⟩⟩
  · exact .stop (.first s)
  · exact .stop (.second p s)
  exact .left (.twice p r) (by simp only [List.length_cons]; omega)

theorem turn10 (h : Summary (I :: w)) : Summary (I :: O :: w) := by
  refine .right .ten (by simp only [List.length_cons]; omega) ?_
  rcases h.q with s | ⟨i, u, p, b⟩
  · exact .inl (.turn s)
  exact .inr ⟨i, u, .turn p, by simp only [List.length_cons] at *; omega⟩

theorem turn011 (h : Summary w) : Summary (O :: I :: I :: w) := by
  refine .right (.twice .one .one) (by simp) ?_
  rcases h.q with s | ⟨i, u, p, b⟩
  · exact .inl (.turn (.turn s))
  exact .inr ⟨O, _, .turn (.turn p), by simp only [List.length_cons]; omega⟩

theorem summary (w : Word) : Summary w := by
  match w with
  | [] => exact .stop .zero
  | i :: w =>
    rcases bit i with rfl | rfl
    · match w with
      | [] => exact .stop .pair
      | j :: w =>
        rcases bit j with rfl | rfl
        · exact .stop .triple
        match w with
        | [] => exact .stop (.first .nil)
        | k :: w =>
          rcases bit k with rfl | rfl
          · exact turn010 (summary w)
          exact turn011 (summary w)
    match w with
    | [] => exact .right .last (by decide) (.inr ⟨I, [], .turn .last, by decide⟩)
    | j :: w =>
      rcases bit j with rfl | rfl
      · exact turn10 (summary (I :: w))
      exact turn11 (summary w)
termination_by w.length

theorem allPass (w : Word) : Stop w ∨ ∃ x, Pass w x := by
  match w with
  | [] => exact .inl .nil
  | i :: w =>
    rcases bit i with rfl | rfl
    · rcases (summary w).q with s | ⟨_, _, p, _⟩
      · exact .inl s
      exact .inr ⟨_, p⟩
    exact .inr ⟨_, .one⟩

end Decidability.M4N2.Crawlers.T1
