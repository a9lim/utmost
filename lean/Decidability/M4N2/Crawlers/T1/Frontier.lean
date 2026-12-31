import Decidability.M4N2.Crawlers.T1.Shorten

/-!
# Removing blocks at the right frontier of T1

W = 010101 and V = 0111101 interchange in one pass. Two
passes on either block advance the suffix by two passes.
The language (W|V)* 1 Σ* therefore admits passes forever.
A finite derivation of halting or entering this language
also lifts through a W, including when the suffix halts
halfway through a pair of passes.
-/

namespace Decidability.M4N2.Crawlers.T1

inductive Safe : Word → Prop where
  | one : Safe (I :: w)
  | left : Safe w → Safe (W w)
  | right : Safe w → Safe (V w)

theorem Safe.two (s : Safe w) : ∃ x y, Pass w x ∧ Safe x ∧ Pass x y ∧ Safe y := by
  induction s with
  | one => exact ⟨_, _, .one, .one, .one, .one⟩
  | left s ih =>
    obtain ⟨_, _, p, _, q, h⟩ := ih
    exact ⟨_, _, firstW _, .right s, nextV p q, .left h⟩
  | right _ ih =>
    obtain ⟨_, _, p, _, q, h⟩ := ih
    exact ⟨_, _, nextV p q, .left h, firstW _, .right h⟩

inductive Done : Word → Prop where
  | stop : Stop w → Done w
  | safe : Safe w → Done w
  | next : Pass w x → Done x → Done w

variable {w : Word}

theorem Done.lift (d : Done w) : Done (W w) ∧ ∀ v, Pass v w → Done (V v) := by
  induction d with
  | stop s =>
    exact ⟨.next (firstW _) (.stop (stopV s)), fun _ p => .stop (stopV₂ p s)⟩
  | safe s =>
    obtain ⟨_, _, q, h, _⟩ := s.two
    exact ⟨.safe (.left s), fun _ p => .next (nextV p q) (.safe (.left h))⟩
  | next p _ ih =>
    exact ⟨.next (firstW _) (ih.2 _ p), fun _ r => .next (nextV r p) ih.1⟩

theorem Done.unfold (d : Done w) : Stop w ∨ ∃ x, Pass w x ∧ Done x := by
  cases d with
  | stop s => exact .inl s
  | safe s =>
    obtain ⟨_, _, p, h, _⟩ := s.two
    exact .inr ⟨_, p, .safe h⟩
  | next p h => exact .inr ⟨_, p, h⟩

/-- Two passes on 010111w give W followed by the result of a pass on 0w. -/
theorem six (d : Done (O :: w)) : Done (P (P (I :: I :: w))) := by
  refine .next .ten ?_
  rcases d.unfold with s | ⟨_, p, h⟩
  · exact .stop (.turn (.turn (.turn s)))
  exact .next (.turn (.turn (.turn p))) h.lift.1

theorem shorten (i : Fin 2) (h : Done w) (g : Done (O :: w)) :
    Done (P (P (i :: I :: w))) := by
  rcases bit i with rfl | rfl
  · exact h.lift.1
  exact six g

theorem frontier (w : Word) : Done w := by
  generalize he : w.length = m
  induction m using Nat.strongRecOn generalizing w with
  | _ m prev =>
    match w with
    | [] => exact .stop .nil
    | i :: w =>
      rcases bit i with rfl | rfl
      · have go : ∀ i (u : Word), u.length + 1 ≤ w.length → Done (P (P (i :: I :: u))) := by
          intro j u b
          simp only [List.length_cons] at he
          exact shorten j (prev u.length (by omega) u rfl)
            (prev (u.length+1) (by omega) (O :: u) rfl)
        cases summary w with
        | stop s => exact .stop s
        | left p b => exact .next p (go _ _ (by omega))
        | right p _ a =>
          apply Done.next p
          rcases a with s | ⟨_, _, r, b⟩
          · exact .stop s
          exact .next r (go _ _ b)
      exact .safe .one

end Decidability.M4N2.Crawlers.T1
