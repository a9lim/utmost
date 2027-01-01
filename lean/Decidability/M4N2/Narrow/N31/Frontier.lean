import Decidability.M4N2.Narrow.N31.Scan

/-!
# Termination at the left frontier of #31

On blank, D leaves a 1 and moves left to B. C leaves two 1s
in two steps. The scan on that pair always returns D. A return
in B already has a leading 1. Thus it suffices to induct on
the measure of the word after this 1, which a C or D return of
the scan on `1 0 w`, or the pair, lowers.
-/

namespace Decidability.M4N2.Narrow.N31

open Utmost

def Front (w : Word) : Prop := Settles (exit 1 [] w)

theorem front_one (w) : Front (I :: w) := by
  generalize he : measure w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have ih := fun z (h : measure z < measure w) => prev _ (he ▸ h) z rfl
    match w with
    | [] => exact Rank.reaches_of_reaches ⟨3, rfl⟩ (glider [O, I])
    | i :: w =>
      rcases bit i with rfl | rfl
      · rcases sound (I :: O :: w) with h | ⟨q, y, p, h⟩
        · exact h []
        · refine Rank.reaches_of_reaches (h []) ?_
          match q, p with
          | ⟨0, hq⟩, p =>
            have none : ∀ (q : Fin 3) i j, q.val = 0 → credit q (c1 i) j = 0 := by decide
            have b : 0 < credit ⟨0, hq⟩ (c1 (color (O :: w))) (color y) := p.bound.1
            rw [none ⟨0, hq⟩ _ _ rfl] at b
            exact absurd b (Nat.lt_irrefl 0)
          | ⟨1, _⟩, p => exact Rank.reaches_of_reaches ⟨8, rfl⟩ (ih _ (c_lt p.bound))
          | ⟨2, _⟩, p => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (ih _ (d_lt p.bound))
      · exact Rank.reaches_of_reaches ⟨6, rfl⟩ (ih _ (pair_lt w))

theorem frontier (w) : Front w := by
  rcases sound w with h | ⟨q, y, p, h⟩
  · exact h []
  · refine Rank.reaches_of_reaches (h []) ?_
    match q, p with
    | ⟨0, _⟩, p =>
      obtain ⟨t, rfl⟩ := p.b_head
      exact front_one t
    | ⟨1, _⟩, _ => exact Rank.reaches_of_reaches ⟨8, rfl⟩ (front_one _)
    | ⟨2, _⟩, _ => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (front_one _)

end Decidability.M4N2.Narrow.N31
