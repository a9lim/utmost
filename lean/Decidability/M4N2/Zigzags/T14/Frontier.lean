import Decidability.M4N2.Zigzags.T14.Wall

/-!
# Every visit of T14 settles

Write G(w) for the claim at any block count. A run of five
or more zeros leads to the marker 01111. That gives G(011w),
then G(0000w), then G(01w), and finally G on every leading zero.
On an initial 1 the effective return shortens the word.
-/

namespace Decidability.M4N2.Zigzags.T14

open Utmost Phase

def Good (w) := ∀ n, Settles (visit n w)

theorem first (w) : Ends u w ∨ ∃ k x, w = zeros k (I :: x) := by
  induction w with
  | nil => exact .inl (fun _ => ⟨0, rfl⟩)
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · rcases ih with a | ⟨k, x, rfl⟩
      · exact .inl a.zero
      · exact .inr ⟨k+1, x, rfl⟩
    exact .inr ⟨0, w, rfl⟩

theorem delayed (k w) (h : ∀ x, Good (O :: ones k (Z x))) :
    Good (zeros (k+1) (I :: w)) := by
  rcases scans w t with a | ⟨x, p⟩
  · exact (a.prefix _).visit
  intro n
  exact Rank.reaches_of_reaches ⟨1, rfl⟩ (Rank.reaches_of_reaches (p.delayed n k) (h x _))

theorem five (w) : Good (zeros 5 w) := by
  rcases first w with h | ⟨k, x, rfl⟩
  · exact h.zero.zero.zero.zero.zero.visit
  exact delayed (k+4) x (fun y => wall_settles (ones k (Z y)))

theorem twoOnes (w) : Good (O :: I :: I :: w) := by
  intro n
  exact Rank.reaches_of_reaches ⟨1, rfl⟩
    (Rank.reaches_of_reaches ((@Scan.one w).delayed n 0) (five w _))

theorem four (w) : Good (zeros 4 w) := by
  rcases first w with h | ⟨k, x, rfl⟩
  · exact h.zero.zero.zero.zero.visit
  exact delayed (k+3) x (fun _ => twoOnes _)

theorem oneOne (w) : Good (O :: I :: w) := delayed 0 w four

theorem initialZero (w) : Good (O :: w) := by
  rcases first w with h | ⟨k, x, rfl⟩
  · exact h.zero.visit
  cases k with
  | zero => exact oneOne x
  | succ k => exact delayed (k+1) x (fun _ => oneOne _)

theorem good (w : Word) : Good w := by
  generalize he : w.length = m
  induction m using Nat.strongRecOn generalizing w with
  | _ m prev =>
    match w with
    | [] => exact Ends.visit (show Ends u [] from fun _ => ⟨0, rfl⟩)
    | i :: w =>
      rcases bit i with rfl | rfl
      · exact initialZero _
      rcases scans w t with a | ⟨x, p⟩
      · exact a.turn.visit
      have l : x.length = w.length := p.size
      have b := prev x.length (by simp only [List.length_cons] at he; omega) x rfl
      intro n
      exact Rank.reaches_of_reaches ⟨1, rfl⟩ (Rank.reaches_of_reaches (p.immediate n) (b _))

theorem nextFront {w x} (p : Scan u w x) (h : Settles (front (O :: x))) :
    Settles (front w) :=
  Rank.reaches_of_reaches ⟨1, rfl⟩ (Rank.reaches_of_reaches p.front h)

theorem front01 (w) : Settles (front (O :: I :: w)) := by
  rcases scans w t with h | ⟨x, p⟩
  · exact h.turn.zero.front
  exact nextFront (.zero (.turn p)) (good x 0)

theorem frontZero (w) : Settles (front (O :: w)) := by
  rcases scans w u with h | ⟨x, p⟩
  · exact h.zero.front
  exact nextFront (.zero p) (front01 x)

theorem frontier (w) : Settles (front w) := by
  rcases scans w u with h | ⟨x, p⟩
  · exact h.front
  exact nextFront p (frontZero x)

end Decidability.M4N2.Zigzags.T14
