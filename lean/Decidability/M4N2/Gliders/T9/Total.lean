import Decidability.M4N2.Gliders.T9.Bounds

/-!
# Termination or a certified escape for every T9 right scan

The induction proves the bound together with the return. Before
a nested call, check for the translated cycle on the exact word.
-/

namespace Decidability.M4N2.Gliders.T9

open Utmost Mode Tag

def Returns (m w q) := ∃ x, Pass m w q x ∧ Bound q w x

def Ready : Mode → Word → Prop
  | c, w => Ends c w ∨ Returns c w a ∨ Returns c w b
  | g, w => Ends g w ∨ Returns g w r

variable {m : Mode} {v z w x : Word} {p q : Tag}

theorem Ends.before {k y} (h : Ends k y) (f : Word → Word)
    (a : ∀ l, Reaches machine (start m w l) (start k y (f l))) : Ends m w :=
  fun l => Rank.reaches_of_reaches (a l) (h _)

def Smaller (n : Nat) := ∀ m w, measure m w < n → Ready m w

theorem Smaller.inner {n} (prev : Smaller n) (le : measure m (v ++ w) ≤ n)
    (h : Bound p w x) (t : Nested v z m p q (color w)) :
    Ends g x ∨ ∃ y, Pass g x r y ∧ Bound q (v ++ w) (z ++ y) := by
  by_cases nx : color x = cut
  · exact .inl (cut_stop nx)
  rcases prev g x (Nat.lt_of_lt_of_le (h.inner t nx) le) with a | ⟨y, u, b⟩
  · exact .inl a
  · exact .inr ⟨_, u, h.nest t nx b⟩

theorem mainReady (w) (prev : Smaller (measure c w)) : Ready c w := by
  match w with
  | [] => exact .inr (.inl ⟨_, blank, base_bound (w := []) blank_check⟩)
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact .inr (.inl ⟨_, zero, base_bound (w := w) (zero_check _)⟩)
    match w with
    | [] => exact .inr (.inr ⟨_, single, base_bound (w := []) single_check⟩)
    | j :: w =>
      rcases bit j with rfl | rfl
      · rcases prev c w (first_lt (first10_check _)) with h | ⟨x, p, a⟩ | ⟨x, p, a⟩
        · exact .inl (h.before (I :: O :: ·) (first10 w))
        · exact .inr (.inr ⟨_, p.tenA, a.direct (tenA_check _)⟩)
        rcases prev.inner (Nat.le_refl _) a (tenB_check _) with h | ⟨y, t, b⟩
        · exact .inl (h.before id p.tenB)
        · exact .inr (.inl ⟨_, fun l => (p.tenB l).trans (t l), b⟩)
      rcases prev c w (first_lt (first11_check _)) with h | ⟨x, p, a⟩ | ⟨x, p, a⟩
      · exact .inl (h.before (O :: O :: ·) (first11 w))
      · exact .inr (.inl ⟨_, p.elevenA, a.direct (elevenA_check _)⟩)
      · exact .inr (.inl ⟨_, p.elevenB, a.direct (elevenB_check _)⟩)

theorem auxReady (w) (prev : Smaller (measure g w)) : Ready g w := by
  by_cases nw : color w = cut
  · exact .inl (cut_stop nw)
  match w with
  | [] => exact .inr ⟨_, emptyG, base_bound (w := []) emptyG_check⟩
  | i :: w =>
    rcases bit i with rfl | rfl
    · rcases prev c w (first_lt (firstG0_check _)) with h | ⟨x, p, a⟩ | ⟨x, p, a⟩
      · exact .inl (h.before (I :: O :: I :: O :: O :: ·) (firstG0 w))
      · rcases prev.inner (Nat.le_refl _) a (gZeroA_check _ nw) with h | ⟨y, t, b⟩
        · exact .inl (h.before (O :: ·) p.gZeroA)
        · exact .inr ⟨_, p.gAfterA t, b⟩
      · rcases prev.inner (Nat.le_refl _) a (gZeroB_check _ nw) with h | ⟨y, t, b⟩
        · exact .inl (h.before (I :: O :: O :: ·) p.gZeroB)
        · exact .inr ⟨_, p.gAfterB t, b⟩
    rcases prev c w (first_lt (firstG1_check _)) with h | ⟨x, p, a⟩ | ⟨x, p, a⟩
    · exact .inl (h.before (O :: O :: I :: O :: O :: ·) (firstG1 w))
    · exact .inr ⟨_, p.gOneA, a.direct (gOneA_check _)⟩
    · exact .inr ⟨_, p.gOneB, a.direct (gOneB_check _)⟩

theorem ready (m w) : Ready m w := by
  generalize he : measure m w = n
  induction n using Nat.strongRecOn generalizing m w with
  | _ n prev =>
    have a : Smaller (measure m w) :=
      fun q x h => prev _ (he ▸ h) q x rfl
    cases m with
    | c => exact mainReady _ a
    | g => exact auxReady _ a

end Decidability.M4N2.Gliders.T9
