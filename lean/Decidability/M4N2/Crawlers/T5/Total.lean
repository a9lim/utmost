import Decidability.M4N2.Crawlers.T5.Bounds

/-!
# Termination and return types of the T5 scans

T first runs F. At a B return it uses A to find the next 1.
G on 0 can call T on the result of a smaller G. These two
nested calls are where the credit on a return is used.
-/

namespace Decidability.M4N2.Crawlers.T5

open Utmost Mode Tag

def Returns (m w q) := ∃ x, Pass m w q x ∧ Bound m q w x

def Ready : Mode → Word → Prop
  | f, w => Ends f w ∨ Returns f w b ∨ Returns f w d
  | g, w => Ends g w ∨ Returns g w z ∨ Returns g w o
  | t, w => Ends t w ∨ Returns t w z ∨ Returns t w o
  | a, w => Ends a w ∨ Returns a w b

theorem Ends.before {m w k y} (h : Ends k y) (u : Word → Word)
    (r : ∀ l, Reaches machine (start m w l) (start k y (u l))) : Ends m w :=
  fun l => Rank.reaches_of_reaches (r l) (h _)

def Smaller (n : Nat) := ∀ m w, measure m w < n → Ready m w

theorem scanF (w) (prev : Smaller (measure f w)) : Ready f w := by
  match w with
  | [] => exact .inl (fun _ => ⟨1, rfl⟩)
  | i :: w =>
    rcases bit i with rfl | rfl
    · match w with
      | [] => exact .inl (fun _ => ⟨1, rfl⟩)
      | j :: w =>
        rcases bit j with rfl | rfl
        · rcases prev g w (first_lt (first00_check _)) with h | ⟨x, p, a⟩ | ⟨x, p, a⟩
          · exact .inl (h.before (I :: ·) (first00 w))
          · exact .inr (.inl ⟨_, p.zerosZ, a.direct (zerosZ_check _)⟩)
          exact .inr (.inl ⟨_, p.zerosO, a.direct (zerosO_check _)⟩)
        rcases prev f w (first_lt (first01_check _)) with h | ⟨x, p, a⟩ | ⟨x, p, a⟩
        · exact .inl (h.before (I :: I :: ·) (first01 w))
        · exact .inr (.inl ⟨_, p.pairB, a.direct (pairB_check _)⟩)
        exact .inr (.inr ⟨_, p.pairD, a.direct (pairD_check _)⟩)
    match w with
    | [] => exact .inr (.inl ⟨_, .last, base_bound (w := []) last_check⟩)
    | j :: w =>
      rcases bit j with rfl | rfl
      · exact .inr (.inl ⟨_, .ten, base_bound (w := w) (ten_check _)⟩)
      exact .inr (.inr ⟨_, .eleven, base_bound (w := w) (eleven_check _)⟩)

theorem scanG (w) (prev : Smaller (measure g w)) : Ready g w := by
  match w with
  | [] => exact .inl (fun _ => ⟨0, rfl⟩)
  | i :: w =>
    rcases bit i with rfl | rfl
    · rcases prev g w (first_lt (firstG0_check _)) with h | ⟨x, p, _⟩ | ⟨x, p, e⟩
      · exact .inl (h.before (O :: ·) (firstG0 w))
      · exact .inl p.gStop
      rcases prev t x (e.inner (gZero_lt _)) with h | ⟨y, r, d⟩ | ⟨y, r, d⟩
      · exact .inl (h.before (I :: ·) p.gZero)
      · exact .inr (.inr ⟨_, p.gAfterZ r, e.nest (gAfterZ_check _) d⟩)
      exact .inr (.inr ⟨_, p.gAfterO r, e.nest (gAfterO_check _) d⟩)
    rcases prev t w (first_lt (firstG1_check _)) with h | ⟨x, p, e⟩ | ⟨x, p, e⟩
    · exact .inl (h.before id (firstG1 w))
    · exact .inr (.inl ⟨_, p.gOne, e.direct (gOneZ_check _)⟩)
    exact .inr (.inr ⟨_, p.gOne, e.direct (gOneO_check _)⟩)

theorem scanT (w) (prev : Smaller (measure t w)) : Ready t w := by
  rcases prev f w (first_lt (firstT_check _)) with h | ⟨x, p, e⟩ | ⟨x, p, e⟩
  · exact .inl (fun l => h (I :: O :: l))
  · rcases prev a x (e.inner (tB_lt _)) with h | ⟨y, r, d⟩
    · exact .inl (h.before id p.tB)
    exact .inr (.inr ⟨_, fun l => (p.tB l).trans (r l), e.nest (tB_check _) d⟩)
  exact .inr (.inl ⟨_, p.tD, e.direct (tD_check _)⟩)

theorem scanA (w) (prev : Smaller (measure a w)) : Ready a w := by
  match w with
  | [] => exact .inl (fun _ => ⟨0, rfl⟩)
  | i :: w =>
    rcases bit i with rfl | rfl
    · rcases prev a w (first_lt (firstA_check _)) with h | ⟨x, p, e⟩
      · exact .inl (h.before (I :: ·) (firstA w))
      exact .inr ⟨_, p.auxZero, e.direct (auxZero_check _)⟩
    exact .inr ⟨_, .auxOne, base_bound (w := w) (auxOne_check _)⟩

theorem ready (m w) : Ready m w := by
  generalize he : measure m w = n
  induction n using Nat.strongRecOn generalizing m w with
  | _ n prev =>
    have h : Smaller (measure m w) := fun q x e => prev _ (he ▸ e) q x rfl
    cases m with
    | f => exact scanF _ h
    | g => exact scanG _ h
    | t => exact scanT _ h
    | a => exact scanA _ h

end Decidability.M4N2.Crawlers.T5
