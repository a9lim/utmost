import Decidability.M4N2.Crawlers.T8.Bounds

/-!
# Termination and return types of the T8 scans

The first recursive call always takes a proper suffix. A second
call, on the word returned by F, uses the credit in its table entry.
P either ends the computation or returns in B with 0101 restored.
-/

namespace Decidability.M4N2.Crawlers.T8

open Utmost Mode Tag

theorem bU (x r) : Reaches machine (finish b x (U r)) (finish b (U x) r) :=
  (b0 _ _).trans (c1 _ _)
theorem cU (x r) : Reaches machine (finish c x (U r)) (start p x (Z (Z r))) :=
  (c0 _ _).trans (d1 _ _)
theorem dU (x r) : Reaches machine (finish d x (U r)) (finish b (U (T x)) r) :=
  (d0 _ _).trans (c1 _ _)
theorem bV (x r) : Reaches machine (finish b x (V r)) (finish b (U (I :: x)) r) :=
  (b1 _ _).trans (bU _ _)
theorem cV (x r) : Reaches machine (finish c x (V r)) (finish b (U (U x)) r) :=
  (c1 _ _).trans (bU _ _)

theorem Pass.resume {x y} (h : Pass p x b y) (r) :
    Reaches machine (start p x (Z (Z r))) (finish d y r) :=
  (h _).trans ((b0 _ _).trans (c0 _ _))

theorem Pass.dV {w x y} (h : Pass f w d x) (g : Pass p x b y) (r) :
    Reaches machine (start f w (V r)) (finish b (U (T y)) r) :=
  (h _).trans ((d1 _ _).trans ((g.resume _).trans (dU _ _)))

def Returns (m w q) := ∃ x, Pass m w q x ∧ Bound m q w x

def Ready : Mode → Word → Prop
  | f, w => Ends f w ∨ Returns f w b ∨ Returns f w c ∨ Returns f w d
  | j, w => Ends j w ∨ Returns j w b ∨ Returns j w c ∨ Returns j w d
  | p, w => Ends p w ∨ Returns p w b

def Smaller (n : Nat) := ∀ m w, cost w < n → Ready m w

theorem scanF (w) (prev : Smaller (cost w)) : Ready f w := by
  match w with
  | [] => exact .inl (fun _ => ⟨3, rfl⟩)
  | i :: w =>
    rcases bit i with rfl | rfl
    · match w with
      | [] => exact .inl (fun _ => ⟨3, rfl⟩)
      | k :: w =>
        rcases bit k with rfl | rfl
        · exact .inl (fun _ => ⟨3, rfl⟩)
        match w with
        | [] => exact .inr (.inl ⟨_, lastF, base_bound (w := []) lastF_check⟩)
        | k :: w =>
          rcases bit k with rfl | rfl
          · exact .inr (.inl ⟨_, baseF w, base_bound (w := w) (baseF_check _)⟩)
          have lt := Nat.lt_trans (smaller w I)
            (Nat.lt_trans (smaller (I :: w) I) (smaller (T w) O))
          rcases prev f w lt with e | ⟨x, h, a⟩ | ⟨x, h, a⟩ | ⟨x, h, a⟩
          · exact .inl (fun r => Rank.reaches_of_reaches (f011 w r) (e _))
          · exact .inr (.inl ⟨_, fun r => (f011 w r).trans ((h _).trans (bV _ _)),
              a.direct (f011B_check _)⟩)
          · exact .inr (.inl ⟨_, fun r => (f011 w r).trans ((h _).trans (cV _ _)),
              a.direct (f011C_check _)⟩)
          rcases prev p x (a.inner (f011D_lt _)) with e | ⟨y, g, u⟩
          · exact .inl (fun r => Rank.reaches_of_reaches
              ((f011 w r).trans ((h _).trans (d1 _ _))) (e _))
          exact .inr (.inl ⟨_, fun r => (f011 w r).trans (h.dV g r),
            a.nest (f011D_check _) u⟩)
    rcases prev j w (smaller w I) with e | ⟨x, h, a⟩ | ⟨x, h, a⟩ | ⟨x, h, a⟩
    · exact .inl (fun r => Rank.reaches_of_reaches (f1 w r) (e _))
    · exact .inr (.inl ⟨_, fun r => (f1 w r).trans (h r), a.direct (f1B_check _)⟩)
    · exact .inr (.inr (.inl ⟨_, fun r => (f1 w r).trans (h r), a.direct (f1C_check _)⟩))
    exact .inr (.inr (.inr ⟨_, fun r => (f1 w r).trans (h r), a.direct (f1D_check _)⟩))

theorem scanJ (w) (prev : Smaller (cost w)) : Ready j w := by
  match w with
  | [] => exact .inl (fun _ => ⟨0, rfl⟩)
  | i :: w =>
    rcases bit i with rfl | rfl
    · rcases prev j w (smaller w O) with e | ⟨x, h, a⟩ | ⟨x, h, a⟩ | ⟨x, h, a⟩
      · exact .inl (fun r => Rank.reaches_of_reaches (j0 w r) (e _))
      · exact .inr (.inr (.inl ⟨_, fun r => (j0 w r).trans ((h _).trans (b0 _ _)),
          a.direct (j0B_check _)⟩))
      · exact .inr (.inr (.inr ⟨_, fun r => (j0 w r).trans ((h _).trans (c0 _ _)),
          a.direct (j0C_check _)⟩))
      exact .inr (.inr (.inl ⟨_, fun r => (j0 w r).trans ((h _).trans (d0 _ _)),
        a.direct (j0D_check _)⟩))
    rcases prev f w (smaller w I) with e | ⟨x, h, a⟩ | ⟨x, h, a⟩ | ⟨x, h, a⟩
    · exact .inl (fun r => e (U r))
    · exact .inr (.inl ⟨_, fun r => (h (U r)).trans (bU _ _), a.direct (j1B_check _)⟩)
    · rcases prev p x (a.inner (j1C_lt _)) with e | ⟨y, g, u⟩
      · exact .inl (fun r => Rank.reaches_of_reaches ((h (U r)).trans (cU _ _)) (e _))
      exact .inr (.inr (.inr ⟨_, fun r => (h (U r)).trans ((cU _ _).trans (g.resume r)),
        a.nest (j1C_check _) u⟩))
    exact .inr (.inl ⟨_, fun r => (h (U r)).trans (dU _ _), a.direct (j1D_check _)⟩)

theorem scanP (w) (prev : Smaller (cost w)) : Ready p w := by
  match w with
  | [] => exact .inr ⟨_, lastP, base_bound (w := []) lastP_check⟩
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact .inr ⟨_, baseP w, base_bound (w := w) (baseP_check _)⟩
    rcases prev f w (smaller w I) with e | ⟨x, h, a⟩ | ⟨x, h, a⟩ | ⟨x, h, a⟩
    · exact .inl (fun r => e (V (U r)))
    · exact .inr ⟨_, fun r => (h (V (U r))).trans ((bV _ _).trans (bU _ _)),
        a.direct (p1B_check _)⟩
    · exact .inr ⟨_, fun r => (h (V (U r))).trans ((cV _ _).trans (bU _ _)),
        a.direct (p1C_check _)⟩
    rcases prev p x (a.inner (p1D_lt _)) with e | ⟨y, g, u⟩
    · exact .inl (fun r => Rank.reaches_of_reaches ((h (V (U r))).trans (d1 _ _)) (e _))
    exact .inr ⟨_, fun r => (h.dV g (U r)).trans (bU _ _), a.nest (p1D_check _) u⟩

theorem ready (m w) : Ready m w := by
  generalize he : cost w = n
  induction n using Nat.strongRecOn generalizing m w with
  | _ n prev =>
    have h : Smaller (cost w) := fun q x e => prev _ (he ▸ e) q x rfl
    cases m with
    | f => exact scanF _ h
    | j => exact scanJ _ h
    | p => exact scanP _ h

end Decidability.M4N2.Crawlers.T8
