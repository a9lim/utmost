import Decidability.M4N2.Crawlers.T27.Tail

/-!
# Further pairs of ones and the right blank end

The T returns are part of a larger family closed under U. This
closure handles any number of extra leading pairs in a B scan.
At the right end, a restart on B (train (n+2) x) comes back to
B (train n y). The arbitrary suffix may grow.
-/

namespace Decidability.M4N2.Crawlers.T27

open Utmost

structure Orbit (r : Word) : Prop extends Short r where
  c : ∀ x, Settles (C (Z (Z (P x))) r)
  d : ∀ x, Settles (D (A (P x)) r)
  a4 : ∀ x, Settles (D (V (A (Z x))) r)
  b11 : ∀ x, Settles (D (V (B (Z x))) r)
  a7 : ∀ n x, Settles (D (V (V (A (train n x)))) r)
  b8 : ∀ n x, Settles (D (B (train n x)) r)

variable {r : Word}

theorem orbitTrain (h : Orbit r) (n x) : Settles (D (B (train n x)) (U r)) := by
  apply Rank.reaches_of_reaches ((fromD _ _).trans (enterB _ _))
  match n with
  | 0 => exact Rank.reaches_of_reaches ((tOne _ _).trans (dV _ _)) (h.a4 _)
  | 1 => exact Rank.reaches_of_reaches ((tStep _ _).trans (dV _ _)) (h.b11 _)
  | n+2 => exact Rank.reaches_of_reaches ((tTrain n _ _).trans (dV _ _)) (h.a7 n _)

theorem Orbit.next (h : Orbit r) : Orbit (U r) where
  a _ := Rank.reaches_of_reaches (turnA _ _) (h.c _)
  b _ := Rank.reaches_of_reaches
    ((((fromD _ _).trans (enterB _ _)).trans (tZero _ _)).trans (dV _ _)) (h.a4 _)
  s n _ := Rank.reaches_of_reaches (turn4 _ _) (h.b8 n _)
  c _ := Rank.reaches_of_reaches (cU _ _) (h.d _)
  d _ := Rank.reaches_of_reaches (turnA _ _) (h.c _)
  a4 _ := Rank.reaches_of_reaches (turn4 _ _) (h.b _)
  b11 _ := Rank.reaches_of_reaches (turn11 _ _) (h.s 0 _)
  a7 n _ := Rank.reaches_of_reaches (turn7 _ _) (h.s (n+1) _)
  b8 := orbitTrain h

theorem restartL (x) : Path (D x L) (F (I :: I :: x) L) := ⟨8, rfl⟩

theorem aL (x) : Settles (D (A x) L) :=
  Rank.reaches_of_reaches (show Path (D (A x) L) (D (P (P x)) L) from ⟨21, rfl⟩) (dL _)

theorem a4L (x) : Settles (D (V (A x)) L) :=
  Rank.reaches_of_reaches ((restartL _).trans (sixZZ _ _)) (cL _)

theorem a7L (x) : Settles (D (V (V (A x))) L) :=
  Rank.reaches_of_reaches
    (((((restartL _).trans (stepU _ _)).trans (stepU _ _)).trans (fiveZ _ _)).trans
      (twoU _ _)) (cL _)

theorem b11L (x) : Settles (D (V (B x)) L) :=
  Rank.reaches_of_reaches (restartL _)
    (Rank.reaches_of_reaches (((stepU _ _).trans (stepU _ _)).trans
      ((stepU _ _).trans (stepU _ _)))
      (Rank.reaches_of_reaches (((fiveZ _ _).trans (twoU _ _)).trans (twoU _ _)) (cL _)))

theorem trainL (n : Nat) (x) : Settles (D (B (train n x)) L) := by
  apply Rank.reaches_of_reaches ((fromL _).trans (enterB _ _))
  match n with
  | 0 => exact Rank.reaches_of_reaches ((tOne _ _).trans (turnA _ _)) (cL _)
  | 1 =>
    exact Rank.reaches_of_reaches
      ((((tStep _ _).trans (fromD _ _)).trans (enterB _ _)).trans
        ((tZero _ _).trans (dV _ _))) (a4L _)
  | n+2 => exact Rank.reaches_of_reaches ((tTrain n _ _).trans (turn4 _ _)) (trainL n _)

theorem orbitL : Orbit L where
  a _ := aL _
  b _ := Rank.reaches_of_reaches
    ((((fromL _).trans (enterB _ _)).trans (tZero _ _)).trans (turnA _ _)) (cL _)
  s _ _ := a4L _
  c _ := cL _
  d _ := aL _
  a4 _ := a4L _
  b11 _ := b11L _
  a7 _ _ := a7L _
  b8 := trainL

end Decidability.M4N2.Crawlers.T27
