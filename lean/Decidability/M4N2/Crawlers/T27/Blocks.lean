import Decidability.M4N2.Crawlers.T27.Tape

/-!
# Prefix calculations for T27

A and B are the two long prefixes used below. On B x the scan
reduces to T x, whose four innermost pending moves reproduce
themselves when reading H = 11000.
-/

namespace Decidability.M4N2.Crawlers.T27

open Utmost

abbrev Path := Reaches machine
abbrev A (x) := I :: Z (Z x)
abbrev B (x) := V (V (I :: I :: O :: Z x))
abbrev five (x : Word) := V (I :: I :: x)
abbrev eight (x : Word) := V (five x)

abbrev T (x r) := F x (V (U (U (V (U r)))))

theorem four (x r) :
    Path (F (V (I :: O :: O :: x)) r) (D (five x) r) :=
  ⟨27, by cases r <;> rfl⟩

theorem fiveZ (x r) :
    Path (F (five (Z x)) r) (C (Z (Z (I :: I :: x))) r) :=
  ⟨27, by cases r <;> rfl⟩

theorem twoU (x r) :
    Path (C (Z x) (U (U r))) (C (Z (Z (I :: x))) r) :=
  ⟨16, by cases r <;> rfl⟩

theorem turnA (x r) : Path (D (A x) (U r)) (C (Z (Z (P x))) r) :=
  ⟨12, by cases r <;> rfl⟩

theorem turn4 (x r) : Path (D (V (A x)) (U r)) (D (B x) r) :=
  ((fromD _ _).trans (four _ _)).trans (dV _ _)

theorem turn7 (x r) : Path (D (V (V (A x))) (U r)) (D (V (A (H x))) r) :=
  (((fromD _ _).trans (stepU _ _)).trans (fiveZ _ _)).trans
    ((cU _ _).trans (dV _ _))

theorem turn11 (x r) : Path (D (V (B (Z x))) (U r)) (D (V (A (P (I :: I :: O :: Z x)))) r) :=
  (((((fromD _ _).trans (stepU _ _)).trans (stepU _ _)).trans (stepU _ _)).trans
    (fiveZ _ _)).trans (((twoU _ _).trans (cU _ _)).trans (dV _ _))

theorem sixZZ (x r) :
    Path (F (V (V (Z (Z x)))) r) (C (Z (Z (Z (I :: I :: O :: x)))) r) :=
  ((((stepU _ _).trans (four _ _)).trans (fromD _ _)).trans (fiveZ _ _)).trans (cV _ _)

theorem sixZI (x r) : Settles (F (V (V (Z (I :: x)))) r) :=
  Rank.reaches_of_reaches (((stepU _ _).trans (four _ _)).trans (fromD _ _))
    (Rank.reaches_of_reaches ((stepU _ _).trans (stepU _ _)) (halt _ _))

theorem enterB (x r) : Path (F (B x) r) (T x r) :=
  (((((stepU _ _).trans (stepU _ _)).trans (four _ _)).trans (fromD _ _)).trans
    (stepU _ _)).trans (((stepU _ _).trans (stepV _ _)))

theorem tMore (x r) : Path (T (H x) r) (T x (V (U r))) :=
  ⟨25, by cases x <;> rfl⟩

theorem tZero (x r) : Path (T (Z x) r) (D (A (Z (I :: I :: O :: O :: x))) r) :=
  ⟨27, by cases r <;> rfl⟩

theorem tOne (x r) : Path (T (P x) r) (D (A (Z (P (I :: x)))) r) :=
  ⟨33, by cases r <;> rfl⟩

theorem tLast (r) : Path (T [I] r) (D (A (Z (P [I]))) r) :=
  ⟨33, by cases r <;> rfl⟩

theorem all5 (r) : Path (F (five []) r) (C (Z (Z [I,I])) r) :=
  ⟨27, by cases r <;> rfl⟩

theorem tPair (r) : Path (T [I,I] r) (D (B (Z [I,I])) r) :=
  (show Path (T [I,I] r) (F (five []) (V (U (V (U r))))) from ⟨18, rfl⟩).trans
    (((((all5 _).trans (cV _ _)).trans (cU _ _)).trans (dV _ _)).trans (turn4 _ _))

theorem tThree (r) : Settles (T [I,I,I] r) :=
  Rank.reaches_of_reaches
    ((show Path (T [I,I,I] r) (F (V (I :: O :: O :: O :: [I])) (V (U (V (U r)))))
      from ⟨24, rfl⟩).trans (((four _ _).trans (dV _ _)).trans (fromD _ _)))
    (stuck _)

end Decidability.M4N2.Crawlers.T27
