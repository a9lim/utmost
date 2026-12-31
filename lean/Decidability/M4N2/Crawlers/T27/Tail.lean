import Decidability.M4N2.Crawlers.T27.Blocks

/-!
# Reading up to an unexamined suffix

When a scan asks for a bit of the suffix e, the outer induction
handles that request. At the physical end of the tape we instead
use the three exact calculations for T on one, two or three ones.

Of the possible T returns only the third family carries a counter,
the number of copies of H before P.
-/

namespace Decidability.M4N2.Crawlers.T27

open Utmost

/-- The contexts above a solved right word or the restart L. -/
inductive Above : Word → Prop where
  | solved {r} : (∀ x, Settles (C x r)) → (∀ x, Settles (D x r)) → Above r
  | blank : Above L
  | u {r} : Above r → Above (U r)
  | v {r} : Above r → Above (V r)

/-- A scan can request a new cell with zero, one or two bits buffered. -/
def Boundary (e : Word) : Prop :=
  e = [] ∨ ∀ r, Above r →
    Settles (F e r) ∧ Settles (F (I :: e) r) ∧ Settles (F (I :: O :: e) r)

inductive Tail (e : Word) : Word → Prop where
  | one : Tail e (I :: e)
  | two : Tail e (I :: I :: e)
  | three : Tail e (V e)
  | zero (x) : Tail e (Z x)
  | single (x) : Tail e (P x)
  | more {x} : Tail e x → Tail e (H x)

def train : Nat → Word → Word
  | 0, x => P x
  | n+1, x => H (train n x)

theorem tail_train (e n x) : Tail e (train n x) := by
  induction n with
  | zero => exact .single _
  | succ _ h => exact .more h

structure Short (r : Word) : Prop where
  a : ∀ x, Settles (D (A (Z x)) r)
  b : ∀ x, Settles (D (B (Z x)) r)
  s : ∀ n x, Settles (D (V (A (train n x))) r)

variable {r x e : Word}

theorem Short.more (h : Short r) : Short (V (U r)) :=
  ⟨fun _ => Rank.reaches_of_reaches ((dV _ _).trans (turn4 _ _)) (h.b _),
   fun _ => Rank.reaches_of_reaches ((dV _ _).trans (turn11 _ _)) (h.s 0 _),
   fun n _ => Rank.reaches_of_reaches ((dV _ _).trans (turn7 _ _)) (h.s (n+1) _)⟩

theorem Short.scan (h : Short r) (a : Above r) (b : Boundary e) (t : Tail e x) :
    Settles (T x r) := by
  induction t generalizing r with
  | one =>
    rcases b with rfl | b
    · exact Rank.reaches_of_reaches (tLast _) (h.a _)
    exact (b _ a.u.v.u.u.v).2.1
  | two =>
    rcases b with rfl | b
    · exact Rank.reaches_of_reaches (tPair _) (h.b _)
    exact Rank.reaches_of_reaches (stepU _ _) (b _ a.u.v.u.u.v.u).1
  | three =>
    rcases b with rfl | b
    · exact tThree _
    exact Rank.reaches_of_reaches (stepU _ _) (b _ a.u.v.u.u.v.u).2.1
  | zero => exact Rank.reaches_of_reaches (tZero _ _) (h.a _)
  | single => exact Rank.reaches_of_reaches (tOne _ _) (h.a _)
  | more _ ih => exact Rank.reaches_of_reaches (tMore _ _) (ih h.more a.u.v)

theorem tStep (x r) : Path (T (train 1 x) r) (D (B (Z (P (I :: x)))) r) :=
  (((tMore _ _).trans (tOne _ _)).trans (dV _ _)).trans (turn4 _ _)

abbrev extend (x : Word) := I :: I :: O :: Z (P (I :: x))

theorem tTrain (n x r) :
    Path (T (train (n+2) x) r) (D (V (A (train n (extend x)))) r) := by
  induction n generalizing r with
  | zero => exact (((tMore _ _).trans (tStep _ _)).trans (dV _ _)).trans (turn11 _ _)
  | succ _ ih => exact (((tMore _ _).trans (ih _)).trans (dV _ _)).trans (turn7 _ _)

end Decidability.M4N2.Crawlers.T27
