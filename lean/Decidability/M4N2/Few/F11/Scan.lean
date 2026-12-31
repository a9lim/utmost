/-!
# Left scans for #11

G(w) starts in D reading 11w, nearest cell first. Its right half
is arbitrary. It either settles the machine or enters the right
half in B or C, returning the new left half.

The only nested call is in the rule for 111w, when the inner
scan returns in B.
-/

namespace Decidability.M4N2.Few.F11

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Out (α : Type) where
  | stop
  | b (x : α)
  | c (x : α)
  deriving DecidableEq, Repr

open Out

def zero : Out Word → Out Word
  | stop => stop
  | b x => c (I :: x)
  | c x => b (I :: x)

abbrev base (w : Word) : Out Word := c (O :: I :: I :: I :: I :: w)

inductive Scan : Word → Out Word → Prop where
  | nil : Scan [] stop
  | one : Scan [I] (base [])
  | ten : Scan [I,O] (base [])
  | read : Scan (I :: O :: O :: w) (base w)
  | skip : Scan (I :: O :: w) u → Scan (I :: O :: I :: w) (zero u)
  | z : Scan w u → Scan (O :: w) (zero u)
  | two : Scan [I,I] stop
  | halt : Scan (I :: I :: O :: w) stop
  | end3 : Scan w stop → Scan (I :: I :: I :: w) stop
  | retC : Scan w (c x) → Scan (I :: I :: I :: w) (c (O :: I :: I :: x))
  | retB : Scan w (b x) → Scan x u → Scan (I :: I :: I :: w) (zero u)

abbrev Total := ∀ w, ∃ u, Scan w u

end Decidability.M4N2.Few.F11
