/-!
# Left scans of #36

Start in A on 11w, with the current cell first. On reaching the
unprocessed right tape, the left word is 101x in C, 0101x in D,
or 10101x in A. Store just x. Processing a waiting 1 cycles the
three return types and prepends 101 on the passage from A to C.
-/

namespace Decidability.M4N2.Narrow.N36

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (w : Word) : Word := I :: O :: I :: w

inductive Phase where
  | c | d | a

inductive Out where
  | stop
  | ret (q : Phase) (x : Word)

open Phase Out

def tick : Out → Out
  | stop => stop
  | ret c x => ret d x
  | ret d x => ret a x
  | ret a x => ret c (P x)

inductive Scan : Word → Out → Prop where
  | nil : Scan [] (ret c [])
  | zero : Scan (O :: w) (ret c w)
  | done : Scan w stop → Scan (I :: w) stop
  | halt : Scan w (ret a x) → Scan (I :: w) stop
  | back : Scan w (ret d x) → Scan (I :: w) (ret c (O :: I :: x))
  | nest : Scan w (ret c x) → Scan x u → Scan (I :: w) (tick (tick u))

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

end Decidability.M4N2.Narrow.N36
