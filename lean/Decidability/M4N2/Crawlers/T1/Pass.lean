/-!
# Leftward passes for crawler T1

At a B on 0, write the left word nearest first. A pass starts
with 01w there and either halts or goes on to the right in B
with 01x on the left. The nested rule calls the pass twice.
-/

namespace Decidability.M4N2.Crawlers.T1

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev P (w : Word) := O :: I :: w
abbrev W (w : Word) := P (P (P w))
abbrev V (w : Word) := P (I :: I :: I :: P w)

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Pass : Word → Word → Prop where
  | one : Pass (I :: w) (I :: I :: w)
  | last : Pass [O,I] [O,I,I,I]
  | ten : Pass (P (O :: w)) (P (I :: I :: w))
  | turn : Pass (O :: w) x → Pass (P (I :: w)) (P x)
  | twice : Pass w x → Pass x y → Pass (O :: P w) (P y)

inductive Stop : Word → Prop where
  | nil : Stop []
  | zero : Stop [O]
  | pair : Stop [O,O]
  | triple : Stop (O :: O :: O :: w)
  | turn : Stop (O :: w) → Stop (P (I :: w))
  | first : Stop w → Stop (O :: P w)
  | second : Pass w x → Stop x → Stop (O :: P w)

variable {w x y : Word}

theorem firstW (w) : Pass (W w) (V w) := .ten

theorem nextV (p : Pass w x) (q : Pass x y) : Pass (V w) (W y) :=
  .turn (.turn (.twice p q))

theorem stopV (p : Stop w) : Stop (V w) := .turn (.turn (.first p))

theorem stopV₂ (p : Pass w x) (q : Stop x) : Stop (V w) := .turn (.turn (.second p q))

end Decidability.M4N2.Crawlers.T1
