import Utmost.Simulation

/-!
# Genera Tag, modulus 2, productions of length two

A Genera Tag system (ais523, <https://esolangs.org/wiki/Genera_Tag>) rewrites
a whole word in one *generation*. It keeps a position, here a bit. Each
symbol of the word, in order, is replaced by the production it has at the
current position, and then moves the position on if its width is odd. The
position at the end of a generation is the position at the start of the
next.

This file has the one case that Grill Tag simulates: positions modulo 2 and
every production exactly two symbols long, so the word doubles at every
generation. A 2-tag system is the wider case where every symbol has odd
width and the production at position 1 is empty; cutting its productions
down to two symbols is a translation, not part of this model.

One symbol is the halt symbol. The system halts when a generation's word
contains it. The simulation by Grill Tag needs it to appear once and no
more, in the first generation that has it, and not in the start word; that
is `Normal`.
-/

namespace Utmost

/-- A Genera Tag system with positions modulo 2 and productions of length
    two, over the symbols `Fin k`. -/
structure Genera (k : Nat) where
  /-- Whether the symbol's width is odd, so that it moves the position on. -/
  odd : Fin k → Bool
  /-- The production of a symbol at a position. -/
  prod : Fin k → Bool → Fin k × Fin k
  /-- The halt symbol. -/
  halt : Fin k

namespace Genera

variable {k : Nat}

/-- One generation from the position `p`: the new word, and the position
    after the last symbol. -/
def gen (G : Genera k) : List (Fin k) → Bool → List (Fin k) × Bool
  | [], p => ([], p)
  | y :: w, p =>
    let r := gen G w (p ^^ G.odd y)
    ((G.prod y p).1 :: (G.prod y p).2 :: r.1, r.2)

/-- A word and the position at which its first symbol will be read. -/
structure Config (k : Nat) where
  word : List (Fin k)
  pos : Bool
  deriving DecidableEq, Repr

/-- One generation. -/
def step (G : Genera k) (c : Config k) : Config k :=
  ⟨(G.gen c.word c.pos).1, (G.gen c.word c.pos).2⟩

/-- The start configuration on the word `w`: position 0. -/
def init (w : List (Fin k)) : Config k := ⟨w, false⟩

/-- Some generation's word contains the halt symbol. -/
def Halts (G : Genera k) (w : List (Fin k)) : Prop :=
  ∃ n, G.halt ∈ (iter G.step n (init w)).word

/-- The start words on which the halt symbol behaves: the word is not empty
    and has no halt symbol, and the first generation that has one has exactly
    one. Nothing is asked of later generations. -/
structure Normal (G : Genera k) (w : List (Fin k)) : Prop where
  ne_nil : w ≠ []
  start : G.halt ∉ w
  single : ∀ n, (∀ i, i < n → G.halt ∉ (iter G.step i (init w)).word) →
    (iter G.step n (init w)).word.count G.halt ≤ 1

end Genera

end Utmost
