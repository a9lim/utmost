import Utmost.GrillTag

/-!
# Grill Tag on spaced words and on programs of a given weight

A machine need not simulate every Grill Tag program on every word to be
universal: it is enough to be right on the programs and words that the
translation from Turing machines produces (`Utmost/GeneraToGrill.lean`).
Two things are true of those and are used here.

- **The word is spaced**: every `1` is followed by a `0`. A translated word
  is made of blocks of zeros and of grills, and a grill is `0 (1 0)^n`, so
  this holds at the start, and a step of Grill Tag keeps it, since all it
  appends is a grill. On a spaced word the step after a `1` always reads a
  `0` and does nothing, so a machine may treat the pair `1 0` as one cell.
- **One run is free**: there is a run that is never read on a `1`, so the
  translation can give it any length. That lets a machine ask for programs
  of a convenient total size. Here the size is the `weight`, the number of
  commands when a run `n` costs `n + 1`, and a machine whose program
  register has orbits of length `2 ^ e` asks for a power of two.

`SpacedGrillWitness` is the form such a machine's simulation takes. It is
weaker than `GrillTagUTMWitness`, which asks for every program and every
word. `universality/grill/recut-3-states.md` has the machine this was written
for.
-/

namespace Utmost

namespace GrillTag

/-- `spaced w`: every `true` of `w` is followed by a `false`. -/
def spaced : List Bool → Bool
  | [] => true
  | false :: w => spaced w
  | true :: false :: w => spaced w
  | true :: _ => false

/-- The number of commands of a program when a run `n` costs `n + 1`. -/
def weight : List Nat → Nat
  | [] => 0
  | n :: runs => n + 1 + weight runs

end GrillTag

/-- A machine that simulates Grill Tag from one start state, on every spaced
    word and on every program whose weight is a power of two. -/
structure SpacedGrillWitness {m n : Nat} [NeZero n] (U : TM m n) where
  startState : Fin m
  encodeTape : List Nat → List Bool → Tape n
  correct : ∀ (runs : List Nat) (w : List Bool),
    (∃ e, GrillTag.weight runs = 2 ^ e) → GrillTag.spaced w = true →
    (HaltsFrom U startState (encodeTape runs w) ↔ GrillTag.Halts runs w)

end Utmost
