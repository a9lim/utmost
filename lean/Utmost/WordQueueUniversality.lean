import Utmost.Universality
import Utmost.WordQueue
import Utmost.TagToGenera
import Utmost.GeneraToCounter
import Utmost.CounterToWord

/-!
# A machine that simulates the word queue is a standard universal machine

The chain from a binary Turing machine to a word-queue program, put together:

- `CockeMinsky`: the machine, its start state and its tape become a 2-tag
  system and a word (`halts_tagSystem_iff`);
- `TagToGenera`: a 2-tag system becomes a Genera Tag system with positions
  modulo 2 and productions of length two (`halts_cockeMinsky`,
  `normal_cockeMinsky`);
- `GeneraToCounter`: such a system becomes a table for the queue of packets
  with a counter of eighteen positions (`GeneraToCounter.halts_iff`);
- `CounterToWord`: a table becomes a word-queue program whose price is a
  power of two (`CounterQueue.Table.halts_iff`, `program_cost`).

`WordQueue.halts_ofMachine` is the composition, and
`WordQueueWitness.toUniform` turns a machine that simulates the word queue
from one start state into a `UniformUTMWitness`.

The first two links are those of `Utmost/GrillTagUniversality.lean`. The last
two are the construction of `haskallcurry/UTMs` (2026, sections 3 and 4 of
its `docs/Binary14.md`), carried over from its Lean and Mathlib proof; there
the Genera Tag system comes straight from the binary machine, by a two-stack
grammar, and here it comes through the 2-tag system this repository already
had.
-/

namespace Utmost

namespace WordQueue

/-- The table of packets of a binary Turing machine. It depends on the
    machine alone, not on its start state or tape. -/
def tableOf {m' : Nat} (M : TM m' 2) :=
  GeneraToCounter.table (TagToGenera.system (CockeMinsky.tagSystem M))

/-- The word-queue program of a binary Turing machine. -/
def ofMachine {m' : Nat} (M : TM m' 2) : Program := (tableOf M).program

/-- The data for a start state and a finite tape of the machine. -/
def dataOf {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2) : Word :=
  (GeneraToCounter.packets
    (TagToGenera.word (CockeMinsky.tagSystem M) (CockeMinsky.tagWord M q t))).flatMap
      (tableOf M).packet

/-- The price of the program of a machine is a power of two. -/
theorem price_ofMachine {m' : Nat} (M : TM m' 2) : ∃ z, price (ofMachine M) = 2 ^ z :=
  ⟨_, (tableOf M).program_cost⟩

/-- The program of a machine empties the data of a start state and tape
    exactly when the machine halts from them. -/
theorem halts_ofMachine {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2) :
    Halts (ofMachine M) (dataOf M q t) ↔ HaltsFrom M q t :=
  ((tableOf M).halts_iff _).trans
    ((GeneraToCounter.halts_iff _ _ (TagToGenera.normal_cockeMinsky M q t)).trans
      (TagToGenera.halts_cockeMinsky M q t))

end WordQueue

/-- A machine that simulates the word queue from one start state, on programs
    whose price is a power of two, is a standard universal Turing machine,
    with that start state. -/
def WordQueueWitness.toUniform {m n : Nat} [NeZero n] {U : TM m n}
    (h : WordQueueWitness U) : UniformUTMWitness U where
  startState := h.startState
  encodeTape M q t := h.encodeTape (WordQueue.ofMachine M) (WordQueue.dataOf M q t)
  correct M q t :=
    (h.correct _ _ (WordQueue.price_ofMachine M)).trans (WordQueue.halts_ofMachine M q t)

end Utmost
