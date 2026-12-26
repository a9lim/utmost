import Utmost.Universality
import Utmost.GrillTag
import Utmost.TagToGenera
import Utmost.GeneraToGrill

/-!
# A machine that simulates Grill Tag is a standard universal machine

The chain from a binary Turing machine to a Grill Tag program, put together:

- `CockeMinsky`: the machine, its start state and its tape become a 2-tag
  system and a word (`halts_tagSystem_iff`);
- `TagToGenera`: a 2-tag system becomes a Genera Tag system with positions
  modulo 2 and productions of length two (`halts_cockeMinsky`,
  `normal_cockeMinsky`);
- `GeneraToGrill`: such a system becomes a Grill Tag program and a word of
  bits (`halts_iff`).

`GrillTag.halts_ofMachine` is the composition, and
`GrillTagUTMWitness.toUniform` turns a machine that simulates Grill Tag from
one start state into a `UniformUTMWitness`.

The route is ais523's: Genera Tag and its translation to Grill Tag are on the
esolangs wiki (<https://esolangs.org/wiki/Grill_Tag>, 2023). The step from
2-tag systems to Genera Tag is a few sentences there and was worked out here.
-/

namespace Utmost

namespace GrillTag

/-- The Grill Tag program of a binary Turing machine. It depends on the
    machine alone, not on its start state or tape. -/
def ofMachine {m' : Nat} (M : TM m' 2) : List Nat :=
  GeneraToGrill.runs (TagToGenera.system (CockeMinsky.tagSystem M))

/-- The word of bits for a start state and a finite tape of the machine. -/
def wordOf {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2) : List Bool :=
  GeneraToGrill.word (TagToGenera.system (CockeMinsky.tagSystem M))
    (TagToGenera.word (CockeMinsky.tagSystem M) (CockeMinsky.tagWord M q t))

theorem ofMachine_ne_nil {m' : Nat} (M : TM m' 2) : ofMachine M ≠ [] :=
  GeneraToGrill.runs_ne_nil _

/-- The program of a machine empties the word of a start state and tape
    exactly when the machine halts from them. -/
theorem halts_ofMachine {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2) :
    Halts (ofMachine M) (wordOf M q t) ↔ HaltsFrom M q t :=
  (GeneraToGrill.halts_iff _ _ (TagToGenera.normal_cockeMinsky M q t)).trans
    (TagToGenera.halts_cockeMinsky M q t)

end GrillTag

/-- A machine that simulates Grill Tag from one start state is a standard
    universal Turing machine, with that start state. -/
def GrillTagUTMWitness.toUniform {m n : Nat} [NeZero n] {U : TM m n}
    (h : GrillTagUTMWitness U) : UniformUTMWitness U where
  startState := h.startState
  encodeTape M q t := h.encodeTape (GrillTag.ofMachine M) (GrillTag.wordOf M q t)
  correct M q t :=
    (h.correct _ _ (GrillTag.ofMachine_ne_nil M)).trans (GrillTag.halts_ofMachine M q t)

end Utmost
