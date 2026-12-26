import Utmost.Universality
import Utmost.GrillTag
import Utmost.TagToGenera
import Utmost.GeneraToGrill
import Utmost.GrillTagSpaced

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

A machine may simulate less than all of Grill Tag and still be universal
(`Utmost/GrillTagSpaced.lean`). The word of a machine is spaced
(`GrillTag.spaced_wordOf`), and run 1 of its program is never read on a `1`,
so `GrillTag.ofMachineSpaced` lengthens that run until the weight of the
program is a power of two and computes the same thing
(`GrillTag.halts_ofMachineSpaced`). `SpacedGrillWitness.toUniform` is the
bridge for such a machine.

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

/-! ## The same program with a weight that is a power of two -/

/-- The program of a machine with run 1 lengthened so that the weight is the
    least power of two above the weight of `ofMachine M`. -/
def ofMachineSpaced {m' : Nat} (M : TM m' 2) : List Nat :=
  GeneraToGrill.runsPad (TagToGenera.system (CockeMinsky.tagSystem M))
    (2 ^ ((weight (ofMachine M)).log2 + 1) - weight (ofMachine M))

theorem weight_ofMachineSpaced {m' : Nat} (M : TM m' 2) :
    ∃ e, weight (ofMachineSpaced M) = 2 ^ e := by
  refine ⟨(weight (ofMachine M)).log2 + 1, ?_⟩
  have h : weight (ofMachine M) < 2 ^ ((weight (ofMachine M)).log2 + 1) := Nat.lt_log2_self
  show weight (GeneraToGrill.runsPad _ _) = _
  rw [GeneraToGrill.weight_runsPad]
  show weight (ofMachine M) + (2 ^ ((weight (ofMachine M)).log2 + 1) - weight (ofMachine M)) = _
  omega

/-- The lengthened program computes what the program does. -/
theorem halts_ofMachineSpaced {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2) :
    Halts (ofMachineSpaced M) (wordOf M q t) ↔ HaltsFrom M q t :=
  (GeneraToGrill.halts_iff_pad _ _ _ (TagToGenera.normal_cockeMinsky M q t)).trans
    (TagToGenera.halts_cockeMinsky M q t)

/-- In the word of a machine every `1` is followed by a `0`. -/
theorem spaced_wordOf {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2) :
    spaced (wordOf M q t) = true :=
  GeneraToGrill.spaced_word _ _

end GrillTag

/-- A machine that simulates Grill Tag from one start state is a standard
    universal Turing machine, with that start state. -/
def GrillTagUTMWitness.toUniform {m n : Nat} [NeZero n] {U : TM m n}
    (h : GrillTagUTMWitness U) : UniformUTMWitness U where
  startState := h.startState
  encodeTape M q t := h.encodeTape (GrillTag.ofMachine M) (GrillTag.wordOf M q t)
  correct M q t :=
    (h.correct _ _ (GrillTag.ofMachine_ne_nil M)).trans (GrillTag.halts_ofMachine M q t)

/-- A machine that simulates Grill Tag from one start state on spaced words
    and on programs whose weight is a power of two is a standard universal
    Turing machine, with that start state. -/
def SpacedGrillWitness.toUniform {m n : Nat} [NeZero n] {U : TM m n}
    (h : SpacedGrillWitness U) : UniformUTMWitness U where
  startState := h.startState
  encodeTape M q t := h.encodeTape (GrillTag.ofMachineSpaced M) (GrillTag.wordOf M q t)
  correct M q t :=
    (h.correct _ _ (GrillTag.weight_ofMachineSpaced M) (GrillTag.spaced_wordOf M q t)).trans
      (GrillTag.halts_ofMachineSpaced M q t)

end Utmost
