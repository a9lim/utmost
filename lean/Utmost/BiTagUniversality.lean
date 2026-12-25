import Utmost.Universality
import Utmost.TagToBiTag

/-!
# Universality through bi-tag systems

The bridge a universality proof for a machine in Neary and Woods's family
consumes, the counterpart of `Utmost/TagUniversality.lean`. To show that a
machine `U` is a standard universal Turing machine it is enough to show that
`U` simulates bi-tag systems: a computable encoding of a system and a start
word as a finite tape, with `U` halting on the tape exactly when the system
halts on the word. `BiTagUTMWitness.toStandard` composes that with the
translation of `Utmost/TagToBiTag.lean`.

A candidate machine need not handle every system. The witness is taken over a
class `C` of pairs of system and start word, and the composition asks only
that the translation lands in `C`. `toStandardOfNormal` is the case that
matters in practice, the class `BiTag.Normal`: the last control symbol is the
only halting symbol, and the word is a configuration of at least three
symbols. That class is closed under `BiTag.step`, so a proof may carry it
along the run.
-/

namespace Utmost

/-- Computable witness that `U` simulates the bi-tag systems of the class `C`:
    on the finite tape `encodeTape B w`, from the state `startState B w`, `U`
    halts exactly when `B` halts on `w`. -/
structure BiTagUTMWitness {m n : Nat} [NeZero n] (U : TM m n)
    (C : ∀ a e : Nat, BiTag (Fin a) (Fin e) → List (BiTag.Sym (Fin a) (Fin e)) → Prop) where
  startState : ∀ {a e : Nat}, BiTag (Fin a) (Fin e) → List (BiTag.Sym (Fin a) (Fin e)) → Fin m
  encodeTape : ∀ {a e : Nat}, BiTag (Fin a) (Fin e) → List (BiTag.Sym (Fin a) (Fin e)) → Tape n
  correct : ∀ {a e : Nat} (B : BiTag (Fin a) (Fin e)) (w : List (BiTag.Sym (Fin a) (Fin e))),
    C a e B w → (HaltsFrom U (startState B w) (encodeTape B w) ↔ B.Halts w)

/-- A machine that simulates a class of bi-tag systems containing every
    translation of a binary Turing machine is a standard universal Turing
    machine. -/
def BiTagUTMWitness.toStandard {m n : Nat} [NeZero n] {U : TM m n}
    {C : ∀ a e : Nat, BiTag (Fin a) (Fin e) → List (BiTag.Sym (Fin a) (Fin e)) → Prop}
    (h : BiTagUTMWitness U C)
    (hC : ∀ {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2),
      C _ _ (TagToBiTag.machineSystem M) (TagToBiTag.machineWord M q t)) :
    StandardUTMWitness U where
  startState M q t := h.startState (TagToBiTag.machineSystem M) (TagToBiTag.machineWord M q t)
  encodeTape M q t := h.encodeTape (TagToBiTag.machineSystem M) (TagToBiTag.machineWord M q t)
  correct M q t :=
    (h.correct _ _ (hC M q t)).trans (TagToBiTag.halts_machineSystem_iff M q t)

/-- A machine that simulates every bi-tag system in normal form is a standard
    universal Turing machine. -/
def BiTagUTMWitness.toStandardOfNormal {m n : Nat} [NeZero n] {U : TM m n}
    (h : BiTagUTMWitness U fun _ _ B w => B.Normal w) : StandardUTMWitness U :=
  h.toStandard TagToBiTag.normal_machineSystem

/-- The same with one start state for every system, which gives a uniform
    witness. All four of Neary and Woods's machines start in their first
    state. -/
structure UniformBiTagUTMWitness {m n : Nat} [NeZero n] (U : TM m n)
    (C : ∀ a e : Nat, BiTag (Fin a) (Fin e) → List (BiTag.Sym (Fin a) (Fin e)) → Prop) where
  startState : Fin m
  encodeTape : ∀ {a e : Nat}, BiTag (Fin a) (Fin e) → List (BiTag.Sym (Fin a) (Fin e)) → Tape n
  correct : ∀ {a e : Nat} (B : BiTag (Fin a) (Fin e)) (w : List (BiTag.Sym (Fin a) (Fin e))),
    C a e B w → (HaltsFrom U startState (encodeTape B w) ↔ B.Halts w)

def UniformBiTagUTMWitness.toUniform {m n : Nat} [NeZero n] {U : TM m n}
    {C : ∀ a e : Nat, BiTag (Fin a) (Fin e) → List (BiTag.Sym (Fin a) (Fin e)) → Prop}
    (h : UniformBiTagUTMWitness U C)
    (hC : ∀ {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2),
      C _ _ (TagToBiTag.machineSystem M) (TagToBiTag.machineWord M q t)) :
    UniformUTMWitness U where
  startState := h.startState
  encodeTape M q t := h.encodeTape (TagToBiTag.machineSystem M) (TagToBiTag.machineWord M q t)
  correct M q t :=
    (h.correct _ _ (hC M q t)).trans (TagToBiTag.halts_machineSystem_iff M q t)

def UniformBiTagUTMWitness.toUniformOfNormal {m n : Nat} [NeZero n] {U : TM m n}
    (h : UniformBiTagUTMWitness U fun _ _ B w => B.Normal w) : UniformUTMWitness U :=
  h.toUniform TagToBiTag.normal_machineSystem

end Utmost
