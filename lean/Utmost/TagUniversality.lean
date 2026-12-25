import Utmost.Universality
import Utmost.CockeMinsky

/-!
# Universality through 2-tag systems

The bridge a universality proof consumes. To show that a machine `U` is a
standard universal Turing machine it is enough to show that `U` simulates
2-tag systems: a computable encoding of a system and a start word as a finite
tape, with `U` halting on the tape exactly when the system halts on the word.
`TwoTagUTMWitness.toStandard` composes that with the Cocke–Minsky translation
of `Utmost/CockeMinsky.lean`.

A candidate machine need not handle every system. The witness is taken over a
class `C` of pairs of system and start word, and the composition asks only
that the translation lands in `C`. `toStandardOfNormal` is the case that
matters in practice, the class `TwoTag.Normal`: the last symbol is the only
halting symbol, no production is empty, and the run halts only by reading the
halting symbol.
-/

namespace Utmost

/-- Computable witness that `U` simulates the 2-tag systems of the class `C`:
    on the finite tape `encodeTape S w`, from the state `startState S w`, `U`
    halts exactly when `S` halts on `w`. -/
structure TwoTagUTMWitness {m n : Nat} [NeZero n] (U : TM m n)
    (C : ∀ k : Nat, TwoTag (Fin k) → List (Fin k) → Prop) where
  startState : ∀ {k : Nat}, TwoTag (Fin k) → List (Fin k) → Fin m
  encodeTape : ∀ {k : Nat}, TwoTag (Fin k) → List (Fin k) → Tape n
  correct : ∀ {k : Nat} (S : TwoTag (Fin k)) (w : List (Fin k)), C k S w →
    (HaltsFrom U (startState S w) (encodeTape S w) ↔ S.Halts w)

/-- A machine that simulates a class of 2-tag systems containing every
    Cocke–Minsky translation is a standard universal Turing machine. -/
def TwoTagUTMWitness.toStandard {m n : Nat} [NeZero n] {U : TM m n}
    {C : ∀ k : Nat, TwoTag (Fin k) → List (Fin k) → Prop} (h : TwoTagUTMWitness U C)
    (hC : ∀ {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2),
      C _ (CockeMinsky.tagSystem M) (CockeMinsky.tagWord M q t)) :
    StandardUTMWitness U where
  startState M q t := h.startState (CockeMinsky.tagSystem M) (CockeMinsky.tagWord M q t)
  encodeTape M q t := h.encodeTape (CockeMinsky.tagSystem M) (CockeMinsky.tagWord M q t)
  correct M q t :=
    (h.correct _ _ (hC M q t)).trans (CockeMinsky.halts_tagSystem_iff M q t)

/-- A machine that simulates every 2-tag system in normal form is a standard
    universal Turing machine. -/
def TwoTagUTMWitness.toStandardOfNormal {m n : Nat} [NeZero n] {U : TM m n}
    (h : TwoTagUTMWitness U fun _ S w => S.Normal w) : StandardUTMWitness U :=
  h.toStandard CockeMinsky.normal_tagSystem

/-- The same with one start state for every system, which gives a uniform
    witness. -/
structure UniformTwoTagUTMWitness {m n : Nat} [NeZero n] (U : TM m n)
    (C : ∀ k : Nat, TwoTag (Fin k) → List (Fin k) → Prop) where
  startState : Fin m
  encodeTape : ∀ {k : Nat}, TwoTag (Fin k) → List (Fin k) → Tape n
  correct : ∀ {k : Nat} (S : TwoTag (Fin k)) (w : List (Fin k)), C k S w →
    (HaltsFrom U startState (encodeTape S w) ↔ S.Halts w)

def UniformTwoTagUTMWitness.toUniform {m n : Nat} [NeZero n] {U : TM m n}
    {C : ∀ k : Nat, TwoTag (Fin k) → List (Fin k) → Prop} (h : UniformTwoTagUTMWitness U C)
    (hC : ∀ {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2),
      C _ (CockeMinsky.tagSystem M) (CockeMinsky.tagWord M q t)) :
    UniformUTMWitness U where
  startState := h.startState
  encodeTape M q t := h.encodeTape (CockeMinsky.tagSystem M) (CockeMinsky.tagWord M q t)
  correct M q t :=
    (h.correct _ _ (hC M q t)).trans (CockeMinsky.halts_tagSystem_iff M q t)

def UniformTwoTagUTMWitness.toUniformOfNormal {m n : Nat} [NeZero n] {U : TM m n}
    (h : UniformTwoTagUTMWitness U fun _ S w => S.Normal w) : UniformUTMWitness U :=
  h.toUniform CockeMinsky.normal_tagSystem

end Utmost
