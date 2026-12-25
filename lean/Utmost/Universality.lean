import Utmost.Halting

namespace Utmost

/-- Computable witness that `U : TM m n` is a **uniform standard universal
    Turing machine**: starting from one fixed state `startState` on a finite
    encoded tape `encodeTape M q t` (blank outside finite support), `U` halts
    iff the arbitrary binary Turing machine `M` halts from `(q, t)`.

    Because `UniformUTMWitness` lives in `Type`, `encodeTape` must be an
    executable Lean function (rejecting `noncomputable` / `Classical.choice`
    shortcuts unless explicitly marked `noncomputable`, which fails audit). -/
structure UniformUTMWitness {m n : Nat} [NeZero n] (U : TM m n) where
  startState : Fin m
  encodeTape : ∀ {m' : Nat}, TM m' 2 → Fin m' → Tape 2 → Tape n
  correct : ∀ {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2),
    HaltsFrom U startState (encodeTape M q t) ↔ HaltsFrom M q t

/-- Slightly relaxed witness allowing the chosen initial state of `U` to
    depend computably on the encoded machine/input, while still strictly
    requiring finite-support initial tapes (no weak/semi-weak infinite tape). -/
structure StandardUTMWitness {m n : Nat} [NeZero n] (U : TM m n) where
  startState : ∀ {m' : Nat}, TM m' 2 → Fin m' → Tape 2 → Fin m
  encodeTape : ∀ {m' : Nat}, TM m' 2 → Fin m' → Tape 2 → Tape n
  correct : ∀ {m' : Nat} (M : TM m' 2) (q : Fin m') (t : Tape 2),
    HaltsFrom U (startState M q t) (encodeTape M q t) ↔ HaltsFrom M q t

def UniformUTMWitness.toStandard {m n : Nat} [NeZero n] {U : TM m n}
    (w : UniformUTMWitness U) : StandardUTMWitness U where
  startState := fun _ _ _ => w.startState
  encodeTape := w.encodeTape
  correct := w.correct

end Utmost
