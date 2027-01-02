import Upstream.Paired

/-!
# A standard universal Turing machine with twelve states on a binary tape

`1RC1RB_0RF0RA_1RE1RD_1RB1RC_0LK0RH_0RG0LK_---1LE_0RI1RH_0RJ1RI_0RL1RH_0LL1LK_0RA1LK`

The machine starts in A on the leading zero of a finite word.
`uniformWitness` gives the executable simulation. The program can
also be fixed once and for all, with only the binary suffix varying.
-/

namespace Upstream.M12N2

open UTMs Utmost.M12N2
open Utmost.Paired (Cells)
open Upstream.Parity (Word)

abbrev kit {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) := @Paired.kit .twelve _ _ M

theorem universal {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q) :
    Utmost.HaltsFrom machine 0
      (Utmost.Tape.ofList (@Paired.Stacks.word .twelve _ _ (kit M) c)) ↔ UTMs.Halts M.step c :=
  @Paired.universal .twelve _ _ M c

def uniformWitness : Utmost.UniformUTMWitness machine := @Paired.uniformWitness .twelve

theorem words_re :
    REPred fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  @Paired.words_re .twelve

theorem fixed_program_complete :
    ∃ cs : Word, (∃ d : ℕ, cs.length = 2^d) ∧ REComplete fun w : Word =>
      Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (input cs w)) :=
  @Paired.fixed_program_complete .twelve

theorem fixed_prefix_complete :
    ∃ v : Cells, REComplete fun w : Cells =>
      Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (v ++ w)) :=
  @Paired.fixed_prefix_complete .twelve

theorem words_complete :
    REComplete fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  @Paired.words_complete .twelve

theorem halting_complete :
    REComplete fun x : Fin 12 × Utmost.Tape 2 => Utmost.HaltsFrom machine x.1 x.2 :=
  @Paired.halting_complete .twelve

theorem words_undecidable :
    ¬ ComputablePred fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  @Paired.words_undecidable .twelve

theorem halting_undecidable :
    ¬ ComputablePred fun x : Fin 12 × Utmost.Tape 2 => Utmost.HaltsFrom machine x.1 x.2 :=
  @Paired.halting_undecidable .twelve

end Upstream.M12N2
