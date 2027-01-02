import Upstream.Paired

/-!
# A standard universal Turing machine with eleven states on a binary tape

`1RC1RB_0RF0RA_1RE1RD_1RB1RC_---0RG_0LJ0LJ_0RH1RG_0RI1RH_0RD1RG_0LK1LJ_0RA1LJ`

The machine starts in A on the leading zero of a finite word.
`uniformWitness` gives the executable simulation. The program can
also be fixed once and for all, with only the binary suffix varying.
-/

namespace Upstream.M11N2

open UTMs Utmost.M11N2
open Utmost.Paired (Cells)
open Upstream.Parity (Word)

abbrev kit {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) := @Paired.kit .eleven _ _ M

theorem universal {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q) :
    Utmost.HaltsFrom machine 0
      (Utmost.Tape.ofList (@Paired.Stacks.word .eleven _ _ (kit M) c)) ↔ UTMs.Halts M.step c :=
  @Paired.universal .eleven _ _ M c

def uniformWitness : Utmost.UniformUTMWitness machine := @Paired.uniformWitness .eleven

theorem words_re :
    REPred fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  @Paired.words_re .eleven

theorem fixed_program_complete :
    ∃ cs : Word, (∃ d : ℕ, cs.length = 2^d) ∧ REComplete fun w : Word =>
      Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (input cs w)) :=
  @Paired.fixed_program_complete .eleven

theorem fixed_prefix_complete :
    ∃ v : Cells, REComplete fun w : Cells =>
      Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (v ++ w)) :=
  @Paired.fixed_prefix_complete .eleven

theorem words_complete :
    REComplete fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  @Paired.words_complete .eleven

theorem halting_complete :
    REComplete fun x : Fin 11 × Utmost.Tape 2 => Utmost.HaltsFrom machine x.1 x.2 :=
  @Paired.halting_complete .eleven

theorem words_undecidable :
    ¬ ComputablePred fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  @Paired.words_undecidable .eleven

theorem halting_undecidable :
    ¬ ComputablePred fun x : Fin 11 × Utmost.Tape 2 => Utmost.HaltsFrom machine x.1 x.2 :=
  @Paired.halting_undecidable .eleven

end Upstream.M11N2
