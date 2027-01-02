import Upstream.Parity.Effective

/-!
# A standard universal Turing machine with seven states and three symbols

`1RC1RA1RB_2RD2RB2RA_1LF0RB0RB_1RC0LG0LG_---1LE2LF_0LG2LE1LF_0RA1LG2LG`

`uniformWitness` gives the simulation from state A, scanning the leftmost
digit of a finite input word. `fixed_program_complete` gives one fixed
register for which varying the data alone gives an RE-complete halting
problem under primitive recursive reductions.

The physical simulation is in `Universality.M7N3`. The two programs,
packet compiler and four-pass scan are shared with the twelve-state
machine in `Upstream.Parity`. The sampling rule and the tile schedules
are in `Upstream.M7N3.Trace` and `Upstream.M7N3.Tile`.
The source stack controller and the computability definitions come from
the pinned `haskallcurry/UTMs` package.
-/

namespace Upstream.M7N3

open UTMs Utmost.M7N3 Primrec

local instance : Parity.Mode := .short

abbrev kit {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) := Parity.kit M

namespace Stacks

abbrev Kit {Q : Type} (M : Binary.Machine Q) := Parity.Stacks.Kit M

variable {Q : Type} {M : Binary.Machine Q} (D : Kit M)

abbrev commands := Parity.Stacks.commands D
abbrev payload := Parity.Stacks.payload D

theorem payload_primrec (q : Q) : Primrec fun w => payload D (Binary.input q w) :=
  Parity.Stacks.payload_primrec D q

def word (c : Binary.Config Q) := input (commands D) (payload D c)

theorem correct (c : Binary.Config Q) :
    Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (word D c)) ↔ UTMs.Halts M.step c :=
  (Utmost.M7N3.halts_iff (D.program.power false) (payload D c)).trans
    (((Parity.Stacks.simulates D).halts_iff (Parity.Stacks.initial D c)).trans halts_opt.symm)

end Stacks

theorem universal {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q) :
    Utmost.HaltsFrom machine 0
      (Utmost.Tape.ofList (Stacks.word (kit M) c)) ↔ UTMs.Halts M.step c :=
  Stacks.correct _ _

def uniformWitness : Utmost.UniformUTMWitness machine where
  startState := 0
  encodeTape M q t := Utmost.Tape.ofList (Stacks.word (kit (toBinary M)) ⟨q,untape t⟩)
  correct M q t := (universal (toBinary M) ⟨q,untape t⟩).trans (halts_toBinary M q t)

theorem input_primrec (cs : Word) : Primrec (input cs) :=
  list_append.comp (const (bits (Register.encode cs))) (list_cons.comp (const 0)
    (list_map .id ((dom_bool digit).comp snd).to₂))

theorem tape_primrec : Primrec (Utmost.Tape.ofList (n := 3)) := by
  have hh : Primrec fun w : List (Fin 3) => w.headD 0 :=
    (option_getD.comp list_head? (const 0)).of_eq fun _ => List.headD_eq_head?_getD.symm
  apply (tape_primrec_mk (const []) hh list_tail).of_eq
  intro w
  cases w <;> rfl

theorem words_re :
    REPred fun w : List (Fin 3) => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  halts_re _ _ tape_primrec

/-- Only digits 1 and 2 vary to the right of a single separator.
The register and starting state are constant. -/
theorem fixed_program_complete :
    ∃ cs : Word, (∃ d : ℕ, cs.length = 2^d) ∧ REComplete fun w : Word =>
      Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (input cs w)) := by
  classical
  obtain ⟨Q,M,q,w,hw,h⟩ := Binary.Realizable.of_partrec universalEval_partrec
  let D := kit M
  refine ⟨Stacks.commands D,⟨D.program.d+1,D.program.power false⟩,?_⟩
  apply universalEval_complete.transfer
    (halts_re _ _ (tape_primrec.comp (input_primrec _))) ((Stacks.payload_primrec D q).comp hw)
  intro n
  exact ((Stacks.correct D (Binary.input q (w n))).trans (h n)).symm

theorem words_complete :
    REComplete fun w : List (Fin 3) => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) := by
  obtain ⟨cs,_,h⟩ := fixed_program_complete
  exact h.transfer words_re (input_primrec cs) fun _ => Iff.rfl

theorem halting_complete :
    REComplete fun x : Fin 7 × Utmost.Tape 3 => Utmost.HaltsFrom machine x.1 x.2 :=
  words_complete.transfer (halting_re _) ((const (0 : Fin 7)).pair tape_primrec) fun _ => Iff.rfl

theorem words_undecidable :
    ¬ ComputablePred fun w : List (Fin 3) => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  words_complete.undecidable

theorem halting_undecidable :
    ¬ ComputablePred fun x : Fin 7 × Utmost.Tape 3 => Utmost.HaltsFrom machine x.1 x.2 :=
  halting_complete.undecidable

end Upstream.M7N3
