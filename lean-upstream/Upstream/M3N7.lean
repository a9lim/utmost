import Universality.M3N7
import Upstream.M7N3

/-!
# A standard universal Turing machine with three states and seven symbols

`4RB3RA4RB2LB1LA6RC5LA_2LC4RB3RA1LB2LA6RB5LA_---5LA5LA---1LA6RC---`

The two machines implement the same parity queue. Reuse the program and
payload of the seven-state compiler, changing only the physical encoding.
Even a fixed prefix followed by an arbitrary word over digits 1 and 2
gives an RE-complete halting set.
-/

namespace Upstream.M3N7

open UTMs Utmost.M3N7 Primrec
open M7N3.Stacks (Kit commands)

local instance : Parity.Mode := .short

theorem transfer {cs : Word} {d : ℕ} (h : cs.length = 2^d) (w : Word) :
    Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (input cs w)) ↔
    Utmost.HaltsFrom Utmost.M7N3.machine 0 (Utmost.Tape.ofList (Utmost.M7N3.input cs w)) := by
  have hn : cs ≠ [] := List.ne_nil_of_length_pos (h.symm ▸ Nat.two_pow_pos d)
  exact (halts_iff hn w).trans (Utmost.M7N3.halts_iff h w).symm

def encodeSource {Q : Type} {M : Binary.Machine Q} (D : Kit M) (c : Binary.Config Q) :=
  Utmost.Tape.ofList (input (commands D) (M7N3.Stacks.payload D c))

theorem correct {Q : Type} {M : Binary.Machine Q} (D : Kit M) (c : Binary.Config Q) :
    Utmost.HaltsFrom machine 0 (encodeSource D c) ↔ UTMs.Halts M.step c :=
  (transfer (D.program.power false) (M7N3.Stacks.payload D c)).trans (M7N3.Stacks.correct D c)

def uniformWitness : Utmost.UniformUTMWitness machine where
  startState := 0
  encodeTape M q t := encodeSource (M7N3.kit (toBinary M)) ⟨q,untape t⟩
  correct M q t := (correct (M7N3.kit (toBinary M)) ⟨q,untape t⟩).trans (halts_toBinary M q t)

theorem tape_primrec : Primrec (Utmost.Tape.ofList (n := 7)) := by
  have hh : Primrec fun w : List (Fin 7) => w.headD 0 :=
    (option_getD.comp list_head? (const 0)).of_eq fun _ => List.headD_eq_head?_getD.symm
  apply (tape_primrec_mk (const []) hh list_tail).of_eq
  intro w
  cases w <;> rfl

theorem words_re :
    REPred fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  halts_re _ _ tape_primrec

theorem with_prefix (v : Cells) : Primrec fun w : Word => v ++ bits w :=
  list_append.comp (const v) (list_map .id ((dom_bool digit).comp snd).to₂)

theorem payload_primrec : Primrec payload :=
  (list_tail.comp (list_append.comp .id (const [true]))).of_eq fun w => (payload_eq w).symm

theorem fixed_program_complete :
    ∃ cs : Word, (∃ d : ℕ, cs.length = 2^d) ∧ REComplete fun w : Word =>
      Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (input cs w)) := by
  obtain ⟨cs,⟨d,h⟩,hc⟩ := M7N3.fixed_program_complete
  refine ⟨cs,⟨d,h⟩,?_⟩
  have hp : Primrec (input cs) := by
    refine ((with_prefix (input cs [])).comp payload_primrec).of_eq ?_
    intro w
    simp [input,encode,word,payload,bits]
  exact hc.transfer (halts_re _ _ (tape_primrec.comp hp)) .id fun w => (transfer h w).symm

theorem fixed_prefix_complete :
    ∃ v : Cells, REComplete fun w : Word =>
      Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (v ++ bits w)) := by
  obtain ⟨cs,_,hc⟩ := fixed_program_complete
  refine ⟨input cs [],hc.transfer (halts_re _ _ (tape_primrec.comp (with_prefix _)))
    payload_primrec ?_⟩
  intro w
  simp [input,encode,word,payload,bits]

theorem words_complete :
    REComplete fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) := by
  obtain ⟨_,h⟩ := fixed_prefix_complete
  exact h.transfer words_re (with_prefix _) fun _ => Iff.rfl

theorem halting_complete :
    REComplete fun x : Fin 3 × Utmost.Tape 7 => Utmost.HaltsFrom machine x.1 x.2 :=
  words_complete.transfer (halting_re _) ((const (0 : Fin 3)).pair tape_primrec) fun _ => Iff.rfl

theorem words_undecidable :
    ¬ ComputablePred fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  words_complete.undecidable

theorem halting_undecidable :
    ¬ ComputablePred fun x : Fin 3 × Utmost.Tape 7 => Utmost.HaltsFrom machine x.1 x.2 :=
  halting_complete.undecidable

end Upstream.M3N7
