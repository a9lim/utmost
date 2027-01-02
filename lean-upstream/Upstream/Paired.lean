import Upstream.Parity.Effective

/-!
# Universality of the paired binary machines

Besides the word invariant we check that the compiled program has
at least one sample. This gives a halt even with the smaller table,
which can keep deleting on an empty queue.
-/

set_option linter.concreteInstances false

namespace Upstream.Paired

open UTMs Utmost.Paired Primrec
open Upstream.Parity (Word)

variable [sty : Utmost.Paired.Style]

local instance : Parity.Mode := .guarded sty

abbrev kit {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) := Parity.kit M

namespace Stacks

open Upstream.Parity.Stacks (Kit commands payload Represents)

variable {Q : Type} {M : Binary.Machine Q} (D : Kit M)

def word (c : Binary.Config Q) := input (commands D) (payload D c)

theorem nonempty (c : Binary.Config Q) (z : Utmost.M7N3.Queue) (h : Represents D c z) :
    z.1 ≠ [] := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  exact List.ne_nil_of_length_pos ((D.program.power false).symm ▸ Nat.two_pow_pos _)

theorem good (h : ∀ x, Good (D.word x)) (c : Binary.Config Q) : Good (payload D c) := by
  have hw (xs) : Good (D.write xs) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact (h x).append ih
  exact hw _

theorem correct (h : ∀ x, Good (D.word x)) (hq : false ∈ commands D) (c : Binary.Config Q) :
    Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (word D c)) ↔ UTMs.Halts M.step c :=
  (Utmost.Paired.halts_iff (Parity.Stacks.simulates D) (nonempty D)
    (Parity.Stacks.initial D c) (D.program.power false) (good D h c) (.inr hq)).trans halts_opt.symm

end Stacks

theorem kit_good {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) :
    ∀ x, Good ((kit M).word x) := by
  intro x
  exact good_raw _

theorem contains {S : Parity.Layout} {A E : Type} (K : Parity.Address S A E)
    (f : UTMs.Binary13.Rule A E) : false ∈ (K.build f).program.part false :=
  code_sample (Parity.Site.probes K f false) S.positive

open UTMs.Binary14 UTMs.Binary14.Solo in
theorem kit_sample {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) :
    false ∈ Parity.Stacks.commands (kit M) := by
  let : Parity.Listing (Control Q) := ⟨(Solo.machine M).states,(Solo.machine M).covers⟩
  let : Parity.Listing Item := ⟨(Solo.machine M).values,(Solo.machine M).contains⟩
  apply List.mem_append_left
  exact contains (Parity.Address.choose _ _).2
    (Parity.Board.rule (Binary13.Modulo.convert (Solo.machine M)).plan)

theorem universal {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q) :
    Utmost.HaltsFrom machine 0
      (Utmost.Tape.ofList (Stacks.word (kit M) c)) ↔ UTMs.Halts M.step c :=
  Stacks.correct _ (kit_good M) (kit_sample M) _

def uniformWitness : Utmost.UniformUTMWitness machine where
  startState := 0
  encodeTape M q t := Utmost.Tape.ofList (Stacks.word (kit (toBinary M)) ⟨q,untape t⟩)
  correct M q t := (universal (toBinary M) ⟨q,untape t⟩).trans (halts_toBinary M q t)

omit sty in
theorem input_primrec (cs : Word) : Primrec (input cs) :=
  list_cons.comp (const 0) (list_append.comp (const (pairs (Utmost.M7N3.Register.encode cs)))
    (list_cons.comp (const 0) (list_map .id ((dom_bool digit).comp snd).to₂)))

omit sty in
theorem tape_primrec : Primrec (Utmost.Tape.ofList (n := 2)) := by
  have hh : Primrec fun w : Cells => w.headD 0 :=
    (option_getD.comp list_head? (const 0)).of_eq fun _ => List.headD_eq_head?_getD.symm
  apply (tape_primrec_mk (const []) hh list_tail).of_eq
  intro w
  cases w <;> rfl

theorem words_re :
    REPred fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  halts_re _ _ tape_primrec

theorem fixed_program_complete :
    ∃ cs : Word, (∃ d : ℕ, cs.length = 2^d) ∧ REComplete fun w : Word =>
      Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (input cs w)) := by
  classical
  obtain ⟨Q,M,q,w,hw,h⟩ := Binary.Realizable.of_partrec universalEval_partrec
  let D := kit M
  refine ⟨Parity.Stacks.commands D,⟨D.program.d+1,D.program.power false⟩,?_⟩
  apply universalEval_complete.transfer
    (halts_re _ _ (tape_primrec.comp (input_primrec _)))
    ((Parity.Stacks.payload_primrec D q).comp hw)
  intro n
  exact ((universal M (Binary.input q (w n))).trans (h n)).symm

theorem fixed_prefix_complete :
    ∃ v : Cells, REComplete fun w : Cells =>
      Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList (v ++ w)) := by
  obtain ⟨cs,_,h⟩ := fixed_program_complete
  refine ⟨input cs [], h.transfer (halts_re _ _ (tape_primrec.comp
    (list_append.comp (const _) .id))) (list_map .id ((dom_bool digit).comp snd).to₂) ?_⟩
  intro w
  simp [input,bits]

theorem words_complete :
    REComplete fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) := by
  obtain ⟨cs,_,h⟩ := fixed_program_complete
  exact h.transfer words_re (input_primrec cs) fun _ => Iff.rfl

theorem halting_complete :
    REComplete fun x : Fin size × Utmost.Tape 2 => Utmost.HaltsFrom machine x.1 x.2 :=
  words_complete.transfer (halting_re _) ((const (0 : Fin size)).pair tape_primrec) fun _ => Iff.rfl

theorem words_undecidable :
    ¬ ComputablePred fun w : Cells => Utmost.HaltsFrom machine 0 (Utmost.Tape.ofList w) :=
  words_complete.undecidable

theorem halting_undecidable :
    ¬ ComputablePred fun x : Fin size × Utmost.Tape 2 => Utmost.HaltsFrom machine x.1 x.2 :=
  halting_complete.undecidable

end Upstream.Paired
