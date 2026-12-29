import Utmost.Span

/-!
# A bound on the tape of halting runs decides a machine

`Utmost/Span.lean` gets a bound on the tape from a potential that never rises,
then counts configurations. This file keeps the second half alone: whatever the
argument, if every configuration of every halting run from `(q, t)` has both
half-tapes, cut at their last nonblank cell, at most `W q t` cells long, and
`W` is computable, then running the machine for as many steps as there are
such configurations decides it. A run that halts never repeats a configuration
up to blanks at the ends (`Span.not_halts_of_repeat`), so it halts before it
has used them all.

- `Bounded M W`: the hypothesis, for every start.
- `decide M W q t`: run `Span.fuel m n (W q t)` steps and look.
- `machineDecidedBy`: the theorem.

The crawlers of `(4, 2)` (`decidability/targets/4x2-t18.md`) are proved this
way: their halting runs stay within a few cells of the word they start on,
while their other runs grow without bound, so no potential over finite classes
is known for them and the bound comes from an argument about the runs.
-/

namespace Utmost

namespace SpanBound

open Span

variable {m n : Nat} [NeZero n]

/-- Every running configuration of a halting run from `(q, t)` has both
    half-tapes, up to blanks at the far end, at most `W q t` cells long. -/
def Bounded (M : TM m n) (W : Fin m → Tape n → Nat) : Prop :=
  ∀ (q : Fin m) (t : Tape n), Halts M (.running q t) →
    ∀ (i : Nat) (q' : Fin m) (t' : Tape n), run M i (.running q t) = .running q' t' →
      (trim t'.left).length ≤ W q t ∧ (trim t'.right).length ≤ W q t

/-- Run the machine for as many steps as there are configurations whose
    half-tapes fit in `W q t` cells. -/
def decide (M : TM m n) (W : Fin m → Tape n → Nat) (q : Fin m) (t : Tape n) : Bool :=
  (run M (fuel m n (W q t)) (.running q t)).isHalted

/-- **A bound on the tape of halting runs decides the machine.** -/
theorem machineDecidedBy {M : TM m n} {W : Fin m → Tape n → Nat} (h : Bounded M W) :
    MachineDecidedBy M (decide M W) := by
  intro q t
  let c : Config m n := .running q t
  let B := (n + 1) ^ W q t
  let K := fuel m n (W q t)
  constructor
  · intro hd
    exact ⟨K, hd⟩
  · intro hh
    show (run M K c).isHalted = true
    cases hK : (run M K c).isHalted with
    | true => rfl
    | false =>
      exfalso
      -- Every configuration up to `K` runs.
      have hrun : ∀ i, i ≤ K → ∃ q' t', run M i c = .running q' t' := by
        intro i hi
        cases e : run M i c with
        | running q' t' => exact ⟨q', t', rfl⟩
        | halted t' =>
          have : (run M i c).isHalted = true := by rw [e]; rfl
          rw [isHalted_mono M c hi this] at hK
          exact absurd hK (by decide)
      have hlt : ∀ i q' t', run M i c = .running q' t' →
          enc n (trim t'.left) < B ∧ enc n (trim t'.right) < B := by
        intro i q' t' e
        obtain ⟨h1, h2⟩ := h q t hh i q' t' e
        exact ⟨Nat.lt_of_lt_of_le (enc_lt _) (Nat.pow_le_pow_right (by omega) h1),
          Nat.lt_of_lt_of_le (enc_lt _) (Nat.pow_le_pow_right (by omega) h2)⟩
      let f : Nat → Nat := fun i =>
        match run M i c with
        | .running q' t' => code B q' t'
        | .halted _ => 0
      have hf_eq : ∀ i q' t', run M i c = .running q' t' → f i = code B q' t' := by
        intro i q' t' e
        show (match run M i c with
          | .running q' t' => code B q' t'
          | .halted _ => 0) = _
        rw [e]
      have hf : ∀ i, i ≤ K → f i < K := by
        intro i hi
        obtain ⟨q1, t1, e1⟩ := hrun i hi
        obtain ⟨hl, hr⟩ := hlt i q1 t1 e1
        rw [hf_eq i q1 t1 e1]
        exact code_lt q1 t1 hl hr
      obtain ⟨i, j, hij, hj, hfe⟩ := exists_repeat_nat K f hf
      obtain ⟨q1, t1, e1⟩ := hrun i (by omega)
      obtain ⟨q2, t2, e2⟩ := hrun j hj
      have hcode : code B q1 t1 = code B q2 t2 := by
        rw [← hf_eq i q1 t1 e1, ← hf_eq j q2 t2 e2, hfe]
      obtain ⟨hq, hsame⟩ := code_inj (hlt i q1 t1 e1).1 (hlt j q2 t2 e2).1 hcode
      have hS : Config.Same (run M i c) (run M j c) := by
        rw [e1, e2]; exact ⟨hq, hsame⟩
      have hjr : (run M j c).isHalted = false := by rw [e2]; rfl
      exact not_halts_of_repeat M c hij hjr hS hh

end SpanBound

end Utmost
