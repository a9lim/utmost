import Utmost.Frontier
import Utmost.Family
import Decidability.OneState

/-!
# A state that is never left, and the state before it

`OneState.decide_restrict` decides a machine from a state `p` that no
instruction leaves. This file adds the starts in another state `q` whose
instructions lead back to `q` or on to `p`, which for two states is every
machine in which one state cannot reach the other.

While the machine is in `q` it is the one-state machine `stay M q`, which
halts where the machine would halt or would go to `p`. If `stay M q` never
halts, neither does the machine. If it halts, it does so on a tape the machine
reaches in state `q`; there the machine halts, or takes its step into `p`, and
from there `OneState.decide_restrict` applies.

The decider has to find that tape. It runs `stay M q` until it halts
(`endTape`), which it does only after the one-state decider has said that the
run ends. So `endTape` is a search with no bound on its length, justified by a
proof of halting: `Next M` is the step relation on halting configurations and
`next_wf` says it is well founded.

`machineDecidedBy` is the theorem for two states, and `family` packages it
with its test for use in a class table.
-/

namespace Utmost

namespace NeverLeft

variable {m n : Nat} [NeZero n]

/-! ## The tape a halting computation ends on -/

/-- `c'` is the configuration after `c`, where `c` is running and halts later. -/
def Next (M : TM m n) (c' c : Config m n) : Prop :=
  c.isHalted = false ∧ Halts M c ∧ c' = step M c

theorem acc_of_run (M : TM m n) :
    ∀ (k : Nat) (c : Config m n), (run M k c).isHalted = true → Acc (Next M) c := by
  intro k
  induction k with
  | zero =>
    intro c hc
    exact Acc.intro c fun c' h => absurd (h.1.symm.trans hc) Bool.false_ne_true
  | succ k ih =>
    intro c hc
    exact Acc.intro c fun c' h => h.2.2 ▸ ih (step M c) hc

theorem next_wf (M : TM m n) : WellFounded (Next M) :=
  ⟨fun c => Acc.intro c fun c' h => by
    obtain ⟨k, hk⟩ := (OneState.halts_run_iff M 1 c).2 h.2.1
    rw [h.2.2]
    exact acc_of_run M k (step M c) hk⟩

/-- A configuration, ordered by `Next M`. -/
structure Pt (M : TM m n) where
  c : Config m n

instance (M : TM m n) : WellFoundedRelation (Pt M) where
  rel a b := Next M a.c b.c
  wf := InvImage.wf Pt.c (next_wf M)

/-- The tape a halting computation ends on. -/
def endTape (M : TM m n) : (c : Config m n) → Halts M c → Tape n
  | .halted t, _ => t
  | .running q t, h =>
    endTape M (step M (.running q t)) ((OneState.halts_run_iff M 1 (.running q t)).2 h)
termination_by c _ => (⟨c⟩ : Pt M)
decreasing_by exact ⟨rfl, h, rfl⟩

theorem run_endTape (M : TM m n) (c : Config m n) :
    ∀ h : Halts M c, ∃ k, run M k c = .halted (endTape M c h) := by
  refine (next_wf M).induction
    (C := fun c => ∀ h : Halts M c, ∃ k, run M k c = .halted (endTape M c h)) c ?_
  intro c ih h
  cases c with
  | halted t => exact ⟨0, by rw [endTape]; rfl⟩
  | running q t =>
    obtain ⟨k, hk⟩ := ih (step M (.running q t)) ⟨rfl, h, rfl⟩
      ((OneState.halts_run_iff M 1 (.running q t)).2 h)
    exact ⟨k + 1, by rw [endTape]; exact hk⟩

/-! ## The machine while it stays in one state -/

/-- The one-state machine that does what `M` does in state `q` and halts where
    `M` would go to another state. -/
def stay (M : TM m n) (q : Fin m) : TM 1 n where
  trans _ s :=
    match M.trans q s with
    | .halt => .halt
    | .step w d q' => if q' = q then .step w d OneState.q0 else .halt

theorem step_stay_halt {M : TM m n} {q : Fin m} {t : Tape n} (p : Fin 1)
    (h : M.trans q t.head = .halt) : step (stay M q) (.running p t) = .halted t := by
  simp [step, stay, h]

theorem step_stay_exit {M : TM m n} {q q' : Fin m} {t : Tape n} {w : Fin n} {d : Dir}
    (p : Fin 1) (h : M.trans q t.head = .step w d q') (hq : q' ≠ q) :
    step (stay M q) (.running p t) = .halted t := by
  simp [step, stay, h, hq]

theorem step_stay_step {M : TM m n} {q : Fin m} {t : Tape n} {w : Fin n} {d : Dir}
    (p : Fin 1) (h : M.trans q t.head = .step w d q) :
    step (stay M q) (.running p t) =
      .running OneState.q0 (Tape.move d { t with head := w }) := by
  simp [step, stay, h]

/-- As long as `stay M q` runs, `M` runs with it in state `q` on the same tape. -/
theorem stay_running {M : TM m n} {q : Fin m} :
    ∀ (k : Nat) (t t' : Tape n) (p p' : Fin 1),
      run (stay M q) k (.running p t) = .running p' t' →
      run M k (.running q t) = .running q t' := by
  intro k
  induction k with
  | zero =>
    intro t t' p p' h
    have h' : Config.running p t = Config.running p' t' := h
    rw [Config.running.injEq] at h'
    rw [← h'.2]
    rfl
  | succ k ih =>
    intro t t' p p' h
    have h' : run (stay M q) k (step (stay M q) (.running p t)) = .running p' t' := h
    show run M k (step M (.running q t)) = .running q t'
    cases hM : M.trans q t.head with
    | halt =>
      rw [step_stay_halt p hM, run_halted] at h'
      exact nomatch h'
    | step w d q' =>
      by_cases hq : q' = q
      · rw [hq] at hM
        rw [step_stay_step p hM] at h'
        rw [step_running_step hM]
        exact ih _ _ _ _ h'
      · rw [step_stay_exit p hM hq, run_halted] at h'
        exact nomatch h'

/-- When `stay M q` halts, `M` is in state `q` on the same tape, about to halt
    or to go to another state. -/
theorem stay_halted {M : TM m n} {q : Fin m} :
    ∀ (k : Nat) (t t' : Tape n) (p : Fin 1),
      run (stay M q) k (.running p t) = .halted t' →
      ∃ j, run M j (.running q t) = .running q t' ∧
        ∀ w d, M.trans q t'.head ≠ .step w d q := by
  intro k
  induction k with
  | zero =>
    intro t t' p h
    have h' : Config.running p t = Config.halted t' := h
    exact nomatch h'
  | succ k ih =>
    intro t t' p h
    have h' : run (stay M q) k (step (stay M q) (.running p t)) = .halted t' := h
    cases hM : M.trans q t.head with
    | halt =>
      rw [step_stay_halt p hM, run_halted, Config.halted.injEq] at h'
      subst h'
      exact ⟨0, rfl, fun w d hc => by rw [hM] at hc; exact nomatch hc⟩
    | step w d q' =>
      by_cases hq : q' = q
      · rw [hq] at hM
        rw [step_stay_step p hM] at h'
        obtain ⟨j, hj, hno⟩ := ih _ _ _ h'
        refine ⟨j + 1, ?_, hno⟩
        show run M j (step M (.running q t)) = .running q t'
        rw [step_running_step hM]
        exact hj
      · rw [step_stay_exit p hM hq, run_halted, Config.halted.injEq] at h'
        subst h'
        refine ⟨0, rfl, fun w' d' hc => ?_⟩
        rw [hM, Action.step.injEq] at hc
        exact hq hc.2.2

/-- If `stay M q` never halts, `M` never leaves `q` and never halts. -/
theorem not_halts_of_stay {M : TM m n} {q : Fin m} {t : Tape n}
    (h : ¬ HaltsFrom (stay M q) OneState.q0 t) : ¬ HaltsFrom M q t := by
  rintro ⟨k, hk⟩
  cases hr : run (stay M q) k (.running OneState.q0 t) with
  | halted t' => exact h ⟨k, by rw [hr]; rfl⟩
  | running p' t' =>
    rw [stay_running k t t' _ _ hr] at hk
    exact Bool.false_ne_true hk

/-! ## The decider -/

/-- What follows once the run in `q` has ended on tape `t'`: the machine halts
    there, or steps into `p`, which is never left. -/
def after (M : TM m n) (q p : Fin m) (t' : Tape n) : Bool :=
  match M.trans q t'.head with
  | .halt => true
  | .step w d _ =>
    OneState.decide (OneState.restrict M p) OneState.q0 (Tape.move d { t' with head := w })

theorem after_spec (M : TM m n) (q p : Fin m)
    (hp : ∀ s w d q', M.trans p s = .step w d q' → q' = p)
    (hq : ∀ s w d q', M.trans q s = .step w d q' → q' = q ∨ q' = p)
    {t t' : Tape n} {j : Nat} (hj : run M j (.running q t) = .running q t')
    (hno : ∀ w d, M.trans q t'.head ≠ .step w d q) :
    after M q p t' = true ↔ HaltsFrom M q t := by
  unfold after
  cases hM : M.trans q t'.head with
  | halt =>
    refine ⟨fun _ => ⟨j + 1, ?_⟩, fun _ => rfl⟩
    rw [run_add, hj]
    show (step M (.running q t')).isHalted = true
    rw [step_running_halt hM]
    rfl
  | step w d q' =>
    have hq' : q' = p := by
      rcases hq _ _ _ _ hM with h1 | h1
      · exact absurd (h1 ▸ hM) (hno w d)
      · exact h1
    rw [hq'] at hM
    have hrun : run M (j + 1) (.running q t) =
        .running p (Tape.move d { t' with head := w }) := by
      rw [run_add, hj]
      exact step_running_step hM
    show OneState.decide (OneState.restrict M p) OneState.q0
        (Tape.move d { t' with head := w }) = true ↔ HaltsFrom M q t
    refine (OneState.decide_restrict M p hp _).trans ?_
    show Halts M (.running p (Tape.move d { t' with head := w })) ↔ Halts M (.running q t)
    rw [← hrun]
    exact OneState.halts_run_iff M (j + 1) _

/-- Decide halting from a state `q` whose instructions lead back to `q` or on
    to `p`, where `p` is never left. -/
def decideBefore (M : TM m n) (q p : Fin m) (t : Tape n) : Bool :=
  if h : OneState.decide (stay M q) OneState.q0 t = true then
    after M q p (endTape (stay M q) (.running OneState.q0 t)
      ((OneState.decidedBy (stay M q) OneState.q0 t).1 h))
  else false

theorem decideBefore_spec (M : TM m n) (q p : Fin m)
    (hp : ∀ s w d q', M.trans p s = .step w d q' → q' = p)
    (hq : ∀ s w d q', M.trans q s = .step w d q' → q' = q ∨ q' = p) (t : Tape n) :
    decideBefore M q p t = true ↔ HaltsFrom M q t := by
  unfold decideBefore
  split
  · next h =>
    have hh := (OneState.decidedBy (stay M q) OneState.q0 t).1 h
    obtain ⟨k, hk⟩ := run_endTape (stay M q) _ hh
    obtain ⟨j, hj, hno⟩ := stay_halted k t _ OneState.q0 hk
    exact after_spec M q p hp hq hj hno
  · next h =>
    refine ⟨fun hf => absurd hf Bool.false_ne_true, fun hhalt => ?_⟩
    exact absurd hhalt (not_halts_of_stay fun hs =>
      h ((OneState.decidedBy (stay M q) OneState.q0 t).2 hs))

/-! ## Two states -/

/-- Test that no instruction of `p` leads to another state. -/
def neverLeftB (M : TM m n) (p : Fin m) : Bool :=
  !(anyFin n fun s =>
    match M.trans p s with
    | .halt => false
    | .step _ _ q' => !decide (q' = p))

omit [NeZero n] in
theorem neverLeft_of_check (M : TM m n) (p : Fin m) (h : neverLeftB M p = true) :
    ∀ s w d q', M.trans p s = .step w d q' → q' = p := by
  intro s w d q' hs
  have h1 : anyFin n (fun s =>
      match M.trans p s with
      | .halt => false
      | .step _ _ q' => !decide (q' = p)) = false := by
    simpa [neverLeftB] using h
  have h2 := anyFin_eq_false_iff.1 h1 s
  simp only [hs] at h2
  simpa using h2

/-- The decider for a two-state machine whose state `p` is never left. -/
def decideFrom (M : TM 2 n) (p q : Fin 2) (t : Tape n) : Bool :=
  if q = p then OneState.decide (OneState.restrict M p) OneState.q0 t
  else decideBefore M q p t

/-- **A two-state machine with a state that is never left is decidable.** -/
theorem machineDecidedBy_from (M : TM 2 n) (p : Fin 2)
    (hp : ∀ s w d q', M.trans p s = .step w d q' → q' = p) :
    MachineDecidedBy M (decideFrom M p) := by
  intro q t
  unfold decideFrom
  split
  · next h =>
    rw [h]
    exact OneState.decide_restrict M p hp t
  · next h =>
    refine decideBefore_spec M q p hp (fun s w d q' _ => ?_) t
    by_cases hq' : q' = p
    · exact Or.inr hq'
    · refine Or.inl (Fin.ext ?_)
      have h1 : q.val ≠ p.val := fun e => h (Fin.ext e)
      have h2 : q'.val ≠ p.val := fun e => hq' (Fin.ext e)
      have := q.isLt
      have := p.isLt
      have := q'.isLt
      omega

/-- The decider for a two-state machine in which one state cannot reach the
    other. -/
def decide (M : TM 2 n) (q : Fin 2) (t : Tape n) : Bool :=
  if neverLeftB M 0 then decideFrom M 0 q t else decideFrom M 1 q t

/-- **Halting is decidable for every two-state machine in which one state
    cannot reach the other.** -/
theorem machineDecidedBy (M : TM 2 n) (h : (neverLeftB M 0 || neverLeftB M 1) = true) :
    MachineDecidedBy M (decide M) := by
  intro q t
  unfold decide
  cases h0 : neverLeftB M 0 with
  | true =>
    simp only [if_true]
    exact machineDecidedBy_from M 0 (neverLeft_of_check M 0 h0) q t
  | false =>
    rw [h0, Bool.false_or] at h
    simp only [Bool.false_eq_true, if_false]
    exact machineDecidedBy_from M 1 (neverLeft_of_check M 1 h) q t

/-- The two-state machines in which one state cannot reach the other, as a
    family. -/
def family : Family 2 n where
  test M := neverLeftB M 0 || neverLeftB M 1
  decide := decide
  sound := machineDecidedBy

end NeverLeft

end Utmost
