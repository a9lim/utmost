import Utmost.TM

namespace Utmost

/-- Configuration `c` eventually reaches a halted configuration under `M`. -/
def Halts {m n : Nat} [NeZero n] (M : TM m n) (c : Config m n) : Prop :=
  ∃ k, (run M k c).isHalted = true

/-- `M` halts when started in state `q` on finite-support tape `t`. -/
def HaltsFrom {m n : Nat} [NeZero n] (M : TM m n) (q : Fin m) (t : Tape n) : Prop :=
  Halts M (.running q t)

/-- `M` halts when started in state `0` (`A`) on the all-blank tape. -/
def HaltsBlank {m n : Nat} [NeZero m] [NeZero n] (M : TM m n) : Prop :=
  HaltsFrom M ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ Tape.blank

theorem run_halted {m n : Nat} [NeZero n] (M : TM m n) (k : Nat) (t : Tape n) :
    run M k (.halted t) = .halted t := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem run_add {m n : Nat} [NeZero n] (M : TM m n) (a b : Nat) (c : Config m n) :
    run M (a + b) c = run M b (run M a c) := by
  induction a generalizing c with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (step M c)

theorem run_running_of_no_halt {m n : Nat} [NeZero n] (M : TM m n)
    (hno : ∀ q s, M.trans q s ≠ .halt) :
    ∀ (k : Nat) (q : Fin m) (t : Tape n), (run M k (.running q t)).isHalted = false := by
  intro k
  induction k with
  | zero =>
    intro q t
    rfl
  | succ k ih =>
    intro q t
    change (run M k (step M (.running q t))).isHalted = false
    unfold step
    cases h : M.trans q t.head with
    | halt => exact absurd h (hno q t.head)
    | step w d q' => exact ih q' _

/-- Any Turing machine with zero `.halt` transitions never halts on any finite tape. -/
theorem not_halts_of_no_halt_trans {m n : Nat} [NeZero n] (M : TM m n)
    (hno : ∀ q s, M.trans q s ≠ .halt) (q : Fin m) (t : Tape n) :
    ¬ HaltsFrom M q t := by
  rintro ⟨k, hk⟩
  rw [run_running_of_no_halt M hno k q t] at hk
  exact Bool.false_ne_true hk

end Utmost
