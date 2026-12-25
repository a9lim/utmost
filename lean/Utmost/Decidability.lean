import Utmost.Halting

namespace Utmost

/-- Soundness and completeness of a computable halting decider for the entire
    class `TM m n` over all starting states and finite-support tapes. -/
def DecidedBy {m n : Nat} [NeZero n]
    (decide : TM m n → Fin m → Tape n → Bool) : Prop :=
  ∀ (M : TM m n) (q : Fin m) (t : Tape n), decide M q t = true ↔ HaltsFrom M q t

/-- Soundness and completeness of a computable halting decider for one fixed machine. -/
def MachineDecidedBy {m n : Nat} [NeZero n] (M : TM m n)
    (decide : Fin m → Tape n → Bool) : Prop :=
  ∀ (q : Fin m) (t : Tape n), decide q t = true ↔ HaltsFrom M q t

/-- Primitive-recursive boolean existential over `Fin k`. -/
def anyFin : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p ⟨k, Nat.lt_succ_self k⟩ || anyFin k (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem anyFin_eq_false_iff {k : Nat} {p : Fin k → Bool} :
    anyFin k p = false ↔ ∀ i : Fin k, p i = false := by
  induction k with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    simp only [anyFin, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨hlast, hrest⟩ i
      by_cases h : i.val < k
      · exact hrest ⟨i.val, h⟩
      · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := by
          apply Fin.ext
          have := i.isLt
          dsimp
          omega
        rw [heq]
        exact hlast
    · intro hall
      exact ⟨hall ⟨k, Nat.lt_succ_self k⟩, fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩

/-- Computable check whether `M` contains at least one `.halt` transition. -/
def hasHaltTransB {m n : Nat} (M : TM m n) : Bool :=
  anyFin m (fun q => anyFin n (fun s => match M.trans q s with | .halt => true | .step _ _ _ => false))

theorem no_halt_trans_of_hasHaltTransB_false {m n : Nat} (M : TM m n)
    (h : hasHaltTransB M = false) : ∀ q s, M.trans q s ≠ .halt := by
  rw [hasHaltTransB, anyFin_eq_false_iff] at h
  intro q s hhalt
  have hq := h q
  rw [anyFin_eq_false_iff] at hq
  have hs := hq s
  rw [hhalt] at hs
  exact Bool.noConfusion hs

end Utmost
