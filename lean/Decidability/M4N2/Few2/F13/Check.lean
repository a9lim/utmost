import Decidability.M4N2.Few2.F13.Requests

/-!
# A finite test for one return in the block recursion
-/

namespace Decidability.M4N2.Few2.F13.Requests

def check : Nat → Blocks → Option (Exit × Blocks)
  | 0, _ => none
  | _+1, .zero :: .ten :: w => some (.b,Z w)
  | n+1, .zero :: .zero :: .ten :: w =>
    match check n w with
    | none => none
    | some (q,x) => some (q,P (P x))
  | n+1, .ten :: w =>
    match check n w with
    | none => none
    | some (.b,x) => some (.d,Z x)
    | some (.d,x) =>
      match check n (P x) with
      | none => none
      | some (.b,y) => some (.d,P y)
      | some (.d,y) => some (.b,P (P y))
  | _+1, _ => none

theorem check_sound {n w q x} (h : check n w = some (q,x)) : Pure w q x := by
  induction n generalizing w q x with
  | zero => cases h
  | succ n ih =>
    match w with
    | .zero :: .ten :: w => cases h; exact .base
    | .zero :: .zero :: .ten :: w =>
      rw [check] at h
      split at h
      · cases h
      · next g => cases h; exact .push (ih g)
    | .ten :: w =>
      rw [check] at h
      split at h
      · cases h
      · next g => cases h; exact .once (ih g)
      · next g =>
        split at h
        · cases h
        · next j => cases h; exact .twiceB (ih g) (ih j)
        · next j => cases h; exact .twiceD (ih g) (ih j)
    | [] | [.zero] | [.zero,.zero] | .zero :: .zero :: .zero :: _ => cases h

theorem pure_weight {w q x} (h : Pure w q x) : weight w = weight x + loss q := by
  obtain ⟨_,f⟩ := counted h
  exact f.weight_eq

theorem check_complete {n w q x} (h : Pure w q x) (lt : weight w < n) :
    check n w = some (q,x) := by
  induction h generalizing n <;> cases n with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ n =>
    simp only [weight] at lt
    first
    | rfl
    | rename_i _ ih
      rw [check,ih (by omega)]
    | rename_i g _ ih jh
      have e := pure_weight g
      simp only [loss] at e
      rw [check,ih (by omega)]
      dsimp only
      rw [jh (by simp only [weight]; omega)]

theorem test (w) : (∀ x, ¬ Pure w .d x) ∨ ∃ x, Pure w .d x := by
  cases h : check (weight w+1) w with
  | none =>
    left
    intro x g
    rw [check_complete g (Nat.lt_succ_self _)] at h
    cases h
  | some t =>
    rcases t with ⟨q,x⟩
    cases q with
    | b =>
      left
      intro y g
      rw [check_complete g (Nat.lt_succ_self _)] at h
      cases h
    | d => exact .inr ⟨_,check_sound h⟩

end Decidability.M4N2.Few2.F13.Requests
