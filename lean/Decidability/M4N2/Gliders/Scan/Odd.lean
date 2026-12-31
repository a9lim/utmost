import Decidability.M4N2.Gliders.Scan.Beyond

/-!
# Only an odd initial run followed by another one needs work

Pairs of leading ones can be evaluated directly if they lead
to D or to a stop. A single terminal one (possibly followed by
blanks) runs away as a glider.
-/

namespace Decidability.M4N2.Gliders.Scan

open Utmost

def OddStart (w : Word) : Prop :=
  ∃ n k v, w = put I (2*n+1) (put O (k+1) (I :: v))

def Remaining (p : Kind) :=
  ∀ w, Beyond p w → OddStart w → ∃ a, Eval p w a

variable {p : Kind} {w x : Word}

theorem pairs_done (s : Eval p w .done) (n) : Eval p (put I (2*n) w) .done := by
  induction n with
  | zero => exact s
  | succ n ih => rw [Nat.mul_succ]; exact .done 0 ih

theorem pairs_d (s : Eval p w (.d x)) (n) :
    Eval p (put I (2*n) w) (.d (put O (2*n) x)) := by
  induction n with
  | zero => exact s
  | succ n ih => rw [Nat.mul_succ]; exact .back 0 ih

theorem leading (w : Word) :
    (∃ i, w = put I i []) ∨ (∃ i u, w = put I i (O :: u)) := by
  induction w with
  | nil => exact .inl ⟨0, rfl⟩
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · exact .inr ⟨0, _, rfl⟩
    rcases ih with ⟨i, rfl⟩ | ⟨i, u, rfl⟩
    · exact .inl ⟨i+1, rfl⟩
    · exact .inr ⟨i+1, u, rfl⟩

theorem easy (p : Kind) (w : Word) : (∃ a, Eval p w a) ∨ OddStart w := by
  have two : ∀ i : Nat, (∃ n, i = 2*n) ∨ ∃ n, i = 2*n+1 := by
    intro i
    rcases Nat.lt_or_ge (i%2) 1 with h | h
    · exact .inl ⟨i/2, by omega⟩
    · exact .inr ⟨i/2, by omega⟩
  rcases leading w with ⟨i, rfl⟩ | ⟨i, u, rfl⟩
  · rcases two i with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact .inl ⟨_, pairs_d .blank n⟩
    rw [put, ← put_end]
    exact .inl ⟨_, pairs_done (.last 0) n⟩
  · rcases two i with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact .inl ⟨_, pairs_d (.zero u) n⟩
    rcases split u with ⟨k, rfl⟩ | ⟨k, v, rfl⟩
    · rw [put, ← put_end]
      exact .inl ⟨_, pairs_done (.last (k+1)) n⟩
    · exact .inr ⟨n, k, v, rfl⟩

theorem complete (h : Remaining p) : Total p := by
  apply total_of_beyond
  intro w t
  exact (easy p w).elim id (h w t)

theorem decided_of_remaining (h : Remaining p) :
    MachineDecidedBy (TM.ofCode 4 2 (code p)) (decider (complete h)) :=
  code_decided _

end Decidability.M4N2.Gliders.Scan
