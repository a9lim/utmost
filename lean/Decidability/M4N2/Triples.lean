import Utmost.TM

/-!
# Cutting before the first triple of ones

A scan that never creates a triple can use this prefix whenever
preserving the triple count forces it to stop short of the cut.
-/

namespace Decidability.M4N2.Triples

def triple : List (Fin 2) → Bool
  | 1 :: 1 :: 1 :: _ => true
  | _ => false

def bad : List (Fin 2) → Nat
  | [] => 0
  | i :: x => bad x + (triple (i :: x)).toNat

def cut : List (Fin 2) → List (Fin 2)
  | [] => []
  | i :: x => if triple (i :: x) then [] else i :: cut x

theorem suffix (x) : ∃ t, cut x ++ t = x := by
  induction x with
  | nil => exact ⟨[],rfl⟩
  | cons i x ih =>
    obtain ⟨t,h⟩ := ih
    rw [cut]
    split
    · exact ⟨_,rfl⟩
    exact ⟨t,congrArg (i :: ·) h⟩

theorem clean (x) : bad (cut x) = 0 := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    rw [cut]
    cases h : triple (i :: x) with
    | true => rfl
    | false =>
      have g : triple (i :: cut x) = false := by
        obtain ⟨t,ht⟩ := suffix x
        rw [← ht] at h
        unfold triple
        split
        · rename_i he
          change triple ((i :: cut x) ++ t) = false at h
          rw [he] at h
          contradiction
        · rfl
      change bad (i :: cut x) = 0
      rw [bad, ih, g]
      rfl

end Decidability.M4N2.Triples
