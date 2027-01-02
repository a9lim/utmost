import Decidability.M4N2.Gliders.M7.Rotate

/-!
# Predicting a continuing power by ordinary returns

A power of k inner operations applied to 00x can only return
again if the first 2k ordinary returns on x succeed, or the
(2k−1)-st reaches an odd count. Both descriptions give the
output exactly. Two further returns force the odd count at
2k+2 or 2k−1.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m i j : Nat} {x y z u v : Word}

def Prediction (k : Nat) (x y : Word) : Prop :=
  (∃ t, Series (2*k) x t ∧ y = P t) ∨
  (∃ n a b i j t, k = n+1 ∧ Series (2*n+1) x (uneven a b i j t) ∧ y = rotate a b i j t)

theorem Prediction.prepend (p : Prediction k x y) (r : R turn u v) (s : R turn v x) :
    Prediction (k+1) u y := by
  rcases p with ⟨t,h,e⟩ | ⟨n,a,b,i,j,t,rfl,h,e⟩
  · exact .inl ⟨t,.cons r (.cons s h),e⟩
  · exact .inr ⟨n+1,a,b,i,j,t,rfl,.cons r (.cons s h),e⟩

theorem predict (g : Safe x) (p : Power turn k (P x) y) (q : R turn y z) :
    Prediction k x y := by
  induction k generalizing x with
  | zero =>
    cases p
    exact .inl ⟨_,.nil,rfl⟩
  | succ k ih =>
    obtain ⟨_,r⟩ := power_returns p q
    cases p with
    | more h t =>
      rcases rotate_cases g h r with ⟨_,_,f,s,rfl⟩ | ⟨a,b,i,j,t',f,rfl⟩
      · exact (ih (safe_result s) t).prepend f s
      · obtain rfl := end_power (rotate_covered _ _ _ _ _) t q
        cases t
        exact .inr ⟨0,_,_,_,_,_,rfl,.cons f .nil,rfl⟩

theorem Series.power (p : Series (2*k) x y) : Power turn k (P x) (P y) := by
  induction k generalizing x with
  | zero => cases p; exact .refl
  | succ k ih =>
    cases p with
    | cons h t =>
      cases t with
      | cons s u => exact .more (.even (.pair h (.even s))) (ih u)

theorem Prediction.power (p : Prediction k x y) : Power turn k (P x) y := by
  rcases p with ⟨t,h,rfl⟩ | ⟨n,a,b,i,j,t,rfl,h,rfl⟩
  · exact h.power
  · induction n generalizing x with
    | zero =>
      cases h with
      | cons r s =>
        cases s
        exact .single (rotate_one r)
    | succ n ih =>
      cases h with
      | cons r s =>
        cases s with
        | cons f h => exact .more (.even (.pair r (.even f))) (ih h)

theorem Series.finish (p : Series k x y) (h : Ends n y) : Ends (n+k) x := by
  induction p with
  | nil => exact h
  | cons r _ ih => exact (ih h).prepend r

theorem pair_ends (p : R turn (P x) y) (q : R turn y z) : Ends 2 x := by
  obtain ⟨_,_,f,g,rfl⟩ := can_strip p q
  exact ⟨_,.cons f (.cons g .nil),off_of_zero q⟩

theorem count_cases (g : Safe x) (p : Power turn k (P x) y) (q : R turn y z)
    (r : R turn z u) : Ends (2*k+2) x ∨ Ends (2*k-1) x := by
  rcases predict g p q with ⟨t,h,rfl⟩ | ⟨n,a,b,i,j,t,rfl,h,rfl⟩
  · rw [Nat.add_comm (2*k) 2]
    exact .inl (h.finish (pair_ends q r))
  · rw [show 2*(n+1)-1 = 2*n+1 by omega]
    exact .inr ⟨_,h,a,_,rfl⟩

end Decidability.M4N2.Gliders.M7
