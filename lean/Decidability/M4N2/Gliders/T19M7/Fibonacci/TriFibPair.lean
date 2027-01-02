import Decidability.M4N2.Gliders.T19M7.Fibonacci.TriFibMirror

/-!
# Two adjacent reflected tests suffice
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck

open Depth Tiles.Golden
variable {n m k j i d b a r s t u v x y z : Nat}

def Twin (k n) := 0<fall (fib k-n) ∧ 0<fall (fib (k+1)-n)

theorem fall_pos (p : 0<fall n) : 1<n := by
  by_cases a : n≤1
  · rw [fall_low a] at p; omega
  omega

theorem goto_pos (p : 0<goto n) : 0<fall n := by
  by_cases c : fall n=0
  · rw [goto,c,phi_zero] at p; omega
  omega

theorem gt_zero (p : 0<goto n) : 0<n :=
  Nat.lt_of_lt_of_le (goto_pos p) (fall_le _)

theorem gone (p : 0<goto (goto n)) : 0<fall n := goto_pos (gt_zero p)

theorem contact (p : Twin k n) (l : 0<n) : 1<n := by
  have t := fall_pos p.1
  by_cases r : n=1
  · subst n
    have := edge_pair (show 1<fib k by omega)
    have := p.1
    have := p.2
    omega
  omega

local instance (n : Nat) : Decidable (Nested n) := by unfold Nested; infer_instance

theorem Twin.answer (p : Twin k n) (l : 0<n) : ∃ m, F n m ∧ 0<m ∧ m<fib k := by
  induction k using Nat.strongRecOn generalizing n with
  | _ k ih =>
    have e := contact p l
    have b := fall_pos p.1
    by_cases h : Nested n
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := by
        have := lower2 (show 1<fib k by omega)
        exact ⟨k-2,by omega⟩
      have m := (shrink e h).1
      have t := fall_pos p.2
      have r₁ := p.1
      have r₂ := p.2
      rw [nested_eq e h b] at r₁
      rw [nested_eq (k:=j+1) e h t] at r₂
      obtain ⟨a,u,pa,_⟩ := ih j (by omega) ⟨gt_zero (gt_zero r₁),gt_zero (gt_zero r₂)⟩ m
      rw [F_visible u pa] at r₁ r₂
      obtain ⟨c,v,pc,_⟩ := ih j (by omega) ⟨gone r₁,gone r₂⟩ pa
      rw [goto,goto,F_visible v pc,shift_reflect pc] at r₁ r₂
      have s : 0<Z c := Nat.lt_trans pc (Z_lower _)
      obtain ⟨d,w,pd,_⟩ := ih (j+1) (by omega) ⟨goto_pos r₁,goto_pos r₂⟩ s
      rw [F_visible w pd,shift_reflect pd] at r₁
      rw [←liftZ_pos pc] at w
      refine ⟨_,.nest e h u v w,?_⟩
      rw [liftZ_pos pd]
      have := Z_lower d
      change 0<fib (j+2)-Z d at r₁
      constructor <;> omega
    exact ⟨_,.simple e h,by omega,by omega⟩

theorem twin_iff (l : 0<n) :
    Twin k n ↔ ∃ m, F n m ∧ 0<m ∧ m<fib k := by
  refine ⟨fun p => p.answer l,?_⟩
  rintro ⟨m,f,t,h⟩
  rw [Twin,F_visible f t,F_visible f t]
  have := fib_up k
  constructor <;> omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Zeck
