import Decidability.M4N2.Gliders.T19M7.Programs.TriTimerFate

/-!
# Multiplying M7 inputs by powers of four

If the original program survives three restarts, every larger input
in the same progression halts on the second visit.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

variable {w v u : Word}
local notation "M" => Double.Seven.start

theorem scaled_step (a : F n%2=0) (b : E (F (F n))) :
    HaltAt 1 (4*n) := by
  constructor
  · intro i l
    rw [show i=0 by omega,nth,low,a]
  · change F (F (4*n))%2=1
    rw [four a,Double.Seven.base b]
    have := b.pos; omega

theorem scaled_again (p : HaltAt 1 n) : HaltAt 1 (4*n) :=
  scaled_step (p.before _ (by decide : 0<1)) (odd_E p.last)

theorem scale (a : F n%2=0) (b : E (F (F n))) (k : Nat) :
    HaltAt 1 (4^(k+1)*n) := by
  induction k with
  | zero => exact scaled_step a b
  | succ k ih =>
    rw [Nat.pow_succ 4 (k+1),Nat.mul_comm (4^(k+1)) 4,Nat.mul_assoc]
    exact scaled_again ih

theorem scale_live (p : LiveAt n) (k) :
    HaltAt 1 (4^(k+1)*n) :=
  scale (p 1).2 (live_E p 2) k

theorem different (p : LiveAt n) (q : LiveAt (4^k*n)) : k=0 := by
  cases k with
  | zero => rfl
  | succ j => exact (no_hit q ⟨_,(scale_live p j).last⟩).elim

theorem fixed_live (a : 0<n) (g : F n=n) : LiveAt n := by
  have t : n%2=0 := by
    by_cases h : n%2=1
    · obtain ⟨_,_,u,_⟩ := unique_odd (n:=n) (x:=n/2) (by omega)
      omega
    omega
  intro i
  induction i with
  | zero => exact ⟨a,t⟩
  | succ i ih => rw [nth,g]; exact ih

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
