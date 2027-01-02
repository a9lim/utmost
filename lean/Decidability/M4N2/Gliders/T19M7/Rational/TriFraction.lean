import Decidability.M4N2.Gliders.T19M7.Windows.TriBandUnique

/-!
# Extending the M7 arithmetic function to nonnegative rationals

A numerator x is represented at a fixed positive odd denominator b.
Each subtraction saturates at zero. The same strict size estimate
makes the recursion total on every numerator.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u x y : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

def R (b n : Nat) : Nat :=
  if n=0 then 0 else
  if n%2=1 then 2*R b ((n-b)/2) else
  if evenTwos n then
    let x := R b (n/4)
    if x<n then 2*R b x else 0
  else 2*n-b
termination_by n
decreasing_by all_goals omega

@[simp] theorem zero (b) : R b 0=0 := by rw [R,if_pos rfl]

theorem odd (h : n%2=1) : R b n=2*R b ((n-b)/2) := by
  rw [R,if_neg (by omega),if_pos h]

theorem base (e : E n) : R b (2*n)=4*n-b := by
  have := e.pos
  rw [R,if_neg (by omega),if_neg (by omega),etDouble e.pos,et e,if_neg (by decide)]
  omega

theorem strict (c : b%2=1) (p : 0<n) : R b n<2*n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases E.full p with e | ⟨i,rfl,e⟩
    · rcases e.split with ⟨i,rfl⟩ | ⟨i,rfl,d⟩
      · rw [odd (by omega)]
        by_cases f : (2*i+1-b)/2=0
        · rw [f,zero]; omega
        have := ih ((2*i+1-b)/2) (by omega) (by omega)
        omega
      · rw [R,if_neg (by omega),if_neg (by omega),if_pos (et e),show 4*i/4=i by omega]
        dsimp only
        have := ih i (by omega) d.pos
        rw [if_pos (by omega)]
        by_cases f : R b i=0
        · rw [f,zero]; omega
        have := ih (R b i) (by omega) (by omega)
        omega
    · rw [base e]; omega

theorem le (c : b%2=1) (n) : R b n≤2*n := by
  cases n with
  | zero => rw [zero]; omega
  | succ n => exact Nat.le_of_lt (strict c (Nat.succ_pos _))

theorem four (c : b%2=1) (e : E n) : R b (4*n)=2*R b (R b n) := by
  have := strict c e.pos
  rw [R,if_neg (by omega),if_neg (by omega),if_pos (et e.four),show 4*n/4=n by omega]
  dsimp only
  rw [if_pos (by omega)]

theorem mul_odd (g : a%2=1) (c : b%2=1) : (a*b)%2=1 := by rw [Nat.mul_mod,g,c]

theorem mul_E (g : a%2=1) (e : E n) : E (a*n) := by
  induction e with
  | odd k =>
    have := mul_odd g (show (2*k+1)%2=1 by omega)
    exact (show 2*(a*(2*k+1)/2)+1=a*(2*k+1) by omega) ▸ E.odd _
  | four _ ih => rw [Nat.mul_left_comm]; exact ih.four

theorem scale (g : a%2=1) (c : b%2=1) (n) :
    R (a*b) (a*n)=a*R b n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases p : n=0
    · rw [p,Nat.mul_zero,zero,zero,Nat.mul_zero]
    rcases E.full (Nat.pos_of_ne_zero p) with e | ⟨i,rfl,e⟩
    · rcases e.split with ⟨i,rfl⟩ | ⟨i,rfl,d⟩
      · have d : 2*((2*i+1-b)/2)=2*i+1-b := by omega
        have h : (a*(2*i+1)-a*b)/2=a*((2*i+1-b)/2) := by
          have u := congrArg (a*·) d
          rw [Nat.mul_left_comm,Nat.mul_sub] at u; omega
        have v : (2*i+1)%2=1 := by omega
        rw [odd (mul_odd g v),h,ih _ (by omega),odd v,Nat.mul_left_comm 2 a]
      · have l := strict c d.pos
        rw [Nat.mul_left_comm a 4,four (mul_odd g c) (mul_E g d),
          ih i (by omega),ih _ (by omega),four c d,Nat.mul_left_comm 2 a]
    · rw [Nat.mul_left_comm a 2,base (mul_E g e),base e,Nat.mul_sub,
        Nat.mul_left_comm 4 a]

theorem single (n) : R 1 n=F n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases p : n=0
    · rw [p,zero,Double.Seven.zero]
    rcases E.full (Nat.pos_of_ne_zero p) with e | ⟨i,rfl,e⟩
    · rcases e.split with ⟨i,rfl⟩ | ⟨i,rfl,d⟩
      · rw [odd (by omega),show (2*i+1-1)/2=i by omega,ih _ (by omega),Double.Seven.odd]
      · have := Double.Seven.bound d.pos
        rw [four (by decide) d,ih i (by omega),ih _ (by omega),Double.Seven.nested d]
    · rw [base e,Double.Seven.base e]

theorem whole (c : b%2=1) (n) : R b (b*n)=b*F n := by
  have t := scale c (by decide : 1%2=1) n
  rwa [Nat.mul_one,single] at t

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction
