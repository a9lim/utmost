import Decidability.M4N2.Gliders.T19M7.Windows.TriBandWords

/-!
# Counting suffix types at every binary length

For M7 use the quotient t in [0,2^j). For T19 use t+1.
The difference consists of exchanging zero for a power of two.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

def count (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | i+1 => count f i + f i

def tally (b h : Nat) := count (fun i => if tail (i+1)=b then 1 else 0) h

theorem total (h) : tally 1 h + tally 2 h=h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have p : tail (h+1)≠0 := fun t => Nat.succ_ne_zero _ ((tail_zero _).mp t)
    have := tail_range (h+1)
    rw [tally,tally,count,count]
    rw [tally,tally] at ih
    split <;> split <;> omega

theorem twice_count (h) : tally 1 (2*h)=h+tally 2 h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Nat.mul_succ,tally,count,count]
    rw [tally,tally] at ih
    rw [ih,tally,count,tail_odd,if_pos rfl,
      show 2*h+1+1=2*(h+1) by omega,tail_double (Nat.succ_pos _)]
    rw [Nat.succ_eq_add_one h]
    split <;> split <;> omega

theorem exact_count (j) :
    3*tally 1 (2^j)+j%2=2*2^j+(1-j%2) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [Nat.pow_succ',twice_count]
    have := total (2^j)
    omega

def mass (f : Nat → Nat) (h) := tally 1 h*f 1+tally 2 h*f 2

theorem positive_mass (f : Nat → Nat) (h) :
    count (fun i => f (tail (i+1))) h=mass f h := by
  induction h with
  | zero => simp [count,mass,tally]
  | succ h ih =>
    rw [count,ih,mass,mass,tally,tally,tally,tally,count,count]
    have p : tail (h+1)≠0 := fun t => Nat.succ_ne_zero _ ((tail_zero _).mp t)
    have := tail_range (h+1)
    rw [Nat.add_mul,Nat.add_mul]
    rcases (show tail (h+1)=1 ∨ tail (h+1)=2 by omega) with e|e <;> simp [e] <;> omega

theorem zero_mass (f : Nat → Nat) (h) :
    count (fun i => f (tail i)) h+f (tail h)=f 0+mass f h := by
  rw [←positive_mass]
  induction h with
  | zero => simp only [count, Nat.zero_add,Nat.add_zero]; rfl
  | succ h ih => rw [count,count,ih,Nat.add_assoc]

theorem pow_tail (j) : tail (2^j)=j%2+1 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [Nat.pow_succ',tail_double (Nat.two_pow_pos _),ih]; omega

theorem weight_B (f : Nat → Nat) (e : r<2^k) (j) :
    count (fun i => f (key k (r+2^k*i))) (2^j) + f (r+2^k*(j%2+1)) =
      f r + mass (fun a => f (r+2^k*a)) (2^j) := by
  have t := zero_mass (fun a => f (r+2^k*a)) (2^j)
  simp only [pow_tail,Nat.mul_zero,Nat.add_zero] at t
  simp only [key_of e]
  exact t

theorem weight_A (f : Nat → Nat) (e : r<2^k) (j) :
    count (fun i => f (mate k (r+2^k*i+1))) (2^j) =
      mass (fun a => f (2^k-1-r+2^k*a)) (2^j) := by
  simp only [mate,Nat.add_sub_cancel,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),Nat.div_eq_of_lt e,Nat.zero_add]
  exact positive_mass (fun a => f (2^k-1-r+2^k*a)) (2^j)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window
