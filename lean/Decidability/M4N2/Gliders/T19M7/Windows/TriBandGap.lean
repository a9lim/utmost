import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeed
import Decidability.M4N2.Gliders.T19M7.Iteration.TriAfterCycle

/-!
# Compressing an arbitrarily high suffix for a fixed gap bound

Save the low bits and whether the rest is zero or has even or odd
valuation at two. Positive suffixes require only two representatives.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

def tail (t : Nat) := if t=0 then 0 else if evenTwos t then 1 else 2

theorem tail_odd (t) : tail (2*t+1)=1 := by
  rw [tail,if_neg (by omega),et (.odd _),if_pos rfl]

theorem tail_range (t) : tail t ≤ 2 := by unfold tail; (split <;> try split) <;> decide

theorem tail_zero (t) : tail t=0 ↔ t=0 := by
  unfold tail
  (split <;> try split) <;> constructor <;> intro <;> omega

theorem tail_double (p : 0<t) : tail (2*t)=3-tail t := by
  unfold tail
  rw [if_neg (by omega : 2*t≠0),if_neg (by omega : t≠0),etDouble p]
  cases evenTwos t <;> rfl

theorem tail_self (t) : tail (tail t)=tail t := by
  have := tail_range t
  generalize tail t=x at *
  match x with
  | 0 | 1 | 2 => decide +kernel
  | _+3 => exfalso; omega

theorem strip (p : 0<t) : ∃ h u, t=2^h*(2*u+1) ∧ tail t=h%2+1 := by
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases v : t%2=1
    · obtain ⟨u,rfl⟩ : ∃ u,t=2*u+1 := ⟨t/2,by omega⟩
      exact ⟨0,u,by rw [Nat.pow_zero,Nat.one_mul],tail_odd u⟩
    obtain ⟨b,rfl⟩ : ∃ b,t=2*b := ⟨t/2,by omega⟩
    obtain ⟨h,u,e,f⟩ := ih b (by omega) (by omega)
    refine ⟨h+1,u,?_,?_⟩
    · rw [e,Nat.pow_succ',Nat.mul_assoc]
    · rw [tail_double (by omega),f]; omega

def key (k n : Nat) := n%2^k + 2^k*tail (n/2^k)

def Same (k n m : Nat) : Prop := key k n=key k m

theorem key_of (l : r<2^k) (t) :
    key k (r+2^k*t)=r+2^k*tail t := by
  rw [key,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),Nat.div_eq_of_lt l,Nat.zero_add]

theorem key_range (k n) : key k n < 3*2^k := by
  have t := Nat.mul_le_mul_left (2^k) (tail_range (n/2^k))
  have a := Nat.mod_lt n (Nat.two_pow_pos k)
  unfold key; omega

theorem same_key (k n) : Same k n (key k n) := by
  unfold Same
  conv => rhs; arg 2; unfold key
  rw [key_of (Nat.mod_lt n (Nat.two_pow_pos k)),tail_self]
  rfl

theorem pair (l : r<2^k) (e : tail t=tail u) :
    Same k (r+2^k*t) (r+2^k*u) := by rw [Same,key_of l,key_of l,e]

theorem Same.data (v : Same k n m) :
    ∃ r t u, r<2^k ∧ tail t=tail u ∧ n=r+2^k*t ∧ m=r+2^k*u := by
  have a := Nat.mod_lt n (Nat.two_pow_pos k)
  have b := Nat.mod_lt m (Nat.two_pow_pos k)
  rw [Same,key,key] at v
  have f := congrArg (· % 2^k) v
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
    Nat.mod_eq_of_lt b] at f
  refine ⟨_,_,m/2^k,a,?_,(Nat.mod_add_div n (2^k)).symm,?_⟩
  · exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
      (show 2^k*tail (n/2^k)=2^k*tail (m/2^k) by omega)
  · rw [f,Nat.mod_add_div]

theorem Same.stats (e : Same (k+1) n m) : (n=0 ↔ m=0) ∧ n%2=m%2 := by
  obtain ⟨r,t,u,_,a,rfl,rfl⟩ := e.data
  have v : t=0 ↔ u=0 := by rw [←tail_zero t,←tail_zero u,a]
  have z : 2^(k+1)≠0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  constructor
  · simp only [Nat.add_eq_zero_iff,Nat.mul_eq_zero,z,false_or,v]
  · rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]; omega

theorem clip_at (l : r<2^(k+1)) (t) :
    clip k (r+2^(k+1)*t)=r := by rw [clip,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

theorem share (l : r<2^(k+1)) (g : G (r+2^(k+1)*t)<2*r) :
    G (r+2^(k+1)*t)=G (r+2^(k+1)*u) := by
  have a := cut_gap k (r+2^(k+1)*t)
  have b := cut_gap k (r+2^(k+1)*u)
  rw [clip_at l] at a b
  omega

theorem next_bit (l : r<2^k) (u) : clip k (r+2^k*(2*u+1))=r+2^k := by
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,←Nat.mul_assoc,
    ←Nat.pow_succ',←Nat.add_assoc,show r+2^(k+1)*u+2^k=r+2^k+2^(k+1)*u by omega]
  exact clip_at (by rw [Nat.pow_succ]; omega) _

theorem bit_gap (l : r<2^k) (g : G (r+2^k*(2*u+1))<2*(r+2^k)) :
    G (r+2^k*(2*u+1))=G (r+2^k) ∧ 0<F (r+2^k) := by
  have a := cut_gap k (r+2^k*(2*u+1))
  rw [next_bit l,Nat.min_eq_left (Nat.le_of_lt g)] at a
  exact ⟨a.symm,by have := gap_eq (r+2^k); omega⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window
