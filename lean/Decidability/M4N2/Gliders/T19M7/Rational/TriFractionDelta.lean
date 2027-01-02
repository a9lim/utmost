import Decidability.M4N2.Gliders.T19M7.Rational.TriFractionBound

/-!
# Detecting an M7 return by the odd part of a T19 increment

The full q-bit multiplier 2^q−1 gives an exact cycle. Smaller
multipliers allow drift in the high bits.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u x y : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

theorem growth (u : 0<q) (v : IterA q m x) : 2^q*m<x := by
  cases v with
  | start => omega
  | @next i m y x e p =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (Double.grows e) (Nat.two_pow_pos _)) p.grows

theorem space (u : 0<q) (v : IterA q m (m+2^k*t)) (l : t<2^q) :
    0<t ∧ m<2^k := by
  have p := growth u v
  rw [M_eq q,Nat.add_mul,Nat.one_mul] at p
  have d : 0<t := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.mul_zero] at p; omega)
  refine ⟨d,?_⟩
  apply Nat.lt_of_not_ge
  intro r
  have h := Nat.mul_le_mul_right t r
  have s := Nat.mul_le_mul_right m (show t≤M q by have := M_eq q; omega)
  rw [Nat.mul_comm m t] at h
  omega

theorem align (p : 0<m) (a : 0<n) (s : m+n=2^k) (r : t+z=M q) :
    IterA q m (m+2^k*t) ↔ nth q n=n+2^k*z := by
  have e : 2^(k+q)=m+2^k*t+(n+2^k*z) := by
    rw [Nat.pow_add,M_eq q,←r,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  constructor
  · intro h
    have := reflectSteps s p h (by omega)
    omega
  · intro h
    obtain ⟨y,f,l⟩ := unreflectSteps s p (i:=q) (by omega)
    have := reflectSteps s p f l
    rwa [show m+2^k*t=y by omega]

theorem delta (u : 0<q) (p : 0<m) (v : IterA q m (m+2^k*t)) (l : t<2^q) :
    ∃ n z, 0<n ∧ m+n=2^k ∧ t+z=M q ∧ nth q n=n+2^k*z ∧
      Pure q n ∧ loss q n+M q*m=2^k*t := by
  have a := (space u v l).2
  obtain ⟨z,r⟩ : ∃ z, t+z=M q := ⟨M q-t,by have := M_eq q; omega⟩
  let n := 2^k-m
  have e : m+n=2^k := by unfold n; omega
  have d : 0<n := by omega
  have f := (align p d e r).mp v
  refine ⟨n,z,d,e,r,f,low_pure u d (by omega : n<2^k) f,?_⟩
  have g := loss_eq' q n
  have b := congrArg (M q*·) e
  rw [Nat.mul_add,Nat.mul_comm (M q) (2^k),←r,Nat.mul_add] at b
  rw [r] at b
  omega

theorem from_low (u : 0<q) (a : 0<n) (s : n<2^k) (v : nth q n=n+2^k*z) :
    ∃ m t, 0<m ∧ m+n=2^k ∧ t+z=M q ∧ t<2^q ∧ IterA q m (m+2^k*t) := by
  have g : z<M q := by
    have := loss_pos u a
    have := loss_eq' q n
    by_cases h : z<M q
    · exact h
    have r := Nat.mul_le_mul_right n (Nat.le_of_not_gt h)
    have t := Nat.mul_le_mul_right z (Nat.le_of_lt s)
    rw [Nat.mul_comm n z] at t
    omega
  have p : 0<2^k-n := by omega
  have e : 2^k-n+n=2^k := by omega
  have b : M q-z+z=M q := by omega
  exact ⟨_,_,p,e,b,by have := M_eq q; omega,(align p a e b).mpr v⟩

def ShortOdd (q d : Nat) := ∃ k t, t%2=1 ∧ t<2^q ∧ d=2^k*t

theorem short_iff (q d) :
    ShortOdd q d ↔ ∃ k t, 0<t ∧ t<2^q ∧ d=2^k*t := by
  constructor
  · rintro ⟨k,t,h,l,f⟩
    exact ⟨k,t,by omega,l,f⟩
  · rintro ⟨k,t,h,l,rfl⟩
    obtain ⟨i,u,rfl,_⟩ := Window.strip h
    have := Nat.le_mul_of_pos_left (2*u+1) (Nat.two_pow_pos i)
    exact ⟨k+i,2*u+1,by omega,by omega,by rw [Nat.pow_add,Nat.mul_assoc]⟩

theorem short_delta (p : 0<m) (u : 0<q) (v : IterA q m y) (l : ShortOdd q (y-m)) :
    ∃ n k z, 0<n ∧ m+n=2^k ∧ nth q n=n+2^k*z ∧
      Pure q n ∧ loss q n+2^q*m=y := by
  obtain ⟨k,t,_,g,h⟩ := l
  have a := growth u v
  have d := Nat.le_mul_of_pos_left m (Nat.two_pow_pos q)
  have f : y=m+2^k*t := by omega
  rw [f] at v
  obtain ⟨n,z,b,s,_,r,e,w⟩ := delta u p v g
  exact ⟨n,k,z,b,s,r,e,by rw [M_eq q,Nat.add_mul,Nat.one_mul]; omega⟩

theorem cycle_delta (u : 0<q) :
    RationalCycle q x ↔ ∃ m y, 0<m ∧ IterA q m y ∧
      ShortOdd q (y-m) ∧ x+2^q*m=y := by
  constructor
  · intro h
    obtain ⟨n,z,a,l,_,r,_,rfl⟩ := h.lift Nat.lt_two_pow_self
    obtain ⟨m,t,p,e,_,s,f⟩ := from_low u a l r
    obtain ⟨b,w⟩ := space u f s
    refine ⟨_,_,p,f,(short_iff _ _).mpr ⟨_,_,b,s,Nat.add_sub_cancel_left _ _⟩,?_⟩
    obtain ⟨i,_,_,ei,_,_,_,g⟩ := delta u p f s
    rw [show i=n by omega] at g
    rw [M_eq q,Nat.add_mul,Nat.one_mul]
    omega
  · rintro ⟨m,y,p,f,s,rfl'⟩
    obtain ⟨n,_,_,_,_,_,v,b⟩ := short_delta p u f s
    rw [show x=loss q n by omega]
    exact v.rational

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction
