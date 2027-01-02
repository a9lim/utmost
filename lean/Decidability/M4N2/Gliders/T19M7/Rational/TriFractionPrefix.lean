import Decidability.M4N2.Gliders.T19M7.Rational.TriFractionDelta

/-!
# Comparing a rational start with a short integral prefix

A common longer integer prefix lets us truncate twice in either order.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u x y : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

theorem integer_cut (l : n<2^k) (t j) :
    nth j n=nth j (n+2^k*t)-2^j*(2^k*t) := by
  have a := run_cut (by decide : 1%2=1) l t j
  have d (z) : run 1 j z=nth j z := by
    simpa only [Nat.one_mul] using run_whole (by decide : 1%2=1) j z
  rwa [d,d] at a

theorem down (c : b%2=1) (l : n<2^k) (s : x+2^k*t=b*n) (j) :
    run b j x=b*nth j n-2^j*(2^k*t) := by
  let i := x+t
  have e : x<2^(k+i) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide : 0<2) (by unfold i; omega))
  have a : t<2^i := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide : 0<2) (by unfold i; omega))
  obtain ⟨m,z,f,g⟩ := residue c a
  let h := 2^i-m
  have y : t+b*h=2^i*(b-z) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm (2^i) b]
    have := Nat.mul_le_mul_left b (Nat.le_of_lt f)
    omega
  have v : x+2^(k+i)*(b-z)=b*(n+2^k*h) := by
    rw [Nat.pow_add,Nat.mul_assoc,←y,Nat.mul_add,←Nat.add_assoc,s,Nat.mul_add,
      Nat.mul_left_comm (2^k) b]
  rw [compare_cut c e v,integer_cut l h,Nat.mul_sub b (nth j _),Nat.pow_add 2 k i,
    Nat.mul_assoc (2^k),←y,Nat.mul_add,Nat.mul_add,
    Nat.mul_left_comm (2^k) b,Nat.mul_left_comm (2^j) b]
  omega

theorem up (c : b%2=1) (l : n<2^k) (s : b*n+2^k*t=x) (j) :
    b*nth j n=run b j x-2^j*(2^k*t) := by
  let i := x+t
  have e : x<2^(k+i) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide : 0<2) (by unfold i; omega))
  have a : t<2^i := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide : 0<2) (by unfold i; omega))
  obtain ⟨m,z,_,g⟩ := residue c a
  have v : x+2^(k+i)*z=b*(n+2^k*m) := by
    rw [Nat.pow_add,Nat.mul_assoc,←s,Nat.add_assoc,←Nat.mul_add,g,Nat.mul_add,
      Nat.mul_left_comm (2^k) b]
  rw [compare_cut c e v,integer_cut l m,Nat.mul_sub,Nat.pow_add,
    Nat.mul_assoc (2^k),Nat.mul_left_comm b (2^j),Nat.mul_left_comm b (2^k),
    ←g,Nat.mul_add,Nat.mul_add]
  omega

theorem shift_return_low (g : 0<q) (p : 0<x) (l : n<2^k)
    (e : x+2^k*t=M q*n) :
    RationalCycle q x ↔ nth q n=n+2^k*t := by
  have v := M_odd g
  have w := M_pos g
  have f : M q*(n+2^k*t)=x+2^q*(2^k*t) := by
    rw [Nat.mul_add,←e,M_eq q,Nat.add_mul,Nat.one_mul]; omega
  have c := down v l e q
  constructor
  · intro a
    have := a.2.2
    exact Nat.eq_of_mul_eq_mul_left w (show M q*nth q n=M q*(n+2^k*t) by omega)
  · intro a
    rw [a,f] at c
    exact ⟨g,p,by omega⟩

theorem down_phase (c : b%2=1) (l : n<2^k) (s : x+2^k*t=b*n)
    (p : 0<run b j x) :
    run b j x+2^j*(2^k*t)=b*nth j n ∧ 0<nth j n ∧ run b j x%2=nth j n%2 := by
  have z := down c l s j
  have h : run b j x+2^j*(2^k*t)=b*nth j n := by omega
  have v := Nat.pos_of_ne_zero (show nth j n≠0 from fun e => by rw [e,Nat.mul_zero] at h; omega)
  refine ⟨h,v,?_⟩
  have a : 0<k := by
    cases k with
    | zero =>
      rw [Nat.pow_zero] at l
      rw [show n=0 by omega,Nat.mul_zero] at s
      rw [show x=0 by omega,run_zero] at p
      omega
    | succ k => omega
  obtain ⟨i,rfl⟩ : ∃ i,k=i+1 := ⟨k-1,by omega⟩
  rw [Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_left_comm (2^j) 2] at h
  have u := congrArg (·%2) h
  rwa [Nat.add_mul_mod_self_left,Nat.mul_mod b,c,Nat.one_mul,Nat.mod_mod] at u

theorem down_gap (c : b%2=1) (l : n<2^k) (s : x+2^k*t=b*n)
    (p : 0<run b (j+1) x) :
    run b (j+1) x+b*G (nth j n)=2*run b j x := by
  have y : 0<run b j x := Nat.pos_of_ne_zero (fun e => by
    rw [run_add,e,run_zero] at p; omega)
  have f := (down_phase c l s y).1
  have a := (down_phase c l s p).1
  have d := congrArg (b*·) (gap_eq (nth j n))
  rw [nth_sum,nth,nth,Nat.pow_succ',Nat.mul_assoc] at a
  rw [Nat.mul_add,Nat.mul_left_comm b 2] at d
  omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction
