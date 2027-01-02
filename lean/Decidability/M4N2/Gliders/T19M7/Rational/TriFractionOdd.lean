import Decidability.M4N2.Gliders.T19M7.Rational.TriFractionRatio

/-!
# There is exactly one positive rational cycle visiting an odd numerator

Use the late-odd theorem on a lifted integer trajectory.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u x y : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

theorem Pure.odd (v : Pure q n) (p : loss q n%2=1) :
    Pure 6 n ∧ (loss 6 n=144133 ∨ loss 6 n=396497) := by
  have g : 0<q := v.length
  have a := v.parity (q*3)
  rw [v.values,v.same,p] at a
  have b := After.universal (by omega : 4≤q+q*3) a.symm
  have h : q+q*3+18+6*(3*q-3)=q*22 := by omega
  have h₁ : ∀ i, G (nth i n)=G (nth (q+q*3+18+6*(3*q-3)+i) n) :=
    fun i => by rw [h]; exact v.times i 22
  have u := After.forced (by omega : 4≤q+q*3) a.symm
  have w : Pure 6 n := by
    refine ⟨by decide,v.positive,fun i => ?_⟩
    have d := u (6*(3*q-3)+i)
    rw [h₁ i,h₁ (6+i),show q+q*3+18+6*(3*q-3)+i=q+q*3+18+(6*(3*q-3)+i) by omega,
      show q+q*3+18+6*(3*q-3)+(6+i)=q+q*3+18+6+(6*(3*q-3)+i) by omega]
    exact d
  have z : loss 6 (nth (q*22) n)=loss 6 n := by
    have t := (v.next (q*22)).ratio (w.next (q*22))
    rw [v.same,v.ratio w] at t
    exact (Nat.eq_of_mul_eq_mul_left (M_pos g) t).symm
  have f := loss_eq 6 (nth (q*22) n)
  rw [z,show 2^6=64 by decide] at f
  refine ⟨w,?_⟩
  rcases b with b|b <;> have t := (b (3*q-3)).jump <;> rw [h] at t <;> omega

theorem odd_necessary (c : b%2=1) (p : x%2=1) (g : 0<q) (e : run b q x=x) :
    63*x=b*144133 ∨ 63*x=b*396497 := by
  obtain ⟨n,h,v,_,_⟩ := all_periods c (by omega) g e
  have t := congrArg (· % 2) h
  simp only [Nat.mul_mod (M q),Nat.mul_mod b,M_odd g,c,Nat.one_mul,Nat.mod_mod,p] at t
  obtain ⟨w,d⟩ := v.odd t.symm
  have z := congrArg (M 6*·) h
  rw [Nat.mul_left_comm (M 6) b,v.ratio w,Nat.mul_left_comm (M 6) (M q),
    Nat.mul_left_comm b (M q)] at z
  have f : 63*x=b*loss 6 n := Nat.eq_of_mul_eq_mul_left (M_pos g) z
  rcases d with d|d <;> rw [d] at f <;> omega

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
theorem steps : R 63 144133=287636 ∧ R 63 287636=198280 ∧ R 63 198280=396497 ∧
    R 63 396497=790096 ∧ R 63 790096=72098 ∧ R 63 72098=144133 := by
  decide +kernel

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction
