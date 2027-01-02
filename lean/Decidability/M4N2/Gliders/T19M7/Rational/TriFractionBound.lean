import Decidability.M4N2.Gliders.T19M7.Rational.TriFractionSix
import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedRay

/-!
# Bounding rational cycles independently of denominator

The finite seed check at width L rules out all new rational cycles
contained in the interval (0, 2^(L−1)].
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u x y : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

theorem Pure.drift (v : Pure q n) (p : Seed.Found k n) :
    ∃ j, 14+2*j≤k ∧ loss q n=M q*root j := by
  obtain ⟨i,j,a,l,f⟩ := p.drift
  have g : ∀ t, i≤t → G (nth t n)=root j := by
    intro t h
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    have d := gap_eq (nth (i+u) n)
    have z := f (u+1)
    rw [←Nat.add_assoc,nth_sum (i+u),nth,nth,Nat.pow_succ',Nat.mul_assoc,
      Nat.mul_left_comm (stride j) 2] at z
    have := f u
    omega
  have w (t) : G (nth t n)=root j := by
    rw [v.times t i]
    exact g _ (by have := Nat.le_mul_of_pos_left i v.length; omega)
  have z : Pure 1 n := ⟨by decide,v.positive,fun t => (w _).trans (w _).symm⟩
  have t := v.ratio z
  have b : loss 1 n=root j := by
    rw [loss,nth,nth,Nat.pow_one]
    exact w 0
  rw [b,show M 1=1 by decide,Nat.one_mul] at t
  exact ⟨j,l,t⟩

theorem finite_gap (c : b%2=1) (p : 0<x) (g : 0<q) (e : run b q x=x)
    (l : Seed.Low (k+1)) (h : Seed.High (k+1))
    (u : ∀ i, 2*run b i x<run b (i+1) x+b*2^(k+1)) :
    Known b x ∨ ∃ j, 14+2*j≤k+1 ∧ x=b*root j := by
  have cases_run (t) : (∃ i, run b i x%2=1) ∨ ∀ i, i<t → run b i x%2≠1 := by
    induction t with
    | zero => exact Or.inr (fun _ z => False.elim (Nat.not_lt_zero _ z))
    | succ t ih =>
      rcases ih with a|a
      · exact Or.inl a
      by_cases d : run b t x%2=1
      · exact Or.inl ⟨_,d⟩
      right; intro i r
      by_cases v : i=t
      · rwa [v]
      exact a i (by omega)
  rcases cases_run q with a|a
  · exact .inl ((odd_iff c g).mp ⟨e,a⟩).1
  obtain ⟨n,v,period,f⟩ := period_map c p g e
  have t : LiveAt (nth q n) := by
    intro i
    rw [←nth_sum]
    have s : run b i x%2≠1 := by rw [run_mod e]; exact a _ (Nat.mod_lt i g)
    exact ⟨v.plus _,by rw [←(f i).1]; omega⟩
  have w : Bounded n (2^(k+1)-1) := by
    intro i
    by_cases v : G (nth i n)<2^(k+1)
    · omega
    have := Nat.mul_le_mul_left b (Nat.le_of_not_gt v)
    have := (f i).2
    have := u i
    omega
  have y := Seed.covered l h t (w.tail _) (by have := Nat.two_pow_pos (k+1); omega)
  obtain ⟨j,d,s⟩ := v.drift y.before
  have b₁ := v.gaps 0
  have b₂ := (f 0).2
  rw [s,run,run,run,whole (M_odd g),Double.Seven.fixed,nth] at b₁
  have r : G n=root j := Nat.eq_of_mul_eq_mul_left (M_pos g)
    (show M q*G n=M q*root j by omega)
  have one : Pure 1 n := by
    apply (v.iff_run (by decide : 0<1)).mpr
    rw [s,run,run,whole (M_odd g),Double.Seven.fixed]
  have z := (period 1 (by decide)).mp one
  rw [z,run,nth,r] at b₂
  exact .inr ⟨j,d,by omega⟩

theorem positive (p : 0<x) (g : 0<q) (e : run b q x=x) (i) :
    0<run b i x := by
  obtain ⟨j,t⟩ := return_shift g e i
  exact Nat.pos_of_ne_zero (fun r => by rw [r,run_zero] at t; omega)

theorem finite_height (c : b%2=1) (p : 0<x) (g : 0<q) (e : run b q x=x)
    (l : Seed.Low (k+1)) (h : Seed.High (k+1))
    (u : ∀ i, i<q → run b i x≤b*2^k) :
    Known b x ∨ ∃ j, 14+2*j≤k+1 ∧ x=b*root j := by
  apply finite_gap c p g e l h
  intro i
  have t := u (i%q) (Nat.mod_lt i g)
  rw [← run_mod e] at t
  have := positive p g e (i+1)
  rw [Nat.pow_succ,←Nat.mul_assoc]; omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction
