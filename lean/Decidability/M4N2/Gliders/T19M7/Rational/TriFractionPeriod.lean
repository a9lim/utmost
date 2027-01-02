import Decidability.M4N2.Gliders.T19M7.Rational.TriFractionCut

/-!
# Periodic gap sequences with positive terms

No parity hypothesis. The q-step deficit is the numerator of
the corresponding periodic rational at denominator 2^q−1.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u x y : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

def M (q : Nat) := 2^q-1
def loss (q n : Nat) := 2^q*n-nth q n

theorem M_eq (q) : 2^q=M q+1 := by unfold M; have := Nat.two_pow_pos q; omega
theorem M_odd (g : 0<q) : M q%2=1 := by
  obtain ⟨j,rfl⟩ : ∃ j,q=j+1 := ⟨q-1,by omega⟩
  have t := M_eq (j+1); rw [Nat.pow_succ] at t; omega
theorem M_pos (g : 0<q) : 0<M q := by have := M_odd g; omega

theorem loss_eq (q n) : nth q n+loss q n=2^q*n := Nat.add_sub_of_le (nth_range _ _)

theorem loss_eq' (q n) : nth q n+loss q n=M q*n+n := by
  rw [loss_eq,M_eq q,Nat.add_mul,Nat.one_mul]

theorem loss_pos (u : 0<q) (p : 0<n) : 0<loss q n := by
  obtain ⟨j,rfl⟩ : ∃ j,q=j+1 := ⟨q-1,by omega⟩
  apply Nat.sub_pos_of_lt
  rw [nth,Nat.pow_succ,Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (nth_range _ _)
    (Nat.mul_lt_mul_of_pos_left (Double.Seven.bound p) (Nat.two_pow_pos _))

structure Pure (q n : Nat) : Prop where
  length : 0<q
  positive : 0<n
  matchGap : ∀ i, G (nth i n)=G (nth (q+i) n)

theorem Pure.times (v : Pure q n) (i j) :
    G (nth i n)=G (nth (q*j+i) n) := by
  induction j with
  | zero => rw [Nat.mul_zero,Nat.zero_add]
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (q*j),Nat.add_assoc]
    exact ih.trans (v.matchGap _)

theorem Pure.plus (v : Pure q n) (i) : 0<nth i n := by
  by_cases a : nth i n=0
  · have g := v.times 0 i
    have l := Nat.le_mul_of_pos_left i v.length
    rw [Nat.add_zero,show q*i=i+(q*i-i) by omega,nth_sum,a,zero_nth,nth] at g
    have := gap_pos v.positive
    have : G 0=0 := by rw [Lap.gap,Double.Seven.zero]
    omega
  · omega

theorem Pure.cross (v : Pure q n) (i) :
    nth (q+i) n + 2^i*n=nth i n+2^i*nth q n := by
  induction i with
  | zero => rw [Nat.add_zero,Nat.pow_zero,nth,Nat.one_mul,Nat.one_mul,Nat.add_comm]
  | succ i ih =>
    have := v.matchGap i
    have := gap_eq (nth i n)
    have := gap_eq (nth (q+i) n)
    rw [←Nat.add_assoc,nth_sum (q+i) 1,nth_sum i 1,nth,nth,nth,nth,Nat.pow_succ',
      Nat.mul_assoc,Nat.mul_assoc 2 (2^i) (nth q n)]
    omega

theorem Pure.nondec (v : Pure q n) : n≤nth q n := by
  by_cases a : n≤nth q n
  · exact a
  have fall : ∀ i, nth (q*i) n+i≤n := by
    intro i
    induction i with
    | zero => rw [Nat.mul_zero,nth,Nat.add_zero]; exact Nat.le_refl _
    | succ i ih =>
      have t := v.cross (q*i)
      have := Nat.mul_le_mul_left (2^(q*i)) (show nth q n+1≤n by omega)
      have := Nat.two_pow_pos (q*i)
      rw [Nat.mul_succ,Nat.add_comm (q*i)]
      rw [Nat.mul_add,Nat.mul_one] at *
      omega
  have := fall (n+1)
  omega

theorem Pure.advance (v : Pure q n) (i) :
    nth (q+i) n=nth i n+2^i*(nth q n-n) := by
  have := v.nondec
  have := v.cross i
  have := Nat.mul_le_mul_left (2^i) v.nondec
  rw [Nat.mul_sub]; omega

theorem Pure.next (v : Pure q n) (i) : Pure q (nth i n) := by
  refine ⟨v.length,v.plus i,fun j => ?_⟩
  rw [← nth_sum,← nth_sum,←Nat.add_assoc,Nat.add_comm i q,Nat.add_assoc]
  exact v.matchGap _

theorem Pure.same (v : Pure q n) (i) : loss q (nth (q*i) n)=loss q n := by
  have f : ∀ j, loss j (nth (q*i) n)=loss j n := by
    intro j
    induction j with
    | zero => simp [loss,nth]
    | succ j ih =>
      have a (x) : loss (j+1) x=2*loss j x+G (nth j x) := by
        have h := loss_eq (j+1) x
        rw [nth_sum,nth,nth,Nat.pow_succ',Nat.mul_assoc] at h
        have := gap_eq (nth j x)
        have := loss_eq j x
        omega
      rw [a,a,ih,←nth_sum,←v.times]
  exact f q

theorem Pure.form (v : Pure q n) (i) :
    loss q n+2^(q*i)*(nth q n-n)=M q*nth (q*i) n := by
  have t := loss_eq' q (nth (q*i) n)
  rw [v.same,← nth_sum,Nat.add_comm (q*i) q,v.advance] at t
  omega

def RationalCycle (q x : Nat) := 0<q ∧ 0<x ∧ run (M q) q x=x

theorem Pure.rational (v : Pure q n) : RationalCycle q (loss q n) := by
  let i := loss q n
  have l : loss q n<2^(q*i) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_mul_of_pos_left i v.length))
  refine ⟨v.length,loss_pos v.length v.positive,?_⟩
  rw [compare_cut (M_odd v.length) l (v.form i),←nth_sum,←Nat.mul_succ,←v.form,
    Nat.mul_succ q i,Nat.add_comm (q*i) q,Nat.pow_add,Nat.mul_assoc]
  omega

theorem Pure.values (v : Pure q n) (i) :
    run (M q) i (loss q n)=loss q (nth i n) := by
  have one (x : Nat) (w : Pure q x) :
      R (M q) (loss q x)=loss q (F x) := by
    let j := loss q x
    have l : loss q x<2^(q*j) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_mul_of_pos_left j v.length))
    have p : Pure q (nth 1 x) := w.next 1
    have u := p.form j
    have y : nth q (nth 1 x)-nth 1 x=2*(nth q x-x) := by
      rw [←nth_sum,Nat.add_comm 1 q,w.advance,Nat.pow_one]; omega
    rw [y,← nth_sum,Nat.add_comm 1 (q*j),nth_sum,Nat.mul_left_comm (2^(q*j)) 2] at u
    have t := compare_cut (M_odd v.length) l (w.form j) 1
    rw [Nat.pow_one,run,run,nth,nth] at t
    simp only [nth] at u
    omega
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run_add,ih,run,run,nth_sum,nth,nth]
    exact one _ (v.next i)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction
