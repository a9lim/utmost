import Decidability.M4N2.Gliders.T19M7.Rational.TriFractionPeriod

/-!
# Lifting a positive rational cycle to an integer cylinder

Use the odd denominator to select one low-bit residue. All higher
bits are free. All gaps on that cylinder are periodic from the start.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u x y : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

theorem residue (c : b%2=1) (l : x<2^k) :
    ∃ n t, n<2^k ∧ x+2^k*t=b*n := by
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_zero] at l ⊢
    exact ⟨0,0,by decide,by rw [Nat.mul_zero]; omega⟩
  | succ k ih =>
    rw [Nat.pow_succ] at l ⊢
    obtain ⟨r,i,e,v,z⟩ : ∃ r i, r<2^k ∧ i<2 ∧ x=r+2^k*i := by
      by_cases a : x<2^k
      · exact ⟨x,0,a,by decide,by rw [Nat.mul_zero,Nat.add_zero]⟩
      exact ⟨x-2^k,1,by omega,by decide,by rw [Nat.mul_one]; omega⟩
    obtain ⟨n,t,g,d⟩ := ih e
    by_cases h : i%2=t%2
    · refine ⟨n,t/2,by omega,?_⟩
      rw [←d,z,Nat.add_assoc,Nat.mul_assoc,←Nat.mul_add,show i+2*(t/2)=t by omega]
    refine ⟨n+2^k,(t+b)/2,by omega,?_⟩
    rw [Nat.mul_add,←d,Nat.mul_comm b (2^k),Nat.add_assoc r,←Nat.mul_add,z,
      Nat.add_assoc r,Nat.mul_assoc,←Nat.mul_add,show i+2*((t+b)/2)=t+b by omega]

theorem residue_unique (c : b%2=1) (l : n<2^k) (e : m<2^k)
    (a : x+2^k*t=b*n) (v : x+2^k*u=b*m) : n=m := by
  have cmp (i) (p : n<2^i) (h : m<2^i) (q : Cong i (b*n) (b*m)) : n=m := by
    clear a v l e
    induction i generalizing n m with
    | zero => rw [Nat.pow_zero] at *; omega
    | succ i ih =>
      have s := q.parity
      rw [Nat.mul_mod,Nat.mul_mod b m,c,Nat.one_mul,Nat.one_mul,Nat.mod_mod,Nat.mod_mod] at s
      obtain ⟨j,l,f⟩ := q
      rw [Nat.pow_succ'] at p h f
      have u : Cong i (b*(n/2)) (b*(m/2)) := by
        have v := congrArg (b*·) (Nat.mod_add_div n 2)
        have w := congrArg (b*·) (Nat.mod_add_div m 2)
        rw [s,Nat.mul_add,Nat.mul_left_comm b 2] at v
        rw [Nat.mul_add,Nat.mul_left_comm b 2] at w
        rw [Nat.mul_assoc,Nat.mul_assoc 2 (2^i) l] at f
        exact ⟨j,l,by omega⟩
      have := ih (n:=n/2) (m:=m/2) (by omega) (by omega) u
      omega
  apply cmp k l e
  exact ⟨u,t,by omega⟩

theorem shift_return (g : 0<q) (p : 0<x) (l : x<2^k)
    (e : x+2^k*t=M q*n) :
    RationalCycle q x ↔ nth q n=n+2^k*t := by
  have v := M_odd g
  have w := M_pos g
  have f : M q*(n+2^k*t)=x+2^q*(2^k*t) := by
    rw [Nat.mul_add,←e,M_eq q,Nat.add_mul,Nat.one_mul]; omega
  have c := compare_cut v l e q
  constructor
  · intro a
    have := a.2.2
    exact Nat.eq_of_mul_eq_mul_left w (show M q*nth q n=M q*(n+2^k*t) by omega)
  · intro a
    rw [a,f] at c
    exact ⟨g,p,by omega⟩

theorem shift_loss (e : x+2^k*t=M q*n) :
    nth q n=n+2^k*t ↔ loss q n=x := by
  have := loss_eq' q n
  constructor <;> omega

theorem positive_of_repr (p : 0<x) (e : x+2^k*t=b*n) : 0<n :=
  Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at e; omega)

theorem low_prefix (g : 0<q) (p : 0<n) (l : n<2^k) (e : nth q n=n+2^k*t) :
    ∀ i, 0<nth i n ∧ nth (q+i) n=nth i n+2^i*(2^k*t) := by
  have a : 0<k := by
    cases k with
    | zero => rw [Nat.pow_zero] at l; omega
    | succ k => omega
  have f : clip (k-1) (nth q n)=n := by
    rw [e,clip,Nat.sub_add_cancel a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have w : 0<nth i n := by
      by_cases h : i<q
      · exact positive_before (j:=q) (by omega) (by omega)
      have := ih (i-q) (by omega)
      rw [show q+(i-q)=i by omega] at this
      omega
    have c := truncate_nth (k-1) (nth q n) i
    rw [f,←nth_sum,show nth q n-n=2^k*t by omega] at c
    exact ⟨w,by omega⟩

theorem low_pure (g : 0<q) (p : 0<n) (l : n<2^k) (e : nth q n=n+2^k*t) :
    Pure q n := by
  refine ⟨g,p,fun i => ?_⟩
  have a := (low_prefix g p l e i).2
  have b := (low_prefix g p l e (i+1)).2
  rw [←Nat.add_assoc,nth_sum (q+i) 1,nth_sum i 1,nth,nth,nth,nth,Nat.pow_succ',
    Nat.mul_assoc] at b
  have := gap_eq (nth i n)
  have := gap_eq (nth (q+i) n)
  omega

theorem RationalCycle.lift (v : RationalCycle q x) (l : x<2^k) :
    ∃ n t, 0<n ∧ n<2^k ∧ x+2^k*t=M q*n ∧
      nth q n=n+2^k*t ∧ Pure q n ∧ loss q n=x := by
  obtain ⟨n,t,a,e⟩ := residue (M_odd v.1) l
  have p := positive_of_repr v.2.1 e
  have h := (shift_return v.1 v.2.1 l e).mp v
  exact ⟨n,t,p,a,e,h,low_pure v.1 p a h,(shift_loss e).mp h⟩

theorem cycle_iff (q x) :
    RationalCycle q x ↔ ∃ n, Pure q n ∧ loss q n=x := by
  constructor
  · intro v
    obtain ⟨n,_,_,_,_,_,g,h⟩ := v.lift Nat.lt_two_pow_self
    exact ⟨n,g,h⟩
  · rintro ⟨_,v,rfl⟩
    exact v.rational

theorem Pure.loss_next (v : Pure q n) : loss q (F n)+M q*G n=2*loss q n := by
  have a := gap_eq n
  have b := gap_eq (nth q n)
  have f := loss_eq' q (F n)
  have h := loss_eq' q n
  have r : nth q (F n)=F (nth q n) := by
    change nth q (nth 1 n)=nth 1 (nth q n)
    rw [← nth_sum,←nth_sum,Nat.add_comm]
  have z := congrArg (M q*·) a
  rw [Nat.mul_add,Nat.mul_left_comm (M q) 2] at z
  have y := v.matchGap 0
  rw [nth,Nat.add_zero] at y
  omega

theorem Pure.gaps (v : Pure q n) (i) :
    run (M q) (i+1) (loss q n)+M q*G (nth i n)=2*run (M q) i (loss q n) := by
  rw [v.values,v.values,nth_sum,nth,nth]
  exact (v.next i).loss_next

theorem Pure.unique (v : Pure q n) (w : Pure q m) (d : loss q n=loss q m) (i) :
    G (nth i n)=G (nth i m) := by
  have t := v.gaps i
  rw [d] at t
  have := w.gaps i
  exact Nat.eq_of_mul_eq_mul_left (M_pos v.length)
    (show M q*G (nth i n)=M q*G (nth i m) by omega)

theorem Pure.parity (v : Pure q n) (i) :
    run (M q) i (loss q n)%2=nth (q+i) n%2 := by
  have a := loss_eq q (nth i n)
  obtain ⟨j,f⟩ : ∃ j,q=j+1 := ⟨q-1,by have := v.length; omega⟩
  rw [← nth_sum,Nat.add_comm i q,show 2^q=2*2^j by rw [f,Nat.pow_succ'],
    Nat.mul_assoc] at a
  rw [v.values]; omega

theorem Pure.of_prefix (l : n<2^k) (v : Pure q n) (t) :
    Pure q (n+2^k*t) ∧ loss q (n+2^k*t)=loss q n := by
  have a : 0<k := by
    have := v.positive
    cases k with
    | zero => rw [Nat.pow_zero] at l; omega
    | succ k => omega
  have d (i) : nth i (n+2^k*t)=nth i n+2^i*(2^k*t) := by
    have h := truncate_nth (k-1) (n+2^k*t) i
    rw [clip,Nat.sub_add_cancel a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
      Nat.add_sub_cancel_left] at h
    have := v.plus i
    omega
  have f (i) : G (nth i (n+2^k*t))=G (nth i n) := by
    have u := d (i+1)
    rw [nth_sum,nth,nth,nth_sum,nth,nth,Nat.pow_succ',Nat.mul_assoc] at u
    have := d i
    have := gap_eq (nth i n)
    have := gap_eq (nth i (n+2^k*t))
    omega
  refine ⟨⟨v.length,by have := v.positive; omega,fun i => by rw [f,f,v.matchGap]⟩,?_⟩
  rw [loss,d,Nat.mul_add,loss]
  omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction
