import Decidability.M4N2.Gliders.T19M7.Rational.TriFractionLift

/-!
# Changing the denominator and the period

Period q forces the denominator to divide 2^q−1 after cancellation.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u x y : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

theorem scaled_run (g : a%2=1) (c : b%2=1) (e : a*x=b*y) (q) :
    a*run b q x=b*run a q y := by
  rw [←run_scale g c,←run_scale c g,Nat.mul_comm a b,e]

theorem scaled_cycle (g : a%2=1) (c : b%2=1) (e : a*x=b*y) (q) :
    run b q x=x ↔ run a q y=y := by
  have t := scaled_run g c e q
  constructor
  · intro p
    rw [p,e] at t
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<b) t.symm
  · intro p
    rw [p,←e] at t
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<a) t

theorem clear_denominator (c : b%2=1) (p : 0<x) (e : run b q x=x) :
    ∃ d, M q*x=b*d := by
  obtain ⟨n,t,_,a⟩ := residue c (Nat.lt_two_pow_self (n:=x))
  have v := compare_cut c Nat.lt_two_pow_self a q
  have z : b*nth q n=x+2^q*(2^x*t) := by omega
  have y := congrArg (b*·) (loss_eq q n)
  rw [Nat.mul_add,z,Nat.mul_left_comm b (2^q),←a,Nat.mul_add (2^q),M_eq q,
    Nat.add_mul (M q) 1 x,Nat.one_mul] at y
  exact ⟨loss q n,by omega⟩

theorem cycle_denominator (c : b%2=1) (p : 0<x) (v : 0<q) :
    run b q x=x ↔ ∃ y, M q*x=b*y ∧ RationalCycle q y := by
  constructor
  · intro e
    obtain ⟨y,h⟩ := clear_denominator c p e
    have t : 0<y := Nat.pos_of_ne_zero (fun r => by
      rw [r,Nat.mul_zero] at h; exact Nat.ne_of_gt (Nat.mul_pos (M_pos v) p) h)
    exact ⟨y,h,v,t,(scaled_cycle (M_odd v) c h q).mp e⟩
  · rintro ⟨y,h,_,_,e⟩
    exact (scaled_cycle (M_odd v) c h q).mpr e

theorem Pure.ratio (v : Pure q n) (w : Pure p n) :
    M p*loss q n=M q*loss p n := by
  have h := v.cross p
  have g := w.cross q
  rw [Nat.add_comm p q] at g
  rw [M_eq p,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul] at h
  rw [M_eq q,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul] at g
  have a := congrArg (M p*·) (loss_eq' q n)
  have f := congrArg (M q*·) (loss_eq' p n)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (M p) (M q)] at a
  rw [Nat.mul_add,Nat.mul_add] at f
  omega

theorem Pure.iff_run (v : Pure q n) (u : 0<j) :
    Pure j n ↔ run (M q) j (loss q n)=loss q n := by
  constructor
  · intro w
    exact (scaled_cycle (M_odd u) (M_odd v.length) (v.ratio w) j).mpr w.rational.2.2
  · intro h
    rw [v.values] at h
    refine ⟨u,v.positive,fun i => ?_⟩
    rw [nth_sum]
    exact v.unique (v.next j) h.symm i

theorem all_periods (c : b%2=1) (p : 0<x) (g : 0<q) (e : run b q x=x) :
    ∃ n, M q*x=b*loss q n ∧ Pure q n ∧
      (∀ j, 0<j → (Pure j n ↔ run b j x=x)) ∧
      ∀ i, M q*run b i x=b*loss q (nth i n) := by
  obtain ⟨y,h,v⟩ := (cycle_denominator c p g).mp e
  obtain ⟨n,w,rfl⟩ := (cycle_iff _ _).mp v
  refine ⟨n,h,w,fun j u => (w.iff_run u).trans (scaled_cycle (M_odd g) c h j).symm,
    fun i => ?_⟩
  rw [←w.values,scaled_run (M_odd g) c h]

theorem period_map (c : b%2=1) (p : 0<x) (g : 0<q) (e : run b q x=x) :
    ∃ n, Pure q n ∧ (∀ j, 0<j → (Pure j n ↔ run b j x=x)) ∧
      ∀ i, run b i x%2=nth (q+i) n%2 ∧
      run b (i+1) x+b*G (nth i n)=2*run b i x := by
  obtain ⟨n,f,w,g',a⟩ := all_periods c p g e
  refine ⟨n,w,g',fun i => ?_⟩
  constructor
  · have t := congrArg (· % 2) (a i)
    simp only [Nat.mul_mod (M q),Nat.mul_mod b,M_odd g,c,Nat.one_mul,Nat.mod_mod] at t
    rw [t,← w.values,w.parity]
  apply Nat.eq_of_mul_eq_mul_left (M_pos g)
  have h := congrArg (b*·) (w.gaps i)
  rw [w.values,w.values,Nat.mul_add,Nat.mul_left_comm b (M q),
    Nat.mul_left_comm b 2,←a,←a] at h
  rw [Nat.mul_add,Nat.mul_left_comm (M q) 2]
  exact h

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction
