import Decidability.M4N2.Gliders.T19M7.Iteration.TriWholeReach

/-!
# Failure of the whole P loop is equivalent to zero reachability in B
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole

open Double Double.Seven Lap
open Buffer (powers)
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
local notation "M" => Double.Seven.start
variable {w x y u v t l : Word} {i h : Nat}

def Dies (w) := ∃ i, powers w i=none
def Dry (n) := ∃ i, nth i n=0

theorem none_iff (w j) :
    powers w (j+1)=none ↔ run (j+1) (M w)=0 := by
  constructor
  · intro p; rw [arithmetic,p]; rfl
  · intro p
    cases t : powers w (j+1) with
    | none => rfl
    | some x =>
      rw [arithmetic_some t] at p
      exact False.elim ((Nat.ne_of_gt (positive t)) p)

theorem dies_iff (w) : Dies w ↔ ∃ j, run j (M w)=0 := by
  constructor
  · rintro ⟨i,p⟩; exact ⟨i,by rw [arithmetic,p]; rfl⟩
  · rintro ⟨i,p⟩
    exact ⟨i+1,(none_iff w i).mpr (by rw [sum_run,p,run_zero])⟩

theorem not_two (p : run j n=0) (k) : run k n%4≠2 := by
  intro t
  have g := forever_two t j
  rw [←sum_run,Nat.add_comm,sum_run,p,run_zero] at g
  contradiction

theorem apart (p : Dies w) (g : Front w) : False := by
  obtain ⟨_,u⟩ := (dies_iff _).mp p
  obtain ⟨_,v⟩ := (front _).mp g
  exact not_two u _ v

theorem dry_even (p : ¬ OddIndex n) (k) :
    run k (4*n)=4*nth (2*k) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : F (nth (2*k) n)%2=0 := by
      have t : nth (2*k+1) n%2 ≠ 1 := fun q => p ⟨_,q⟩
      rw [nth_sum,nth,nth] at t; omega
    rw [sum_run,ih,double_step h,Nat.mul_succ,nth_sum,run,nth,nth,nth]

theorem dies_one (w) :
    Dies (I::w) ↔ Dry (mask w) ∧ ¬OddIndex (mask w) := by
  constructor
  · intro p
    have q := mt (front_one w).mpr (apart p)
    obtain ⟨j,t⟩ := (dies_iff _).mp p
    rw [one,dry_even q] at t
    exact ⟨⟨2*j,by omega⟩,q⟩
  · rintro ⟨⟨i,p⟩,q⟩
    apply (dies_iff _).mpr
    exact ⟨i,by rw [one,dry_even q,Nat.two_mul,nth_sum,p,zero_nth,Nat.mul_zero]⟩

theorem Dry.shift (p : Dry n) (k) : Dry (nth k n) := by
  obtain ⟨i,h⟩ := p
  exact ⟨i,by rw [←nth_sum,Nat.add_comm,nth_sum,h,zero_nth]⟩

theorem Dry.no_late (p : Dry n) (e : 4≤k) : nth k n%2=0 := by
  by_cases t : nth k n%2=1
  · obtain ⟨j,h⟩ := p.shift k
    exact False.elim ((Nat.ne_of_gt ((After.any e t).positive j)) h)
  omega

theorem dry_filter (w) :
    Dies (I::w) ↔ F (mask w)%2=0 ∧ nth 3 (mask w)%2=0 ∧ Dry (nth 4 (mask w)) := by
  rw [dies_one,reduce]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨by omega,by omega,p.shift 4⟩
  · rintro ⟨a,b,i,t⟩
    rw [←nth_sum] at t
    have p : Dry (mask w) := ⟨_,t⟩
    refine ⟨p,?_⟩
    rintro (q|q|⟨j,q⟩)
    · omega
    · omega
    · rw [←nth_sum] at q
      have := p.no_late (show 4≤4+j by omega); omega

def toP (n : Nat) : Word :=
  let z := nth 3 n
  I :: Sister.flip (Double.bits z z)

theorem toP_ok (n) : Dies (toP n) ↔ Dry n := by
  simp only [toP,dry_filter,mask,Sister.flip_twice,digits (Nat.le_refl _)]
  rw [← nth_sum 3 3,← nth_sum 3 4]
  constructor
  · rintro ⟨_,_,i,h⟩; rw [←nth_sum] at h; exact ⟨_,h⟩
  · intro p
    have := p.no_late (k:=3+1) (by decide)
    rw [nth_sum,nth,nth] at this
    exact ⟨this,p.no_late (by decide),p.shift _⟩

def useZero (f : Nat → Bool) : Word → Bool
 | [] => true
 | c::w => if c=O then false else
     let n := mask w
     F n%2 == 0 && (nth 3 n%2 == 0 && f (nth 4 n))

def DryOracle (f : Nat → Bool) := ∀ n, f n=true ↔ Dry n
def FailureOracle (f : Word → Bool) := ∀ w, f w=true ↔ Dies w

theorem useZero_ok {f} (h : DryOracle f) : FailureOracle (useZero f) := by
  intro w
  cases w with
  | nil => exact iff_of_true rfl ⟨1,empty⟩
  | cons c w =>
    rcases bit c with rfl|rfl
    · exact iff_of_false (by simp [useZero]) (fun d => apart d ⟨0,_,rfl⟩)
    · rw [dry_filter,useZero,if_neg (by decide : I≠O)]
      simp only [Bool.and_eq_true,beq_iff_eq,h _]

theorem useP_ok {f} (h : FailureOracle f) : DryOracle (fun n => f (toP n)) :=
  fun n => (h (toP n)).trans (toP_ok n)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole
