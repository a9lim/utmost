import Decidability.M4N2.Gliders.T19M7.Iteration.TriWholeReg

/-!
# Complete infinite P orbits outside the trivial zero prefix

Ignoring at most the first two powers, these are exactly alternate
restart words from live M7 programs, with two leading ones.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole

open Double Double.Seven Lap
open Buffer (powers)
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
local notation "M" => Double.Seven.start
variable {w x y u v t l : Word} {i h : Nat}
open Timer (Reg PairIn Insert times Ray ray)

def Stable (w : Word) : Prop := ∀ j, ∃ v, powers w j=some (I::v)

theorem one (x : Word) : M (I::x)=4*mask x := by
  rw [Double.Seven.start,mi,Double.Seven.start]; omega

theorem two (x : Word) : M (I::I::x)=4*M x := by rw [one,mi]

theorem if_holds (p : Stable w) (i) :
    0<run i (M w) ∧ run i (M w)%4=0 := by
  obtain ⟨x,g⟩ := p i
  have a : 0<run i (M w) := by
    obtain ⟨t,q⟩ := p (i+1)
    have h := positive q
    rw [← arithmetic_some q,sum_run,run,run] at h
    by_cases v : run i (M w)=0
    · rw [v,Double.Seven.zero] at h; contradiction
    · omega
  rw [arithmetic_some g,one] at a ⊢
  constructor <;> omega

theorem track (p : Stable w) (e : M w=4*n) (i) :
    run i (M w)=4*nth (2*i) n ∧ 0<nth (2*i) n ∧ nth (2*i+1) n%2=0 := by
  have u : run i (M w)=4*nth (2*i) n := by
    induction i with
    | zero => exact e
    | succ i ih =>
      have f := (if_holds p (i+1)).2
      rw [sum_run,run,run,ih] at f
      have g : F (nth (2*i) n)%2=0 := by rw [←Timer.low]; omega
      rw [sum_run,run,run,ih,Timer.four g,Nat.mul_succ,nth_sum,nth,nth,nth]
      omega
  have t := (if_holds p i).1
  have f := (if_holds p (i+1)).2
  rw [sum_run,run,run,u] at f
  refine ⟨u,by omega,?_⟩
  rw [nth_sum,nth,nth,←Timer.low]; omega

theorem steady (p : Stable w) (e : M w=4*n) : LiveAt (nth 4 n) := by
  intro j
  rw [← nth_sum]
  have z : 0<nth (4+j) n := positive_before (track p e (4+j)).2.1 (by omega)
  refine ⟨z,?_⟩
  by_cases a : nth (4+j) n%2=1
  · have g := After.all_parity (by omega) a 3
    have d := (track p e ((4+j)/2)).2.2
    have f := (track p e ((4+j+3)/2)).2.2
    rcases Nat.mod_two_eq_zero_or_one j with l|l
    · rw [show 2*((4+j+3)/2)+1=4+j+3 by omega] at f
      have := g.mpr rfl; omega
    · rw [show 2*((4+j)/2)+1=4+j by omega] at d
      omega
  omega

theorem shift (p : Stable w) :
    ∃ v, powers w 2=some (I::I::v) ∧ LiveAt (M v) := by
  obtain ⟨x,g⟩ := p 0
  cases Option.some.inj (show some w=some _ from g)
  obtain ⟨u,h⟩ := p 2
  have t := (track p (one x) 2).1
  have a := steady p (one x)
  rw [arithmetic_some h,one,show 2*2=4 by decide] at t
  have z : mask u=nth 4 (mask x) := by omega
  rw [←z] at a
  cases u with
  | nil => exact (zero_off a).elim
  | cons c u =>
    rcases bit c with rfl|rfl
    · have l : mask (O::u)%2=0 := (a 0).2
      rw [mo,Double.Seven.start] at l; exfalso; omega
    · rw [mi] at a; exact ⟨_,h,a⟩

theorem num_sample (p : LiveAt n) (i) :
    run i (4*n)=4*nth (2*i) n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have t : F (nth (2*i) n)%2=0 := (p.tail (2*i) 1).2
    rw [sum_run,run,run,ih,Timer.four t,Nat.mul_succ,nth_sum,nth,nth,nth]
    omega

theorem sample (p : LiveAt (M w)) (h : March (2*i) w x) :
    powers (I::I::w) i=some (I::I::x) := by
  have t := num_sample p i
  rw [←two,arithmetic,h.num,←two] at t
  cases z : powers (I::I::w) i with
  | none =>
    rw [z] at t
    change 0=M _ at t
    rw [two] at t
    have := (p (2*i)).1
    rw [h.num] at this; exfalso; omega
  | some y =>
    rw [z] at t
    change M y=M _ at t
    apply congrArg some
    apply Travel.mask_equal
    · rw [length z,List.length_cons,List.length_cons,List.length_cons,List.length_cons,h.len]
      omega
    unfold Double.Seven.start at t; omega

theorem stable (p : LiveAt (M w)) : Stable (I::I::w) := by
  intro i
  obtain ⟨x,h⟩ := Lap.realize (p (2*i)).1 (fun j _ => (p j).2)
  exact ⟨_,sample p h⟩

theorem iff_live (w) : LiveAt (M w) ↔
    Stable (I::I::w) ∧ ∃ x, powers (I::I::w) 1=some (I::I::x) := by
  constructor
  · intro p
    obtain ⟨x,g⟩ := Lap.realize (p (2*1)).1 (fun i _ => (p i).2)
    exact ⟨stable p,_,sample p g⟩
  · rintro ⟨p,x,g⟩
    refine restore ?_ (steady p (two w))
    intro i l
    match i with
    | 0 => rw [nth,Double.Seven.start]; omega
    | 1 => exact (track p (two w) 0).2.2
    | 2 =>
       have d := (track p (two w) 1).1
       rw [arithmetic_some g,two,Double.Seven.start,show 2*1=2 by decide] at d
       omega
    | 3 => exact (track p (two w) 1).2.2
    | i+4 => omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole
