import Decidability.M4N2.Gliders.T19M7.Iteration.TriWholeWild

/-!
# Reaching a leading zero by iterating P is equivalent to M7 halting

An individual P orbit tests the odd-indexed B outputs. The late
parity theorem reduces the missed indices to a single finite test.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole

open Double Double.Seven Lap
open Buffer (powers)
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
local notation "M" => Double.Seven.start
variable {w x y u v t l : Word} {i h : Nat}

def Front (w) := ∃ i v, powers w i=some (O::v)
def EventuallyTwo (n) := ∃ i, run i n%4=2
def OddIndex (n) := ∃ i, nth (2*i+1) n%2=1

theorem at_two (w i) : run i (M w)%4=2 ↔ ∃ v, powers w i=some (O::v) := by
  constructor
  · intro h
    rw [arithmetic] at h
    cases t : powers w i with
    | none => rw [t] at h; contradiction
    | some x =>
      rw [t] at h
      change M x%4=2 at h
      cases x with
      | nil => contradiction
      | cons c x =>
        rcases bit c with rfl|rfl
        · exact ⟨_,rfl⟩
        · rw [one] at h; exfalso; omega
  · rintro ⟨_,p⟩
    rw [arithmetic_some p,Double.Seven.start,mo,Double.Seven.start]
    omega

theorem front (w) : Front w ↔ EventuallyTwo (M w) :=
  ⟨fun ⟨i,p⟩ => ⟨i,(at_two _ _).mpr p⟩,fun ⟨i,p⟩ => ⟨i,(at_two _ _).mp p⟩⟩

theorem forever_two (p : n%4=2) (j) : run j n%4=2 := by
  induction j generalizing n with
  | zero => exact p
  | succ j ih =>
    rw [run]; apply ih
    obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2,by omega⟩
    rw [Double.Seven.base (Timer.odd_E (by omega))]
    omega

theorem first_odd (g : F n%2=1) (j) : run (j+1) (4*n)%4=2 := by
  rw [run]
  have h := Timer.low n
  exact forever_two (by omega) _

theorem double_step (g : F n%2=0) (j) :
    run (j+1) (4*n)=run j (4*F (F n)) := by
  rw [run,Timer.four g,←Nat.mul_assoc]

theorem at_odd (j n) :
    run (j+1) (4*n)%4=2 ↔ ∃ i, i≤j ∧ nth (2*i+1) n%2=1 := by
  induction j generalizing n with
  | zero =>
    simp only [Nat.le_zero,exists_eq_left,run,nth]
    have := Timer.low n
    constructor <;> omega
  | succ j ih =>
    by_cases h : F n%2=1
    · exact iff_of_true (first_odd h _) ⟨0,Nat.zero_le _,h⟩
    rw [double_step (by omega : F n%2=0),ih]
    constructor
    · rintro ⟨i,l,p⟩
      exact ⟨i+1,by omega,by rw [show 2*(i+1)+1=2+(2*i+1) by omega,nth_sum]; exact p⟩
    · rintro ⟨i,l,p⟩
      cases i with
      | zero => exact (h p).elim
      | succ i =>
        rw [show 2*(i+1)+1=2+(2*i+1) by omega,nth_sum] at p
        exact ⟨i,by omega,p⟩

theorem front_one (w) : Front (I::w) ↔ OddIndex (mask w) := by
  rw [front,one]
  constructor
  · rintro ⟨i,p⟩
    cases i with
    | zero => rw [run] at p; exfalso; omega
    | succ i =>
      obtain ⟨j,_,q⟩ := (at_odd _ _).mp p
      exact ⟨j,q⟩
  · rintro ⟨j,h⟩; exact ⟨_,(at_odd _ _).mpr ⟨j,Nat.le_refl _,h⟩⟩

theorem catches (p : 4≤j) (q : nth j n%2=1) : OddIndex n := by
  rcases Nat.mod_two_eq_zero_or_one j with t|t
  · have v := (After.all_parity p q 3).mpr rfl
    exact ⟨(j+3)/2,by rwa [show 2*((j+3)/2)+1=j+3 by omega]⟩
  · exact ⟨j/2,by rwa [show 2*(j/2)+1=j by omega]⟩

theorem reduce (n) : OddIndex n ↔ F n%2=1 ∨ nth 3 n%2=1 ∨ Double.Seven.Hits (nth 4 n) := by
  constructor
  · rintro ⟨i,p⟩
    match i with
    | 0 => exact .inl p
    | 1 => exact .inr (.inl p)
    | i+2 =>
      rw [show 2*(i+2)+1=4+(2*i+1) by omega,nth_sum] at p
      exact .inr (.inr ⟨_,p⟩)
  · rintro (p|p|⟨j,p⟩)
    · exact ⟨0,p⟩
    · exact ⟨1,p⟩
    · rw [←nth_sum] at p; exact catches (by omega) p

theorem odd_iff (e : n%2=0) :
    Double.Seven.Hits n ↔ nth 2 n%2=1 ∨ OddIndex n := by
  constructor
  · rintro ⟨i,p⟩
    match i with
    | 0 => rw [nth] at p; exfalso; omega
    | 1 => exact .inr ⟨0,p⟩
    | 2 => exact .inl p
    | 3 => exact .inr ⟨1,p⟩
    | i+4 => exact .inr (catches (by omega) p)
  · rintro (p|⟨_,p⟩) <;> exact ⟨_,p⟩

theorem accepts (w) : Sister.Accepts w ↔
    nth 2 (M w)%2=1 ∨ Front (I::I::w) := by
  rw [Double.Seven.iff_hits,front_one,mi,odd_iff (show M w%2=0 by rw [Double.Seven.start]; omega)]

def FrontOracle (f : Word → Bool) := ∀ w, f w=true ↔ Front w

def useFront (f : Word → Bool) (w : Word) : Bool :=
  nth 2 (M w)%2 == 1 || f (I::I::w)

def useB (f : Nat → Bool) : Word → Bool
 | [] => false
 | c::w => if c=O then true else
     let n := mask w
     F n%2 == 1 || (nth 3 n%2 == 1 || f (nth 4 n))

theorem useFront_ok {f} (h : FrontOracle f) : Sister.Oracle (useFront f) := by
  intro w
  rw [accepts,useFront,Bool.or_eq_true,beq_iff_eq,h]

theorem useB_ok {f} (h : Double.Seven.Oracle f) : FrontOracle (useB f) := by
  intro w
  cases w with
  | nil =>
    rw [useB,front,show M []=0 by rfl]
    constructor
    · intro a; contradiction
    · rintro ⟨_,q⟩; rw [run_zero] at q; contradiction
  | cons c w =>
    rcases bit c with rfl|rfl
    · exact iff_of_true rfl ⟨0,_,rfl⟩
    · rw [front_one,reduce,useB,if_neg (by decide : I≠O)]
      simp only [Bool.or_eq_true,beq_iff_eq,h _]

open Utmost

theorem decided {f} (h : FrontOracle f) :
    MachineDecidedBy Sister.M (Sister.decideWith (useFront_ok h)) :=
  Sister.decided (useFront_ok h)

theorem of_decided {d} (p : MachineDecidedBy Sister.M d) :
    FrontOracle (useB (Double.Seven.fromMachine d)) :=
  useB_ok (Double.Seven.of_decided p)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole
