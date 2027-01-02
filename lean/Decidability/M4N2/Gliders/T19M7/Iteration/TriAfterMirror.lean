import Decidability.M4N2.Gliders.T19M7.Iteration.TriAfterCycle

/-!
# Reflection transfers the universal six gaps to the partial T19 map

Once the fourth or any later A iterate exists and is odd, all
subsequent A iterates exist.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.After

open Double Double.Seven
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
open Decidability.M4N2.CDScan (R zeros P)
variable {w x y u v : Word} {i l h : Nat}
local notation "V" => Double.Seven.value
open Lap
local notation "D" => M7.oddRun
local notation "L" => M7.evenRun
variable {c e f : Nat}

def reflectedValue (k r i : Nat) := 2^(k+i)-nth i r

theorem reflected_sum (h : m+r=2^k) (p : 0<m) (i) :
    0<reflectedValue k r i ∧ nth i r+reflectedValue k r i=2^(k+i) := by
  have t := nth_range i r
  have v := Nat.mul_lt_mul_of_pos_left (show r<2^k by omega) (Nat.two_pow_pos i)
  unfold reflectedValue
  rw [Nat.add_comm k,Nat.pow_add]; constructor <;> omega

theorem next (h : m+r=2^k) (p : 0<m) (u : Ready r) (i) :
    Gives (reflectedValue k r i) (reflectedValue k r (i+1)) ∧
    reflectedValue k r (i+1)=2*reflectedValue k r i+Lap.gap (nth i r) := by
  obtain ⟨a,b⟩ := reflected_sum h p i
  have z := u.positive (i+1)
  have f := (reflected_sum h p (i+1)).2
  rw [nth_sum,nth,nth] at z
  rw [nth_sum,nth,nth,← Nat.add_assoc,Nat.pow_succ] at f
  have d := (mirror (n:=reflectedValue k r i) (m:=nth i r)
    (k:=k+i) (by omega) a).2 z
  have := gap_eq (nth i r)
  rw [show 2*2^(k+i)-F (nth i r)=reflectedValue k r (i+1) by omega] at d
  exact ⟨d,by omega⟩

theorem odds (h : m+r=2^k) (p : 0<m) (u : Ready r) (i) :
    reflectedValue k r i%2=1 ↔ i%3=0 := by
  have z := u.positive 0
  change 0<r at z
  have g : 0<k := by
    cases k with
    | zero => rw [Nat.pow_zero] at h; omega
    | succ k => omega
  have b := (reflected_sum h p i).2
  rw [show k+i=k+i-1+1 by omega,Nat.pow_succ] at b
  rw [←u.parity]
  constructor <;> omega

theorem find_ready (p : 0<n) (g : 4≤j) (t : IterA j n m) (q : m%2=1) :
    ∃ k r, m+r=2^k ∧ Ready r := by
  let k := n+m+1
  have v : n+m<2^k := Double.Seven.power_bound _
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show k≤k+j by omega)
  have a := reflectSteps (m:=2^k-n) (k:=k) (by omega) p t (by omega)
  refine ⟨k+j,_,(Nat.add_comm _ _).trans a,any g ?_⟩
  rw [show k+j=k+j-1+1 by omega,Nat.pow_succ 2 (k+j-1)] at a
  omega

theorem joinA (t : IterA i n m) (g : Gives m r) : IterA (i+1) n r := by
  induction t with
  | start => exact .next g (.start _)
  | next u _ ih => exact .next u (ih g)

theorem continuation (p : 0<n) (g : 4≤j) (t : IterA j n m) (q : m%2=1) :
    ∃ r, ∃ f : Nat → Nat, Ready r ∧ f 0=m ∧
    ∀ i, IterA (j+i) n (f i) ∧ (f i%2=1 ↔ i%3=0) ∧
      f (i+1)=2*f i+Lap.gap (nth i r) := by
  obtain ⟨k,r,h,u⟩ := find_ready p g t q
  have v := t.positive p
  have a : reflectedValue k r 0=m := by
    unfold reflectedValue; rw [Nat.add_zero,nth]; omega
  refine ⟨r,reflectedValue k r,u,a,fun i => ⟨?_,odds h v u i,(next h v u i).2⟩⟩
  induction i with
  | zero => rw [a]; exact t
  | succ i ih => exact joinA ih (next h v u i).1

theorem alwaysA (p : 0<n) (g : 4≤j) (t : IterA j n m) (q : m%2=1) (i) :
    ∃ y, IterA (j+i) n y ∧ (y%2=1 ↔ i%3=0) := by
  obtain ⟨_,_,_,_,a⟩ := continuation p g t q
  exact ⟨_,(a i).1,(a i).2.1⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.After
