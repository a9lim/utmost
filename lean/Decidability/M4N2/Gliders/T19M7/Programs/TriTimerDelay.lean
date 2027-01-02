import Decidability.M4N2.Gliders.T19M7.Programs.TriTimerRun
import Decidability.M4N2.Gliders.M7.Tests

/-!
# An odd M7 result reaches the other timer parity after three indices
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

variable {w v u : Word}
local notation "M" => Double.Seven.start

open Decidability.M4N2.CDScan (R zeros P)
variable {x y : Word} {i l h : Nat}
local notation "V" => Double.Seven.value

theorem can_realize (g : F n%2=0) (p : 0<F n) (d : V x=n) :
    ∃ y, R .turn x y ∧ V y=F n := by
  subst n
  obtain ⟨y,h⟩ := (Double.Seven.realize p).2 (E_of_even p g)
  exact ⟨_,h,(Double.Seven.read h).2.2⟩

theorem low_off (g : F (V x)%2=1) : M7.Off x := by
  obtain ⟨_,m,d,h⟩ := unique_odd
    (n:=V x) (x:=F (V x)/2) (by omega)
  obtain ⟨_,rfl,u⟩ := clearBit d h.pos
  obtain ⟨j,w,rfl⟩ := highOf u h
  exact ⟨j,w,rfl⟩

theorem covered_E (p : M7.Covered x) : E (F (V x)) := by
  obtain ⟨k,t,h⟩ := M7.covered_result p
  rw [← (Double.Seven.read h).2.2,← Nat.mul_succ]
  exact Double.Seven.high _ _

theorem delay (g : F n%2=0) (h : F (F n)%2=0) (t : F (F (F n))%2=1) :
    E (F (4 * F (F (F n)))) := by
  have b : 0<F (F n) := by
    by_cases q : F (F n)=0
    · rw [q,Double.Seven.zero] at t; contradiction
    · omega
  have a : 0<F n := by
    by_cases q : F n=0
    · rw [q,Double.Seven.zero] at b; contradiction
    · omega
  obtain ⟨y,r,e⟩ := can_realize g a (digits (Nat.le_refl _))
  obtain ⟨z,f,d⟩ := can_realize h b e
  obtain ⟨u,v,i,j,w,rfl⟩ := M7.rotate_of_off (M7.safe_result r) f (low_off (by rwa [d]))
  have q := (Double.Seven.read (M7.rotate_one f)).2
  rw [lowPair,e,four h] at q
  rw [show 4 * F (F (F n))=V (M7.rotate u v i j w) by omega]
  exact covered_E (M7.rotate_covered _ _ _ _ _)

/-- First odd output at visit i, with the initial visit numbered zero. -/
structure HaltAt (i n : Nat) : Prop where
  before : EvenFor i (F n)
  last : nth (i+1) n%2=1

theorem HaltAt.pop (g : HaltAt (i+1) n) : F n%2=0 ∧ HaltAt i (F n) :=
  ⟨g.before 0 (Nat.succ_pos _),fun j t => g.before (j+1) (by omega),g.last⟩

theorem HaltAt.push (g : HaltAt i (F n)) (h : F n%2=0) :
    HaltAt (i+1) n := ⟨even_cons h g.before,g.last⟩

theorem least_halt (h : nth (i+1) n%2=1) : ∃ a, a≤i ∧ HaltAt a n := by
  induction i generalizing n with
  | zero => exact ⟨0,Nat.le_refl _,fun _ t => by exfalso; omega,h⟩
  | succ i ih =>
    by_cases q : F n%2=1
    · exact ⟨0,Nat.zero_le _,fun _ t => by exfalso; omega,q⟩
    obtain ⟨a,l,g⟩ := ih h
    exact ⟨a+1,by omega,g.push (by omega)⟩

theorem through (g : EvenFor i (F n)) (j : Nat) :
    response (i+j) n=response j (nth i n) := by
  induction i generalizing n with
  | zero => rw [Nat.zero_add,nth]
  | succ i ih =>
    rw [show i+1+j=i+j+1 by omega,next (g 0 (by omega)),nth]
    exact ih (fun k a => g (k+1) (by omega))

theorem HaltAt.flash (g : HaltAt i n) : response (i+1) n%2=1 := by
  rw [through g.before 1,response,low]
  have h := g.last
  rw [nth_sum] at h
  exact h

theorem HaltAt.after (g : HaltAt i n) (l : 2≤i) :
    E (response (i+2) n) := by
  match i with
  | 0 | 1 => exfalso; omega
  | j+2 =>
    have t : EvenFor j (F n) := fun s b => g.before s (by omega)
    rw [Nat.add_assoc,through t]
    have a : F (nth j n)%2=0 := by
      have z := g.before j (by omega)
      change nth (j+1) n%2=0 at z
      rw [nth_sum] at z
      exact z
    have b : F (F (nth j n))%2=0 := by
      have z := g.before (j+1) (by omega)
      change nth (j+2) n%2=0 at z
      rw [nth_sum] at z
      exact z
    have c := g.last
    rw [Nat.add_assoc,nth_sum] at c
    rw [response,read (show EvenFor 2 (F (nth j n)) by
      intro r d
      match r with
      | 0 => exact a
      | 1 => exact b
      | _+2 => omega),←Nat.mul_assoc]
    exact delay a b c

theorem HaltAt.both (g : HaltAt i n) (l : 2≤i) (d : i+3≤j) :
    response j n%2=1 := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
    by_cases h : i+5≤j
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
      rw [Nat.add_comm]
      exact stays (ih k (by omega) (by omega))
    by_cases e : j=i+3
    · subst j; exact stays g.flash
    rw [show j=i+2+2 by omega,response,Double.Seven.base (g.after l)]
    have := (g.after l).pos; omega

theorem HaltAt.same (g : HaltAt i n) (h : i+1≤j) (a : (i+1)%2=j%2) :
    response j n%2=1 := by
  induction j using Nat.strongRecOn with
  | _ j ih =>
    by_cases b : j=i+1
    · subst j; exact g.flash
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
    rw [Nat.add_comm]
    exact stays (ih k (by omega) (by omega) (by omega))

theorem HaltAt.before_eq (g : HaltAt i n) (l : j≤i) :
    response j n=2*nth (j+1) n :=
  read (fun a h => g.before a (by omega))

theorem HaltAt.pattern (g : HaltAt i n) (l : 2≤i) :
    response j n%2=1 ↔ j=i+1 ∨ i+3≤j := by
  constructor
  · intro p
    by_cases d : j≤i
    · rw [g.before_eq d] at p; omega
    by_cases e : j=i+2
    · subst j
      have := g.before_eq (Nat.le_refl i)
      have q := (show E (nth (i+1) n) from
        (show 2*(nth (i+1) n/2)+1=nth (i+1) n by have := g.last; omega) ▸ E.odd _)
      rw [response,this,←Nat.mul_assoc,show 2*2=4 by rfl,low,even_of_E q] at p
      contradiction
    omega
  · rintro (rfl|h)
    · exact g.flash
    exact g.both l h

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
