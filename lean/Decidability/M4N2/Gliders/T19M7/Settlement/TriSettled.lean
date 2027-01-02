import Decidability.M4N2.Gliders.T19M7.Settlement.TriCPSRun

/-!
# A finite trit bound controls all finite arithmetic inputs below it

A hit gives a number, while a leading 2 or an exit forces a certified
stop. The bound is on the initial width only. Intermediate trit
words and the arguments of recursive arithmetic calls may be larger.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack

open W Result Joint Suffix

variable {x y z : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {P Q : Nat → Prop} {S T : Prop} {d : Option Nat}

open Double

inductive Settled : W → Bool → Prop where
 | yes {x : W} : H x hit → Settled x true
 | no {x y : W} : H x (exit y) → Settled x false
 | trap (x : W) : Settled (t x) false
 | more {x y : W} {b : Bool} : H x (nextW y) → Settled y b → Settled x b

variable {b : Bool}

theorem Settled.sound (p : Settled x b) : Den T S (exit x) 1 ↔ if b then T else S := by
  induction p with
  | yes g => exact success g
  | no g => exact failure g
  | trap x => exact Stack.trap _
  | more g _ ih => exact (cont g).trans ih

theorem Settled.extend (p : Settled x false) (z : W) : Settled (cat x z) false := by
  generalize h : false=b at p
  induction p generalizing z with
  | yes g => contradiction
  | no g =>
    obtain ⟨_,_,a⟩ := Suffix.extend g (by simp)
    exact .no (a e z)
  | trap x => exact .trap _
  | more g _ ih =>
    obtain ⟨_,_,a⟩ := Suffix.extend g (by simp)
    cases h
    exact .more (a e z) (ih _ rfl)

theorem Settled.det {b' : Bool} (p : Settled x b) (d : Settled x b') : b=b' := by
  have f := (p.sound (T:=True) (S:=False)).symm.trans d.sound
  cases b <;> cases b' <;> simp_all only [Bool.false_eq_true,if_true,if_false,iff_false,
    iff_true,not_true_eq_false]

def Through (l : Nat) := ∀ x, width x ≤ l → ∃ b, Settled x b
def All := ∀ x, ∃ b, Settled x b

theorem final (f : Through k) (p : score v ≤ k+1) : Den True True v 1 := by
  cases v with
  | hit => trivial
  | nextW x => exact stopped.mpr trivial
  | exit x =>
    change width x+1 ≤ k+1 at p
    obtain ⟨b,h⟩ := f x (by omega)
    rw [h.sound]
    cases b <;> trivial

theorem short (g : Suffix.Run shift u w v) : score v ≤ score u+w.length := by
  cases v with
  | hit => exact Nat.zero_le _
  | nextW x | exit x =>
    obtain ⟨_,p,_⟩ := Suffix.run_extend g (by simp)
    omega

theorem words (h : Through k) (d : w.length ≤ k) : ∃ t, J w t := by
  obtain ⟨v,p⟩ := run_total (exit e) w
  have f : score v ≤ 1 + w.length := short p
  rcases (on_program p).mpr (final h (by omega)) with ⟨a,_⟩|⟨_,a,_⟩ <;>
    obtain ⟨_,t,_⟩ := (Double.scan _).mp a <;> exact ⟨_,t⟩

theorem numbers (h : Through k) (d : w.length ≤ k+1) : ∃ t, Double.A (Double.c w) t := by
  obtain ⟨v,p⟩ := run_total (nextW e) w
  have f : score v ≤ 0+w.length := short p
  rcases (on_number p).mpr (final h (by omega)) with ⟨a,_⟩|⟨_,a,_⟩ <;> exact ⟨_,a⟩

theorem digits (p : 0<n) (d : n ≤ 2^k) : ∃ w, Double.c w=n ∧ w.length ≤ k := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero] at d
    exact ⟨[],by rw [ce]; omega,Nat.le_refl _⟩
  | succ k ih =>
    rw [Nat.pow_succ] at d
    obtain ⟨w,a,b⟩ := ih (n:=(n+1)/2) (by omega) (by omega)
    rcases natCases n with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨I::w,by rw [ci]; omega,Nat.succ_le_succ b⟩
    · exact ⟨O::w,by rw [co]; omega,Nat.succ_le_succ b⟩

theorem up_to (h : Through k) (p : 0<n) (d : n ≤ 2^(k+1)) : ∃ t, Double.A n t := by
  obtain ⟨w,rfl,l⟩ := digits p d
  exact numbers h l

theorem totalA (p : All) : Double.TotalA := by
  intro n d
  exact up_to (k:=n) (fun x _ => p x) d (Nat.le_of_lt (Seven.power_bound _))

theorem totalJ (p : All) : TotalJ := Double.total.mp (totalA p)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack
