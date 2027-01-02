import Decidability.M4N2.Gliders.T19M7.Programs.TriTimerDelay

/-!
# One prefix for a bounded M7 computation

At each positive even index j the leading run in one return tests
for a halt through j+1. Immediate halts are detected on the input.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

variable {w v u : Word}
local notation "M" => Double.Seven.start

/-- Positive even valuation or exactly one factor of two. -/
def Flag (n : Nat) := E n ∨ n%4=2

theorem odd_E (p : n%2=1) : E n :=
  (show 2*(n/2)+1=n by omega) ▸ E.odd _

theorem twice (n : Nat) : E (2*n) ↔ F n%2=1 := by
  constructor
  · intro h
    obtain ⟨k,rfl,a⟩ : ∃ k, n=2*k ∧ E k := by
      rcases h.split with ⟨_,u⟩|⟨k,u,t⟩
      · exfalso; omega
      exact ⟨_,by omega,t⟩
    rw [Double.Seven.base a]
    have := a.pos; omega
  · intro p
    obtain ⟨_,m,rfl,g⟩ := unique_odd (n:=n) (x:=F n/2) (by omega)
    rw [←Nat.mul_assoc]; exact g.four

theorem flag (n : Nat) : Flag (2*n) ↔ n%2=1 ∨ F n%2=1 := by
  rw [Flag,twice,or_comm]
  exact or_congr (by constructor <;> omega) Iff.rfl

theorem overshot (h : F n%2=0) (e : j%2=0)
    (f : HaltAt k n) (l : k<j) : Flag (response j n) := by
  left
  match k with
  | 0 => have q : F n%2=1 := f.last; exfalso; omega
  | 1 => exact odd_E (f.same (by omega) (by omega))
  | k+2 =>
    by_cases b : j=k+2+2
    · subst j; exact f.after (by omega)
    exact odd_E ((f.pattern (by omega)).mpr (by omega))

theorem early (h : F n%2=0) (e : j%2=0)
    (f : ¬ EvenFor j (F n)) : Flag (response j n) := by
  cases j with
  | zero => exact (f (fun _ x => by exfalso; omega)).elim
  | succ j =>
    have u : Red j n := by
      have : Decidable (Red j n) := by unfold Red; infer_instance
      by_cases d : Red j n
      · exact d
      · exact (f ((clear_iff _ _).mp d)).elim
    obtain ⟨i,l,p⟩ := (red_iff _ _).mp u
    obtain ⟨_,k,t⟩ := least_halt p
    exact overshot h e t (by omega)

theorem earlier (h : ¬ EvenFor j (F n)) : Red (j+1) n := by
  cases j with
  | zero => exact (h (fun _ x => by exfalso; omega)).elim
  | succ j =>
    have : Decidable (Red j n) := by unfold Red; infer_instance
    by_cases q : Red j n
    · exact q.next.next
    · exact (h ((clear_iff _ _).mp q)).elim

theorem on_time (h : EvenFor j (F n)) :
    Flag (response j n) ↔ Red (j+1) n := by
  rw [read h,flag,red_iff]
  constructor
  · rintro (g|g)
    · exact ⟨j,by omega,g⟩
    · exact ⟨j+1,by omega,by rw [nth_sum]; exact g⟩
  · rintro ⟨i,l,a⟩
    by_cases d : i<j
    · have b : nth (i+1) n%2=0 := h i d
      exfalso; omega
    by_cases r : i=j
    · subst i; exact .inl a
    rw [show i=j+1 by omega,nth_sum] at a
    exact .inr a

theorem one (h : F n%2=0) (e : j%2=0) :
    Flag (response j n) ↔ Red (j+1) n := by
  have dec : Decidable (EvenFor j (F n)) := by unfold EvenFor; infer_instance
  by_cases f : EvenFor j (F n)
  · exact on_time f
  · exact iff_of_true (early h e f) (earlier f)

theorem one_all (e : j%2=0) :
    (F n%2=1 ∨ Flag (response j n)) ↔ Red (j+1) n := by
  by_cases d : F n%2=1
  · exact iff_of_true (.inl d) (.immediate d _)
  rw [or_iff_right d,one (by omega) e]

theorem unmarked (h : F n%2=0) (e : j%2=0) (f : ¬Flag (response j n)) :
    ¬Red j n := fun a => f ((one h e).mpr a.next)

theorem timed_out (h : F n%2=0) (e : j%2=0) (z : response j n=0) :
    ¬Red j n ∧ nth (j+1) n=0 := by
  have a : ¬Flag (response j n) := by
    rw [z]
    rintro (p|b)
    · exact Nat.lt_irrefl _ p.pos
    · contradiction
  have d := unmarked h e a
  exact ⟨d,by rw [(pair d).1] at z; omega⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
