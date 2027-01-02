import Decidability.M4N2.Gliders.T19M7.Iteration.TriAfterGaps

/-!
# Bounded gaps and eventual periodicity for arbitrary naturals

An orbit with unbounded gaps is already a live M7 counterexample
after discarding the first four terms.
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

theorem Six.same (r : Six n a b c d) (s : Six m a b c d)
    (t : k<6) : Lap.gap (nth k n) = Lap.gap (nth k m) := by
  unfold Six Three at r s
  rcases r with ⟨⟨r₁,r₂,r₃⟩,r₄,r₅,r₆⟩
  rcases s with ⟨⟨s₁,s₂,s₃⟩,s₄,s₅,s₆⟩
  match k with
  | 0 => exact r₁.trans s₁.symm
  | 1 => exact r₂.trans s₂.symm
  | 2 => exact r₃.trans s₃.symm
  | 3 => exact r₄.trans s₄.symm
  | 4 => exact r₅.trans s₅.symm
  | 5 => exact r₆.trans s₆.symm
  | k+6 => omega

theorem six_periodic (p : ∀ k, Six (nth (j+6*k) n) a b c d) :
    GapPeriod n j 6 := by
  intro t
  have v : j+t=j+6*(t/6)+t%6 := by omega
  have w : j+6+t=j+6*(t/6+1)+t%6 := by omega
  rw [v,w,nth_sum,nth_sum (j+6*(t/6+1))]
  exact Six.same (p _) (p _) (Nat.mod_lt _ (by decide))

theorem forced (g : 4≤j) (p : nth j n%2=1) : GapPeriod n (j+18) 6 := by
  rcases universal g p with q|q <;> exact six_periodic q

theorem before (e : Eventually (nth k n)) : Eventually n := by
  obtain ⟨i,j,t⟩ := e
  refine ⟨k+i,j,fun a => ?_⟩
  have h := t a
  rwa [← nth_sum,← nth_sum,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc] at h

theorem sweep (e : nth j n=0) : Eventually n := by
  apply before (k:=j)
  rw [e]
  exact ⟨0,0,fun _ => by rw [zero_nth,zero_nth]⟩

theorem excluded (p : ¬ Eventually n) : Lap.Wild (nth 4 n) := by
  have h : LiveAt (nth 4 n) := by
    intro i
    rw [← nth_sum]
    constructor
    · exact Nat.pos_of_ne_zero (fun e => p (sweep e))
    · by_cases b : nth (4+i) n%2=1
      · exact (p ⟨_,5,forced (by omega) b⟩).elim
      omega
  exact ⟨h,fun g => p (before ((periodic_iff _).mp
    ((bounded_iff _).mpr ⟨h,g⟩)).2)⟩

theorem cases_even (k n : Nat) :
    EvenFor k n ∨ ∃ i, i<k ∧ nth i n%2=1 := by
  induction k with
  | zero => exact .inl (fun _ a => (Nat.not_lt_zero _ a).elim)
  | succ k ih =>
    rcases ih with g|⟨j,l,g⟩
    · by_cases h : nth k n%2=1
      · exact .inr ⟨k,by omega,h⟩
      left
      intro i l
      by_cases a : i=k
      · rw [a]; omega
      exact g i (by omega)
    · exact .inr ⟨_,by omega,g⟩

theorem finite_period (h : d<2^(m+1)) (p : ∀ i, i<4+2^(m+1) → Lap.gap (nth i n)≤d) :
    ∃ i j, i+(j+1)≤4+2^(m+1)+23 ∧ GapPeriod n i (j+1) := by
  rcases cases_even (2^(m+1)) (nth 4 n) with e|⟨i,l,q⟩
  · by_cases u : nth (2^(m+1)) (nth 4 n)=0
    · rw [← nth_sum] at u
      refine ⟨4+2^(m+1),0,by omega,fun t => ?_⟩
      rw [nth_sum,nth_sum (4+2^(m+1)+1),nth_sum (4+2^(m+1)) 1,u,zero_nth,zero_nth,zero_nth]
    have b : GoodBlock (nth 4 n) d (2^(m+1)) :=
      ⟨Nat.pos_of_ne_zero u,e,fun i l => by rw [← nth_sum]; exact p _ (by omega)⟩
    obtain ⟨a,v⟩ := b.long h
    obtain ⟨i,j,l,t⟩ := v.periodic a h
    refine ⟨4+i,j,by rw [Nat.pow_succ]; omega,fun r => ?_⟩
    have q := t r
    rwa [← nth_sum,← nth_sum,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc] at q
  · rw [← nth_sum] at q
    exact ⟨_,5,by omega,forced (by omega) q⟩

theorem finite_test (h : d<2^(m+1)) :
    Bounded n d ↔ ∀ i, i<2^(m+1)+27 → Lap.gap (nth i n)≤d := by
  constructor
  · intro p i _; exact p i
  · intro p
    obtain ⟨i,j,l,q⟩ := finite_period (n:=n) h (fun k a => p _ (by omega))
    intro t
    induction t using Nat.strongRecOn with
    | _ t ih =>
      by_cases a : t<i+(j+1)
      · exact p t (by omega)
      have u := q (t-(i+(j+1)))
      rw [show i+(j+1)+(t-(i+(j+1)))=t by omega] at u
      rw [←u]
      exact ih _ (by omega)

theorem all_periodic (n : Nat) : Eventually n ↔ ∃ d, Bounded n d := by
  constructor
  · exact Eventually.bounded
  · rintro ⟨d,h⟩
    obtain ⟨i,j,_,g⟩ := finite_period (n:=n) (Double.Seven.power_bound d)
      (fun i _ => h i)
    exact ⟨i,j,g⟩

theorem wild_iff (n : Nat) : ¬ Eventually n ↔ Wild (nth 4 n) := by
  constructor
  · exact excluded
  · rintro h e
    obtain ⟨d,b⟩ := e.bounded
    exact h.2 ⟨_,b.tail _⟩

theorem no_wild_iff : NoWild ↔ ∀ n, Eventually n := by
  constructor
  · intro g n
    by_cases h : Eventually n
    · exact h
    · have p := excluded h
      exact (p.2 (g _ p.1)).elim
  · intro g n _; exact (g n).bounded

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.After
