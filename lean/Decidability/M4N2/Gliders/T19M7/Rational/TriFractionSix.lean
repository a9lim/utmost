import Decidability.M4N2.Gliders.T19M7.Rational.TriFractionOdd

/-!
# A complete period and numerator test on the six rational phases
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u x y : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

theorem run_mul (e : run b q x=x) (j) : run b (q*j) x=x := by
  induction j with
  | zero => rw [Nat.mul_zero,run]
  | succ j ih => rw [Nat.mul_succ,run_add,ih,e]

theorem run_mod (e : run b q x=x) (j) : run b j x=run b (j%q) x := by
  have t := run_add b (q*(j/q)) (j%q) x
  rwa [Nat.add_comm (q*(j/q)),Nat.mod_add_div,run_mul e] at t

theorem shift (e : run b q x=x) (j) : run b q (run b j x)=run b j x := by
  rw [← run_add,Nat.add_comm,run_add,e]

theorem return_shift (g : 0<q) (e : run b q x=x) (j) :
    ∃ i, run b i (run b j x)=x := by
  refine ⟨q-j%q,?_⟩
  rw [run_mod e j,← run_add,Nat.add_sub_of_le, e]
  exact Nat.le_of_lt (Nat.mod_lt _ g)

def phase : Nat → Nat
 | 0 => 144133
 | 1 => 287636
 | 2 => 198280
 | 3 => 396497
 | 4 => 790096
 | _ => 72098

theorem exact_six : run 63 6 144133=144133 := by
  obtain ⟨a,b,c,d,e,f⟩ := steps
  simp only [run,a,b,c,d,e,f]

theorem at_phase (i) : run 63 i 144133=phase (i%6) := by
  rw [run_mod exact_six]
  have t : i%6<6 := by omega
  generalize i%6=j at *
  obtain ⟨a,b,c,d,e,f⟩ := steps
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp only [run,a,b,c,d,e,phase]
  | _+6 => omega

theorem divides (q) : run 63 q 144133=144133 ↔ q%6=0 := by
  rw [at_phase]
  have l : q%6<6 := by omega
  generalize q%6=j at *
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | _+6 => omega

def Known (b x : Nat) := ∃ i, 63*x=b*run 63 i 144133

theorem known_iff (b x) : Known b x ↔ ∃ j, j<6 ∧ 63*x=b*phase j := by
  constructor
  · rintro ⟨i,h⟩
    rw [at_phase] at h
    exact ⟨i%6,by omega,h⟩
  · rintro ⟨j,l,h⟩
    exact ⟨j,by rwa [at_phase,Nat.mod_eq_of_lt l]⟩

theorem Known.next (c : b%2=1) (v : Known b x) (q) : Known b (run b q x) := by
  obtain ⟨i,t⟩ := v
  exact ⟨i+q,by rw [run_add]; exact scaled_run (by decide) c t _⟩

theorem Known.touches (c : b%2=1) (v : Known b x) :
    ∃ i, run b i x%2=1 := by
  obtain ⟨i,t⟩ := v
  obtain ⟨j,f⟩ := return_shift (by decide) exact_six i
  have g := scaled_run (by decide) c t j
  rw [f] at g
  have h := congrArg (· % 2) g
  rw [Nat.mul_mod,Nat.mul_mod b,c,show 63%2=1 by decide,
    Nat.one_mul,Nat.mod_mod] at h
  exact ⟨j,h⟩

theorem Known.period (c : b%2=1) (v : Known b x) (q) :
    run b q x=x ↔ q%6=0 := by
  obtain ⟨i,t⟩ := v
  obtain ⟨j,f⟩ := return_shift (by decide) exact_six i
  rw [scaled_cycle (by decide) c t,←divides]
  constructor
  · intro h
    have d := shift h j
    rwa [f] at d
  · exact fun h => shift h _

theorem odd_iff (c : b%2=1) (g : 0<q) :
    (run b q x=x ∧ ∃ i, run b i x%2=1) ↔ (Known b x ∧ q%6=0) := by
  constructor
  · rintro ⟨e,i,p⟩
    have h : Known b (run b i x) := by
      rcases odd_necessary c p g (shift e i) with h|h
      · exact ⟨0,h⟩
      · exact ⟨3,by rw [at_phase]; exact h⟩
    obtain ⟨j,t⟩ := return_shift g e i
    have v := h.next c j
    rw [t] at v
    exact ⟨v,(v.period c _).mp e⟩
  · rintro ⟨v,l⟩
    exact ⟨(v.period c _).mpr l,v.touches c⟩

theorem Known.mult (v : Known b x) : 63 ∣ b := by
  obtain ⟨i,l,h⟩ := (known_iff b x).mp v
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => rw [phase] at h <;> omega
  | _+6 => omega

theorem fixed_iff (c : b%2=1) (p : 0<x) :
    R b x=x ↔ ∃ n, 0<n ∧ x=b*n ∧ F n=n := by
  constructor
  · intro h
    obtain ⟨n,f,_,v,w⟩ := (cycle_denominator c p (by decide : 0<1)).mp h
    change 1*x=b*n at f
    change R 1 n=n at w
    rw [single] at w
    exact ⟨n,v,by omega,w⟩
  · rintro ⟨n,_,rfl,h⟩
    rw [whole c,h]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction
