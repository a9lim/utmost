import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedBudget
import Decidability.M4N2.Gliders.T19M7.Gaps.TriGapDecision

/-!
# Testing unbounded M7 recursion only on T19 output words

Every exceptional M7 orbit has a suffix whose entire gap sequence
agrees with that of a T19 history surrounded by runs of ones and zeros.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}

theorem reflected_step (h : LiveAt r) (u : r+s=2^k) (p : 0<s) :
    ∃ a, Gives s a ∧ a%2=0 ∧ F r+a=2^(k+1) := by
  have g := h.next
  have b : F r%2=0 := (h 1).2
  have a := (mirror (k:=k) (m:=r) (by omega) p).2 g
  have := Double.Seven.bound (show 0<r from (h 0).1)
  exact ⟨_,a,by omega,by rw [Nat.pow_succ]; omega⟩

theorem no_pure (h : LiveAt r) (u : r+2^j=2^k) : False := by
  obtain ⟨a,g,b,_⟩ := reflected_step h u (Nat.two_pow_pos _)
  rcases natCases j with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact Stack.reject_num (power_stop _) g
  rw [Nat.pow_succ,Nat.mul_comm] at g
  have := (base_iff (pure i).1).mp g
  omega

theorem seed_history (h : LiveAt r) (u : r+s=2^k) (t : Generated s) :
    ∃ j x w, Online.History x w ∧ r+2^(j+1)*Double.c w=2^k := by
  rcases (language s).mp t with ⟨j,rfl⟩|⟨j,x,w,g,rfl⟩
  · exact (no_pure h u).elim
  · exact ⟨_,_,_,g,u⟩

theorem shift_start (w j) :
    Double.Seven.start (put I j w) = 2^j*Double.Seven.start w := by
  rw [Double.Seven.start,Double.Seven.start,maskOnes,Nat.mul_left_comm]

theorem history_start (h : Online.History x w) (p : 0<r)
    (u : r+2^(j+1)*Double.c w=2^k) :
    ∃ l, w.length≤l ∧ k=j+1+l ∧ r=Double.Seven.start (put I j (fill w l)) := by
  have g := Double.pos w
  have d : 2^(j+1)≤2^(j+1)*Double.c w := Nat.le_mul_of_pos_right _ g
  have le : j+1≤k := by
    by_cases v : j+1≤k
    · exact v
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤j+1); omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add 2 (j+1) l] at u
  have f : Double.c w<2^l := by
    by_cases b : Double.c w<2^l
    · exact b
    have := Nat.mul_le_mul_left (2^(j+1)) (by omega : 2^l≤Double.c w)
    omega
  have a := (fits h).mp f
  refine ⟨l,a,rfl,?_⟩
  rw [shift_start,Double.Seven.start,fill_mask a,← Nat.mul_assoc,← Nat.pow_succ,Nat.succ_eq_add_one,Nat.mul_sub]
  omega

def Initial (r : Nat) := ∃ j x w l,
  Online.History x w ∧ w.length≤l ∧ r=Double.Seven.start (put I j (fill w l))

theorem reduction (h : LiveAt n) :
    ∃ i m, Initial (clip m (nth i n)) ∧ LiveAt (clip m (nth i n)) := by
  obtain ⟨i,m,_,t,u,g⟩ := live_seed h
  obtain ⟨_,_,_,a,q⟩ := seed_history g u t
  obtain ⟨l,d,_,b⟩ := history_start a (g 0).1 q
  exact ⟨i,m,⟨_,_,_,_,a,d,b⟩,g⟩

theorem suffix_gap (h : LiveAt n) :
    ∃ i r, Initial r ∧ LiveAt r ∧
      ∀ j, Lap.gap (nth (i+j) n)=Lap.gap (nth j r) := by
  obtain ⟨i,_,a,g⟩ := reduction h
  exact ⟨_,_,a,g,fun j => by rw [nth_sum,gap_at_prefix g]⟩

theorem wild (h : Wild n) : ∃ r, Initial r ∧ Wild r := by
  obtain ⟨i,r,a,g,f⟩ := suffix_gap h.1
  refine ⟨r,a,g,?_⟩
  rintro ⟨d,t⟩
  apply (h.tail i).2
  exact ⟨d,fun j => by rw [← nth_sum,f]; exact t j⟩

def HistoryBounds := ∀ r, Initial r → LiveAt r → ∃ d, Bounded r d

theorem wild_reduction : NoWild ↔ HistoryBounds := by
  constructor
  · exact fun g r _ => g r
  · intro p n h
    obtain ⟨i,_,a,g,f⟩ := suffix_gap h
    obtain ⟨d,t⟩ := p _ a g
    exact bounded_before (j:=i) (d:=d) (fun j => by rw [← nth_sum,f]; exact t j)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
