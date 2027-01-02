import Decidability.M4N2.Gliders.T19M7.Tiles.M7Golden

/-!
# The reflected integer recursion

Replace the left blank supply in the M7 interpreter by ones. In T19
coordinates these are blanks. On magnitudes of negative codes, the
three nested calls are smaller. Thus the function f is total. The
open issue is its iteration, with one golden-ratio shift per step.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg

open Utmost Tiles Tiles.Golden

variable {n m k i j : Nat}

theorem phi_zero : phi 0 = 0 := by have := shape 0; omega
theorem phi_one : phi 1 = 1 := A0
theorem phi_two : phi 2 = 3 := phi_eq (by decide) (by decide) (by unfold Fits; decide)
theorem phi_three : phi 3 = 4 := phi_eq (by decide) (by decide) (by unfold Fits; decide)
theorem phi_next (n : Nat) : phi (n+1) = Golden.A n := rfl
theorem phi_A (n : Nat) : phi (Golden.A n) + 1 = Golden.B n := ZA n
theorem phi_B (n : Nat) : phi (Golden.B n) + 1 = Golden.A (Golden.B n) := ZB n
theorem phi_lt (h : i < j) : phi i < phi j := Nat.lt_of_succ_lt_succ (Z_incr h)
theorem phi_le (h : i ≤ j) : phi i ≤ phi j := by
  rcases Nat.eq_or_lt_of_le h with rfl | l
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (phi_lt l)
theorem grow (h : 2 ≤ n) : n < phi n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases q : k = 1
    · subst k; exact (by rw [phi_two]; decide)
    have := phi_lt (show k < k+1 by omega)
    have := ih (by omega)
    omega

theorem down (p : 2 < n) (h : Nested n) :
    2 ≤ 2*n-phi n ∧ phi (phi (2*n-phi n)) = n := by
  obtain ⟨k,rfl⟩ := nested_iff.mp ⟨by omega,h⟩
  have e := downAB k
  unfold Z at e
  have m := posA k
  have eq : 2*Golden.A (Golden.B k)-phi (Golden.A (Golden.B k)) = Golden.A k+1 := by omega
  rw [eq,phi_next,AA,phi_next]
  exact ⟨by omega,rfl⟩

theorem bounds (p : 2 < n) (h : Nested n) :
    2*n-phi n < n ∧ phi (2*n-phi n) < n := by
  obtain ⟨l,e⟩ := down p h
  have g := grow l
  have d := grow (show 2 ≤ phi (2*n-phi n) by omega)
  constructor <;> omega

/-- Finite approximations, stable by depth n on argument n. -/
def estimate : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, n =>
    if n ≤ 2 then 0 else
    if Z (n+1)-Z (n-1) = 4 then
      phi (estimate t (phi (estimate t (estimate t (2*n-phi n)))))
    else n-1

theorem contracts (t n : Nat) : estimate t n = 0 ∨
    2 ≤ estimate t n ∧ estimate t n < n := by
  induction t generalizing n with
  | zero => exact .inl rfl
  | succ t ih =>
    rw [estimate]
    by_cases p : n ≤ 2
    · rw [if_pos p]; exact .inl rfl
    rw [if_neg p]
    by_cases g : Z (n+1)-Z (n-1) = 4
    · rw [if_pos g]
      obtain ⟨l,e⟩ := down (by omega : 2 < n) g
      have u (a : Nat) : estimate t a ≤ a := by
        rcases ih a with v | v <;> omega
      generalize q : estimate t (phi (estimate t (estimate t (2*n-phi n)))) = v
      rcases ih (phi (estimate t (estimate t (2*n-phi n)))) with r | ⟨r,s⟩
      · rw [← q,r,phi_zero]; exact .inl rfl
      · have d := phi_le (Nat.le_trans (u (estimate t (2*n-phi n))) (u (2*n-phi n)))
        have a := phi_lt (Nat.lt_of_lt_of_le s d)
        have := grow r
        right
        rw [← q]
        constructor <;> omega
    · rw [if_neg g]; exact .inr ⟨by omega,by omega⟩

theorem cap (t n : Nat) : estimate t n ≤ n := by rcases contracts t n with h|h <;> omega

theorem stable (n : Nat) : ∀ t u, n ≤ t → n ≤ u → estimate t n = estimate u n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro t u ht hu
    by_cases l : n = 0
    · subst n; cases t <;> cases u <;> rfl
    cases t with
    | zero => omega
    | succ t =>
      cases u with
      | zero => omega
      | succ u =>
        rw [estimate,estimate]
        by_cases p : n ≤ 2
        · rw [if_pos p,if_pos p]
        rw [if_neg p,if_neg p]
        by_cases h : Z (n+1)-Z (n-1) = 4
        · rw [if_pos h,if_pos h]
          let m := 2*n-phi n
          have b : m < n ∧ phi m < n := bounds (by omega) h
          have d := cap u m
          have a := phi_le (Nat.le_trans (cap u (estimate u m)) d)
          rw [ih m b.1 t u (by omega) (by omega),
            ih (estimate u m) (by omega) t u (by omega) (by omega),
            ih (phi (estimate u (estimate u m))) (by omega) t u (by omega) (by omega)]
        · rw [if_neg h,if_neg h]

def f (n : Nat) := estimate n n
def G (n : Nat) := phi (f n)

theorem f_bound (n : Nat) : f n = 0 ∨ 2 ≤ f n ∧ f n < n := contracts n n
theorem f_le (n : Nat) : f n ≤ n := cap n n

theorem unroll (n : Nat) : f n = estimate (n+1) n :=
  stable n n _ (Nat.le_refl _) (by omega)
theorem stop (p : n ≤ 2) : f n = 0 := by rw [unroll,estimate,if_pos p]
theorem simple (p : 2 < n) (h : ¬Nested n) : f n = n-1 := by
  unfold Nested at h
  rw [unroll,estimate,if_neg (by omega : ¬n ≤ 2),if_neg h]
theorem nested (p : 2 < n) (h : Nested n) :
    f n = phi (f (phi (f (f (2*n-phi n))))) := by
  unfold Nested at h
  rw [unroll n,estimate,if_neg (by omega : ¬n ≤ 2),if_pos h]
  let m := 2*n-phi n
  have b : m < n ∧ phi m < n := bounds p h
  have d := f_le m
  have a := phi_le (Nat.le_trans (f_le (f m)) d)
  have e (k : Nat) (h : k ≤ n) : estimate n k = f k :=
    stable k n k h (Nat.le_refl _)
  rw [e m (by omega),e (f m) (by omega),e (phi (f (f m))) (by omega)]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg
