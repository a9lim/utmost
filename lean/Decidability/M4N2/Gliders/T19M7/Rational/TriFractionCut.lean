import Decidability.M4N2.Gliders.T19M7.Rational.TriFraction

/-!
# Dropping high multiples on rational B inputs
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u x y : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

theorem extend_E (e : E n) (l : n<2^k) (t) : E (n+2^k*t) := by
  induction e generalizing k with
  | odd i =>
    cases k with
    | zero => rw [Nat.pow_zero] at l; exfalso; omega
    | succ k =>
      rw [Nat.pow_succ',Nat.mul_assoc]
      exact (show 2*(i+2^k*t)+1=2*i+1+2*(2^k*t) by omega) ▸ E.odd _
  | @four n e ih =>
    have := e.pos
    match k with
    | 0 | 1 => exfalso; simp only [Nat.pow_zero,Nat.pow_one] at l; omega
    | k+2 =>
      rw [Nat.pow_add,show 2^2=4 by decide] at l ⊢
      rw [Nat.mul_comm (2^k) 4,Nat.mul_assoc,←Nat.mul_add]
      exact (ih (k:=k) (by omega)).four

theorem cut (c : b%2=1) (l : n<2^k) (t) :
    R b n=R b (n+2^k*t)-2*(2^k*t) := by
  induction k using Nat.strongRecOn generalizing n with
  | _ k ih =>
    by_cases p : n=0
    · rw [p,zero,Nat.zero_add]
      have := le c (2^k*t)
      omega
    rcases E.full (Nat.pos_of_ne_zero p) with e | ⟨i,rfl,e⟩
    · rcases e.split with ⟨i,rfl⟩ | ⟨i,rfl,d⟩
      · cases k with
        | zero => rw [Nat.pow_zero] at l; exfalso; omega
        | succ k =>
          rw [Nat.pow_succ'] at l ⊢
          rw [Nat.mul_assoc,odd (by omega),odd (n:=2*i+1+2*(2^k*t)) (by omega)]
          by_cases g : 2*i+1≤b
          · rw [show (2*i+1-b)/2=0 by omega,zero]
            have := le c ((2*i+1+2*(2^k*t)-b)/2)
            omega
          have a := ih k (by omega) (n:=(2*i+1-b)/2) (by omega)
          rw [show (2*i+1+2*(2^k*t)-b)/2=(2*i+1-b)/2+2^k*t by omega]
          omega
      · have := d.pos
        match k with
        | 0 | 1 => exfalso; simp only [Nat.pow_zero,Nat.pow_one] at l; omega
        | k+2 =>
          rw [Nat.pow_add,show 2^2=4 by decide] at l ⊢
          have f : i<2^k := by omega
          have x := ih k (by omega) f
          rw [Nat.mul_comm (2^k) 4,Nat.mul_assoc,←Nat.mul_add,four c d,
            four c (extend_E d f _)]
          by_cases q : R b i=0
          · rw [q,zero]
            have := le c (R b (i+2^k*t))
            omega
          have g := strict c d.pos
          have y := ih (k+1) (by omega) (n:=R b i) (by rw [Nat.pow_succ]; omega)
          rw [Nat.pow_succ',Nat.mul_assoc,
            show R b i+2*(2^k*t)=R b (i+2^k*t) by omega] at y
          omega
    · have := e.pos
      cases k with
      | zero => rw [Nat.pow_zero] at l; exfalso; omega
      | succ k =>
        rw [Nat.pow_succ'] at l ⊢
        rw [Nat.mul_assoc,←Nat.mul_add,base e,base (extend_E e (k:=k) (by omega) _)]
        omega

def run (b : Nat) : Nat → Nat → Nat
 | 0,n => n
 | j+1,n => run b j (R b n)

theorem run_add (b i j n) : run b (i+j) n=run b j (run b i n) := by
  induction i generalizing n with
  | zero => rw [Nat.zero_add,run]
  | succ i ih => rw [Nat.succ_add,run,run,ih]

theorem run_zero (b j) : run b j 0=0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run,zero,ih]

theorem run_range (c : b%2=1) (j n) : run b j n≤2^j*n := by
  induction j generalizing n with
  | zero => rw [run,Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _
  | succ j ih =>
    rw [run,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (le c n))

theorem run_scale (g : a%2=1) (c : b%2=1) (j n) :
    run (a*b) j (a*n)=a*run b j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [run,scale g c,ih,run]

theorem run_whole (c : b%2=1) (j n) : run b j (b*n)=b*nth j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [run,whole c,ih,nth]

theorem run_cut (c : b%2=1) (l : n<2^k) (t j) :
    run b j n=run b j (n+2^k*t)-2^j*(2^k*t) := by
  induction j generalizing n k with
  | zero => rw [run,run,Nat.pow_zero,Nat.one_mul,Nat.add_sub_cancel]
  | succ j ih =>
    rw [run,run,Nat.pow_succ,Nat.mul_assoc]
    have h := cut c l t
    by_cases q : R b n=0
    · have a := Nat.mul_le_mul_left (2^j)
        (show R b (n+2^k*t) ≤ 2*(2^k*t) by omega)
      have := run_range c j (R b (n+2^k*t))
      rw [q,run_zero]; omega
    have := le c n
    have v := ih (k:=k+1) (n:=R b n) (by rw [Nat.pow_succ]; omega)
    rw [Nat.pow_succ',Nat.mul_assoc,
      show R b n+2*(2^k*t)=R b (n+2^k*t) by omega] at v
    exact v

theorem compare_cut (c : b%2=1) (l : n<2^k) (s : n+2^k*t=b*m) (j) :
    run b j n=b*nth j m-2^j*(2^k*t) := by
  rw [run_cut c l t j,s,run_whole c]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Fraction
