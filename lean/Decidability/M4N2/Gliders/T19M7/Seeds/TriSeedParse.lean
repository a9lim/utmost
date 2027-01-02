import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedWord

/-!
# Grouping arbitrary successful single-bit extensions into T19 trits

Every reflected distance is a power of two or a shifted T19 history.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}

def Dist (n s : Nat) := ∃ p, OpenTop n p s

theorem dist_zero : Dist 0 s ↔ s=1 := by
  constructor
  · rintro ⟨_,h⟩; exact (h.unique .zero).2
  · rintro rfl; exact ⟨_,.zero⟩

theorem dist_odd : Dist (2*n+1) s ↔ ∃ z, Dist n z ∧ s=2*z := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,_,a,_,t⟩ := unodd h
    exact ⟨_,⟨_,a⟩,t⟩
  · rintro ⟨_,⟨_,h⟩,rfl⟩; exact ⟨_,.odd h⟩

theorem dist_four (d : Closed n) : Dist (4*n) s ↔ ∃ b, Eval n b ∧ s=2*b := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,_,a,g,t⟩ := unfour d h
    exact ⟨_,⟨_,_,a,g⟩,t⟩
  · rintro ⟨_,h,rfl⟩; exact h.top d

theorem dist_pass (e : E n) (p : 0<F n) :
    Dist (4*n) s ↔ ∃ z, Dist (F n) z ∧ s=2*z := by
  constructor
  · rintro ⟨_,h⟩
    generalize he : 4*n=j at h
    cases h with
    | @passed m _ _ _ _ a =>
      cases (show n=m by omega)
      exact ⟨_,⟨_,a⟩,rfl⟩
    | @direct m _ _ _ _ a =>
      cases (show n=m by omega)
      rw [a.miss] at p; contradiction
    | _ => have := e.pos; exfalso; omega
  · rintro ⟨_,⟨_,h⟩,rfl⟩; exact ⟨_,.passed e p h⟩

theorem zeros_shift (j n s) :
    Dist (pack (Block.zeros j e) n) s ↔ ∃ z, Dist n z ∧ s=2^(2*j)*z := by
  induction j generalizing n with
  | zero => simp [Block.zeros,pack]
  | succ j ih =>
    rw [Block.zeros,pack,ih,show 4*n+3=2*(2*n+1)+1 by omega,Nat.mul_succ 2 j,Nat.pow_add]
    simp only [Nat.mul_assoc (2^(2*j))]
    constructor
    · rintro ⟨_,a,rfl⟩
      obtain ⟨_,g,rfl⟩ := dist_odd.mp a
      obtain ⟨_,t,rfl⟩ := dist_odd.mp g
      exact ⟨_,t,by rw [← Nat.mul_assoc 2 2]⟩
    · rintro ⟨_,a,rfl⟩
      exact ⟨_,dist_odd.mpr ⟨_,dist_odd.mpr ⟨_,a,rfl⟩,rfl⟩,by rw [← Nat.mul_assoc 2 2]⟩

theorem zeros_first (j s) :
    Dist (pack (Block.zeros j e) 1) s ↔ s=2^(2*j+1) := by
  rw [zeros_shift,Nat.pow_succ]
  constructor
  · rintro ⟨_,⟨_,a⟩,rfl⟩
    rw [(a.unique (.odd .zero)).2]
  · rintro rfl; exact ⟨_,⟨_,.odd .zero⟩,rfl⟩

theorem pack_tail (x j s) :
    Dist (pack (Band.putTail x j) 1) s ↔ ∃ z, Dist (code x) z ∧ s=2^j*z := by
  rw [Band.putTail,pack_cat]
  rcases natCases j with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [Band.tail0,pack]; exact zeros_shift _ _ _
  rw [Band.tail1,pack,zeros_shift,show 8*pack x 1+1=2*code x+1 by unfold code; omega,
    Nat.pow_succ]
  constructor
  · rintro ⟨_,t,rfl⟩
    obtain ⟨_,g,rfl⟩ := dist_odd.mp t
    exact ⟨_,g,by rw [Nat.mul_assoc]⟩
  · rintro ⟨_,t,rfl⟩
    exact ⟨_,dist_odd.mpr ⟨_,t,rfl⟩,by rw [Nat.mul_assoc]⟩

theorem power_stop (j) : Double.A (2^(2*j)) none := by
  induction j with
  | zero => exact .one
  | succ j ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm]
    exact .stop (pure j).1 ih

theorem reject_two : ¬ Dist (code (t e)) s := by
  rintro ⟨_,h⟩
  have g : Stack.Data True False (t e) 2 := by
    obtain ⟨_,a,u,d,_⟩ := unfour (Closed.one.pack (t e)) h
    obtain ⟨_,b,r⟩ := (run .one (t e)).mp ⟨a,_,_,u,d⟩
    cases initial.unique b
    exact (Stack.data_five _).mpr r
  exact (Stack.data_wall _).mp g

inductive Program where
 | power (k : Nat)
 | shift (x : W) (k : Nat)
 deriving Repr

def Meaning : Program → Nat → Prop
 | .power k,s => s=2^k
 | .shift x k,s => ∃ z, Dist (code x) z ∧ s=2^k*z

def twiceP : Program → Program
 | .power k => .power (k+1)
 | .shift x k => .shift x (k+1)

def useP : Program → Program
 | .power k => .shift (if k%2=1 then Block.zeros (k/2) e else t e) 0
 | .shift x k => .shift (Band.putTail x k) 0

theorem twiceP_iff (v s) : Meaning (twiceP v) s ↔ ∃ z, Meaning v z ∧ s=2*z := by
  cases v with
  | power k => simp only [twiceP,Meaning,Nat.pow_succ,Nat.mul_comm (2^k) 2,exists_eq_left]
  | shift x k =>
    rw [twiceP,Meaning,Nat.pow_succ,Nat.mul_comm (2^k) 2]
    constructor
    · rintro ⟨_,g,rfl⟩
      exact ⟨_,⟨_,g,rfl⟩,Nat.mul_assoc _ _ _⟩
    · rintro ⟨_,⟨_,g,rfl⟩,rfl⟩
      exact ⟨_,g,(Nat.mul_assoc _ _ _).symm⟩

theorem shift_zero (x s) : Meaning (.shift x 0) s ↔ Dist (code x) s := by
  simp [Meaning]

theorem conversion (p : ∀ i, Dist (pack x 1) i ↔ Meaning v i) :
    Meaning (.shift x 0) s ↔ ∃ z b, Meaning v z ∧ Gives z b ∧ s=2*b := by
  rw [shift_zero,code,dist_four (Closed.one.pack x)]
  constructor
  · rintro ⟨_,⟨_,_,a,g⟩,rfl⟩
    exact ⟨_,_,(p _).mp ⟨_,a⟩,g,rfl⟩
  · rintro ⟨z,_,a,g,rfl⟩
    obtain ⟨_,t⟩ := (p _).mpr a
    exact ⟨_,⟨_,_,t,g⟩,rfl⟩

theorem useP_iff (v s) :
    Meaning (useP v) s ↔ ∃ z b, Meaning v z ∧ Gives z b ∧ s=2*b := by
  cases v with
  | power k =>
    rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [useP,if_neg (by omega : 2*j%2≠1),shift_zero]
      constructor
      · intro t; exact (reject_two t).elim
      · rintro ⟨_,_,a,g,_⟩
        rw [Meaning] at a
        subst_vars
        exact (Stack.reject_num (power_stop _) g).elim
    · rw [useP,if_pos (by omega : (2*j+1)%2=1),show (2*j+1)/2=j by omega]
      exact conversion (zeros_first j)
  | shift x k => exact conversion (pack_tail x k)

theorem generate (g : Generated s) : ∃ v, Meaning v s := by
  induction g with
  | one => exact ⟨.power 0,rfl⟩
  | twice _ ih =>
    obtain ⟨_,a⟩ := ih
    exact ⟨_,(twiceP_iff _ _).mpr ⟨_,a,rfl⟩⟩
  | use _ g ih =>
    obtain ⟨_,a⟩ := ih
    exact ⟨_,(useP_iff _ _).mpr ⟨_,_,a,g,rfl⟩⟩

theorem Generated.shift (h : Generated n) (j) : Generated (2^j*n) := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact h
  | succ j ih => rw [Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc]; exact .twice ih

theorem language (s) :
    Generated s ↔ (∃ j, s=2^j) ∨ ∃ j x w, Online.History x w ∧ s=2^(j+1)*Double.c w := by
  constructor
  · intro t
    obtain ⟨v,a⟩ := generate t
    cases v with
    | power j => exact .inl ⟨j,a⟩
    | shift x j =>
      obtain ⟨_,⟨_,h⟩,rfl⟩ := a
      obtain ⟨_,w,f,rfl⟩ := exact_read h
      exact .inr ⟨_,_,_,f,by rw [Nat.pow_succ,Nat.mul_assoc]⟩
  · rintro (⟨j,rfl⟩|⟨j,_,_,h,rfl⟩)
    · simpa only [Nat.mul_one] using Generated.one.shift j
    · rw [Nat.pow_succ,Nat.mul_assoc]
      exact (encoded h).gen.shift _

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
