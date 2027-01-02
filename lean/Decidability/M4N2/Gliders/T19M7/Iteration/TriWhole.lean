import Decidability.M4N2.Gliders.T19M7.Programs.TriBufferP
import Decidability.M4N2.Gliders.T19M7.Iteration.TriAfterMirror
import Decidability.M4N2.Gliders.T19M7.Programs.TriRegular

/-!
# Keeping the entire successful P result

Each such step appends two bits in length. In arithmetic it is 2B
on twice the complement. This preserves the truncation identity.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole

open Double Double.Seven Lap
open Buffer (powers)
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B
local notation "M" => Double.Seven.start
variable {w x y u v t l : Word} {i h : Nat}

def run : Nat → Nat → Nat
 | 0,n => n
 | j+1,n => run j (2*F n)

theorem sum_run (m n k : Nat) : run (m+n) k=run n (run m k) := by
  induction m generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,run,run,ih]

theorem returns (p : powers w i=some x) (j) :
    powers w (i+j)=powers x j := by
  induction j with
  | zero => exact p
  | succ j ih => rw [←Nat.add_assoc,powers,ih]; rfl

theorem absent (p : powers w i=none) (j) : powers w (i+j)=none := by
  induction j with
  | zero => exact p
  | succ j ih => rw [←Nat.add_assoc,powers,ih]; rfl

theorem append (p : powers w i=some x) (s : Word) :
    powers (w++s) i=some (x++s) := by
  induction i generalizing x with
  | zero =>
    cases p; rfl
  | succ i ih =>
    cases z : powers w i with
    | none => rw [absent z 1] at p; contradiction
    | some y =>
      rw [returns z 1] at p
      rw [returns (ih z) 1]
      change Space.probe y 0=some x at p
      rw [Space.probe,put,List.append_nil] at p
      exact Sister.local_call p _

theorem length (p : powers w i=some x) : x.length=w.length+2*i := by
  induction i generalizing x with
  | zero => cases p; rfl
  | succ i ih =>
    cases z : powers w i with
    | none => rw [absent z 1] at p; contradiction
    | some y =>
      rw [returns z 1] at p
      have := Timer.finished (w:=y) (v:=x) p
      have := ih z; omega

theorem run_zero (j) : run j 0=0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run,Double.Seven.zero,Nat.mul_zero,ih]

theorem arithmetic (w j) :
    run j (M w) = ((powers w j).map Double.Seven.start).getD 0 := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    rw [run,Nat.add_comm j 1]
    cases z : powers w 1 with
    | none =>
      rw [absent z,(no_return _).mpr z,Nat.mul_zero,run_zero]
      rfl
    | some y =>
      rw [returns z,(returned (w:=w) (y:=y) z).1]
      exact ih y

theorem arithmetic_some (p : powers w j=some x) : run j (M w)=M x := by
  rw [arithmetic,p]; rfl

theorem upper (j n) : run j n ≤ 4^j*n := by
  induction j generalizing n with
  | zero => simp [run]
  | succ j ih =>
    rw [run,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (by have := Lap.range n; omega))

theorem below (p : 0<n) (j) : run (j+1) n < 4^(j+1)*n := by
  rw [run,Nat.pow_succ,Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (upper _ _) (Nat.mul_lt_mul_of_pos_left
    (by have := Double.Seven.bound p; omega) (by exact Nat.pow_pos (by decide)))

theorem twice_clip (m n) : Lap.clip (m+1) (2*n) = 2*Lap.clip m n := by
  unfold Lap.clip
  rw [Nat.pow_succ 2 (m+1),Nat.mul_comm (2^(m+1)),Nat.mul_mod_mul_left]

theorem truncate (j m n) :
    run j (Lap.clip m n) = run j n-4^j*(n-Lap.clip m n) := by
  induction j generalizing m n with
  | zero =>
    have := clip_le m n
    rw [run,run,Nat.pow_zero,Nat.one_mul]; omega
  | succ j ih =>
    rw [run,run,Nat.pow_succ,Nat.mul_assoc]
    by_cases h : 0<F (Lap.clip m n)
    · obtain ⟨a,b⟩ := clip_next h
      rw [←a,←twice_clip,ih,twice_clip,a,
        show 2*F n-2*F (Lap.clip m n)=4*(n-Lap.clip m n) by omega]
    have f := Lap.truncate m n
    have u := Nat.mul_le_mul_left (4^j) (show 2*F n ≤ 4*(n-Lap.clip m n) by omega)
    have := upper j (2*F n)
    rw [show F (Lap.clip m n)=0 by omega,Nat.mul_zero,run_zero]
    omega

theorem positive (p : powers w (j+1)=some x) : 0<M x := by
  cases z : powers w j with
  | none => rw [absent z 1] at p; contradiction
  | some y =>
    rw [returns z 1] at p
    have := returned (w:=y) (y:=x) p
    unfold Double.Seven.start
    omega

theorem insertion (p : powers (u++v) (j+1)=some ((u++t)++v)) :
    powers u (j+1)=some (u++t) := by
  have b := length p
  simp only [List.length_append] at b
  have e : span (u++t)=4^(j+1)*span u := by
    rw [span,span,List.length_append,show 4=2^2 by decide,← Nat.pow_mul,←Nat.pow_add]
    congr 1; omega
  have a : Lap.clip u.length (M (u++v))=M u := residue _ _
  have g := truncate (j+1) u.length (M (u++v))
  rw [a,arithmetic_some p,start_append (u++t),start_append u v,e,
    Nat.mul_assoc,Nat.add_sub_cancel_left] at g
  have h : 0<M (u++v) := by
    have t := arithmetic_some p
    have := positive p
    by_cases c : M (u++v)=0
    · rw [c,run_zero] at t; omega
    · omega
  have f := below h j
  rw [arithmetic_some p,start_append (u++t),start_append u v,e,
    Nat.mul_assoc,Nat.mul_add] at f
  have r : 0<M u := by
    by_cases c : M u=0
    · rw [c,Nat.mul_zero] at f; omega
    · omega
  cases z : powers u (j+1) with
  | none =>
    have d := arithmetic u (j+1)
    rw [z] at d
    change run _ _=0 at d
    rw [start_append u t,d] at g
    omega
  | some y =>
    have l := length z
    apply congrArg some
    apply Travel.mask_equal
    · rw [List.length_append]; omega
    rw [arithmetic_some z,Nat.add_sub_cancel] at g
    unfold Double.Seven.start at g; omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Whole
