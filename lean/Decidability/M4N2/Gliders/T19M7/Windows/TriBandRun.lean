import Decidability.M4N2.Gliders.T19M7.Windows.TriBandAll

/-!
# One common bounded-state computation

State values are below 3D and only B is evaluated. A inputs start
in the closed interval of states D through 3D−1.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

def go (k d : Nat) : Nat → Nat → Bool
 | 0,_ => true
 | h+1,n => decide (G n≤d) && go k d h (key k (F n))

theorem go_iff (v : Same (k+1) n m) (l : d<2^(k+1)) (h : Nat) :
    go (k+1) d h m=true ↔ ∀ i, i<h → G (nth i n)≤d := by
  induction h generalizing m n with
  | zero => exact ⟨fun _ i p => False.elim (Nat.not_lt_zero _ p),fun _ => rfl⟩
  | succ h ih =>
    rw [go,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨g,f⟩
      have a := Nat.lt_of_le_of_lt g l
      have q := (v.symm.next a).symm
      have b : Same (k+1) (F n) (key (k+1) (F m)) := Eq.trans q (same_key _ _)
      intro i e
      cases i with
      | zero => rw [nth,←v.symm.small a]; exact g
      | succ i => exact (ih b).mp f i (by omega)
    · intro g
      have a := g 0 (Nat.succ_pos _)
      rw [nth] at a
      have t := Nat.lt_of_le_of_lt a l
      exact ⟨by rwa [←v.small t],(ih (Eq.trans (v.next t) (same_key _ _))).mpr
        (fun i f => g (i+1) (by omega))⟩

def runA (k n d : Nat) := go (k+1) d (2^(k+1)+27) (mate (k+1) n)
def runB (k n d : Nat) := go (k+1) d (2^(k+1)+27) (key (k+1) n)

theorem runA_iff (p : 0<n) (l : d<2^(k+1)) :
    runA k n d=true ↔ SmallA n d :=
  (go_iff (n:=mate (k+1) n) rfl l _).trans (A_iff p l).symm

theorem runB_iff (l : d<2^(k+1)) :
    runB k n d=true ↔ Bounded n d :=
  (go_iff (same_key _ _) l _).trans (After.finite_test l).symm

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window
