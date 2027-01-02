import Decidability.M4N2.Gliders.T19M7.Iteration.TriAfterPhase

/-!
# The six gaps on the arithmetic continuation

The two phases are the cylinders 3003 mod 4096 and 12015 mod 16384.
Three steps take either one to the other.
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

set_option maxRecDepth 2000 in
set_option maxHeartbeats 600000 in
theorem checkA : F 3003 = 5996 ∧ F 5996 = 6008 ∧ F 6008 = 12015 := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 600000 in
theorem checkC : F 12015 = 23984 ∧ F 23984 = 24030 ∧ F 24030 = 48059 := by
  decide +kernel

def Three (n a b : Nat) :=
  Lap.gap n=a ∧ Lap.gap (F n)=b ∧ Lap.gap (F (F n))=1

theorem on_low (p : Lap.clip k n=m)
    (u : F m=a) (v : F a=b) (w : F b=c) (g : 0<c) :
    F n=a+2*(n-m) ∧ F (F n)=b+4*(n-m) ∧
    F (F (F n))=c+8*(n-m) := by
  have r := truncate_nth k n 1
  have s := truncate_nth k n 2
  have t := truncate_nth k n 3
  have l := Double.Seven.zero
  have ha : 0<a := by
    by_cases h : a=0
    · rw [h,l] at v; rw [← v,l] at w; omega
    · omega
  have hb : 0<b := by
    by_cases h : b=0
    · rw [h,l] at w; omega
    · omega
  simp only [p,nth,u,v,w,show 2^1=2 by decide,show 2^2=4 by decide,
    show 2^3=8 by decide] at r s t
  exact ⟨by omega,by omega,by omega⟩

theorem First.triple (p : First n) : Three n 10 5984 ∧ Second (nth 3 n) := by
  obtain ⟨u,v,w⟩ := checkA
  have h := on_low (k:=11) (m:=3003) (n:=n) p u v w (by decide)
  unfold First at p
  unfold Three Second Lap.gap
  simp only [nth]
  exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩

theorem Second.triple (p : Second n) : Three n 46 23938 ∧ First (nth 3 n) := by
  obtain ⟨u,v,w⟩ := checkC
  have h := on_low (k:=13) (m:=12015) (n:=n) p u v w (by decide)
  unfold Second at p
  unfold Three First Lap.gap
  simp only [nth]
  exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩

def Six (n a b c d : Nat) :=
  Three n a b ∧ Three (nth 3 n) c d

theorem First.six (p : First n) : Six n 10 5984 46 23938 ∧ First (nth 6 n) :=
  ⟨⟨p.triple.1,p.triple.2.triple.1⟩,p.triple.2.triple.2⟩

theorem Second.six (p : Second n) : Six n 46 23938 10 5984 ∧ Second (nth 6 n) :=
  ⟨⟨p.triple.1,p.triple.2.triple.1⟩,p.triple.2.triple.2⟩

theorem First.all (p : First n) (k) : First (nth (6*k) n) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [Nat.mul_succ,nth_sum]
    exact ih.six.2

theorem Second.all (p : Second n) (k) : Second (nth (6*k) n) := by
  induction k with
  | zero => exact p
  | succ k ih =>
    rw [Nat.mul_succ,nth_sum]
    exact ih.six.2

theorem universal (g : 4≤j) (p : nth j n%2=1) :
    (∀ k, Six (nth (j+18+6*k) n) 10 5984 46 23938) ∨
    (∀ k, Six (nth (j+18+6*k) n) 46 23938 10 5984) := by
  rcases reach (any g p) with t|t
  · left; intro k; rw [nth_sum,nth_sum]; exact (t.all k).six.1
  · right; intro k; rw [nth_sum,nth_sum]; exact (t.all k).six.1

theorem Six.jump (p : Six n a b c d) :
    nth 6 n+32*a+16*b+8+4*c+2*d+1=64*n := by
  unfold Six Three at p
  have t := gap_eq n
  have t₁ := gap_eq (nth 1 n)
  have t₂ := gap_eq (nth 2 n)
  have t₃ := gap_eq (nth 3 n)
  have t₄ := gap_eq (nth 4 n)
  have t₅ := gap_eq (nth 5 n)
  simp only [nth] at *
  omega

theorem First.jump (p : First n) : nth 6 n+144133=64*n := by
  have := p.six.1.jump; omega

theorem Second.jump (p : Second n) : nth 6 n+396497=64*n := by
  have := p.six.1.jump; omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.After
