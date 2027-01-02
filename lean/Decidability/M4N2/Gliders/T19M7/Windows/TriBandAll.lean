import Decidability.M4N2.Gliders.T19M7.Windows.TriBandMirror

/-!
# Testing a prescribed gap bound for the partial recursion A

A stop, a missing answer or a gap above the bound all fail the test.
All steps of a successful run are genuine numerical A evaluations.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

variable {x : Nat → Nat}

def Tracks (x : Nat → Nat) (n d : Nat) :=
  x 0=n ∧ ∀ i, Gives (x i) (x (i+1)) ∧ x (i+1)≤2*x i+d

def SmallA (n d : Nat) := ∃ x, Tracks x n d

def lift (m n : Nat) : Nat → Nat
 | 0 => n
 | i+1 => 2*lift m n i+G (nth i m)

theorem Matching.lift (p : 0<n) (v : Matching (k+1) n m)
    (l : d<2^(k+1)) (h : Bounded m d) (i) :
    0<Window.lift m n i ∧ Matching (k+1) (Window.lift m n i) (nth i m) := by
  induction i with
  | zero => exact ⟨p,v⟩
  | succ i ih =>
    rw [nth_sum,nth,nth,Window.lift]
    exact ⟨by omega,ih.2.next ih.1 (Nat.lt_of_le_of_lt (h _) l)⟩

theorem Matching.tracks (p : 0<n) (v : Matching (k+1) n m)
    (l : d<2^(k+1)) (h : Bounded m d) : Tracks (Window.lift m n) n d := by
  refine ⟨rfl,fun i => ?_⟩
  obtain ⟨a,b⟩ := v.lift p l h i
  rw [Window.lift]
  exact ⟨(b.step a (Nat.lt_of_le_of_lt (h i) l)).mpr rfl,Nat.add_le_add_left (h _) _⟩

theorem Tracks.transfer (p : 0<n) (v : Matching (k+1) n m)
    (l : d<2^(k+1)) (h : Tracks x n d) (i) :
    0<x i ∧ Matching (k+1) (x i) (nth i m) ∧ x i=lift m n i := by
  induction i with
  | zero => rw [h.1]; exact ⟨p,v,rfl⟩
  | succ i ih =>
    obtain ⟨p₁,v₁,e⟩ := ih
    obtain ⟨q,a⟩ := h.2 i
    have := Double.grows q
    have t : G (nth i m)=x (i+1)-2*x i :=
      (v₁.step p₁ (by omega)).mp (by rwa [Nat.add_sub_of_le (Nat.le_of_lt this)])
    have r := v₁.next p₁ (by omega)
    rw [show 2*x i+G (nth i m)=x (i+1) by omega] at r
    rw [nth_sum,nth,nth,lift]
    exact ⟨by omega,r,by omega⟩

theorem Tracks.bounded (p : 0<n) (v : Matching (k+1) n m)
    (l : d<2^(k+1)) (h : Tracks x n d) : Bounded m d := by
  intro i
  have b := (h.transfer p v l (i+1)).2.2
  rw [lift,←(h.transfer p v l i).2.2] at b
  have := (h.2 i).2
  omega

theorem Matching.small (p : 0<n) (v : Matching (k+1) n m)
    (l : d<2^(k+1)) : SmallA n d ↔ Bounded m d :=
  ⟨fun ⟨_,h⟩ => h.bounded p v l,fun h => ⟨_,v.tracks p l h⟩⟩

theorem match_mate (k) (p : 0<n) : Matching k n (mate k n) := (mate_fixed k p).symm

theorem A_iff (p : 0<n) (l : d<2^(k+1)) :
    SmallA n d ↔ ∀ i, i<2^(k+1)+27 → G (nth i (mate (k+1) n))≤d :=
  ((match_mate _ p).small p l).trans (After.finite_test l)

theorem Tracks.periodic (p : 0<n) (h : Tracks x n d) :
    ∃ i j, i+(j+1)≤2^(d+1)+27 ∧ ∀ t,
      x (i+t+1)-2*x (i+t)=x (i+(j+1)+t+1)-2*x (i+(j+1)+t) := by
  have v := match_mate (d+1) p
  have l := Double.Seven.power_bound d
  have b := h.bounded p v l
  obtain ⟨i,j,a,r⟩ := After.finite_period l (fun i _ => b i)
  have f : ∀ i, x (i+1)-2*x i=G (nth i (mate (d+1) n)) := by
    intro i
    rw [(h.transfer p v l (i+1)).2.2,lift,(h.transfer p v l i).2.2]
    omega
  exact ⟨i,j,by omega,fun t => by rw [f,f,r]⟩

def good (k m d : Nat) :=
  (List.range (2^(k+1)+27)).all fun i => decide (G (nth i m)≤d)

def checkA (k n d : Nat) := good k (mate (k+1) n) d
def checkB (k n d : Nat) := good k (key (k+1) n) d

theorem checkA_iff (p : 0<n) (l : d<2^(k+1)) :
    checkA k n d=true ↔ SmallA n d := by
  rw [A_iff p l]
  simp [checkA,good]

theorem checkB_iff (l : d<2^(k+1)) :
    checkB k n d=true ↔ Bounded n d := by
  rw [Window.bounded_iff l]
  simp [checkB,good]

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window
