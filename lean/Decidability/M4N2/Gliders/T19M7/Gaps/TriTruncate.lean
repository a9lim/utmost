import Decidability.M4N2.Gliders.T19M7.Gaps.TriClipCheck

/-!
# An exact truncation identity for M7

Dropping the top set bit of an input drops twice its value from
the answer. The subtraction saturates at zero.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

local notation "F" => Double.Seven.B

theorem top (l : n < 2^k) : F n = F (n + 2^k) - 2 * 2^k := by
  have a := mirror (n:=2^k-n) (m:=n) (k:=k) (by omega) (by omega)
  have b := mirror (n:=2^k-n) (m:=n+2^k) (k:=k+1)
    (by rw [Nat.pow_succ]; omega) (by omega)
  rw [Nat.pow_succ] at b
  by_cases h : 0<F n
  · have t := b.1 _ (a.2 h) (by omega)
    have u := Double.Seven.bound (show 0<n by
      by_cases p : n=0
      · rw [p,Double.Seven.zero] at h; contradiction
      · omega)
    omega
  by_cases h' : 2*2^k < F (n+2^k)
  · have := a.1 _ (b.2 (by omega)) (by omega)
    have := Double.Seven.bound (show 0<n+2^k by omega)
    omega
  omega

theorem truncate_at (l : n < 2^(m+1+k)) :
    F (clip m n)=F n - 2*(n-clip m n) := by
  induction k generalizing n with
  | zero => rw [Nat.add_zero] at l; rw [clip_id l]; omega
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.pow_succ] at l
    by_cases h : n<2^(m+1+k)
    · exact ih h
    let r := n-2^(m+1+k)
    have u : r < 2^(m+1+k) := by unfold r; omega
    have d : r+2^(m+1+k)=n := by unfold r; omega
    have g := top u
    rw [d] at g
    have e : clip m n=clip m r := by
      rw [← d,← clip_smaller (show m≤m+k by omega) (r+2^(m+1+k))]
      unfold clip
      rw [show m+k+1=m+1+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt u]
    have z := ih u
    have t : clip m r≤r := Nat.mod_le _ _
    rw [e]; omega

theorem truncate (m n) : F (clip m n)=F n-2*(n-clip m n) := by
  exact truncate_at (k:=n) (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))

theorem range (n : Nat) : F n ≤ 2*n := by
  cases n with
  | zero => rw [Double.Seven.zero]; omega
  | succ n => exact Nat.le_of_lt (Double.Seven.bound (Nat.succ_pos _))

theorem nth_range (j n) : nth j n ≤ 2^j*n := by
  induction j generalizing n with
  | zero => rw [nth,Nat.pow_zero,Nat.one_mul]; omega
  | succ j ih =>
    rw [nth,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (range _))

theorem clip_le (m n) : clip m n ≤ n := Nat.mod_le _ _

theorem clip_split (m n) : n-clip m n=2^(m+1)*(n/2^(m+1)) := by
  have t := Nat.mod_add_div n (2^(m+1))
  unfold clip; omega

theorem clip_next (h : 0 < F (clip m n)) :
    clip (m+1) (F n) = F (clip m n) ∧ F n - F (clip m n)=2*(n-clip m n) := by
  have t := truncate m n
  have f : F n=F (clip m n)+2*(n-clip m n) := by omega
  refine ⟨?_,by omega⟩
  have b : F (clip m n) < 2^(m+1+1) := by
    have := range (clip m n)
    have := clip_lt m n
    rw [Nat.pow_succ]; omega
  rw [f,clip_split,Nat.mul_left_comm 2,← Nat.mul_assoc,← Nat.pow_succ]
  unfold clip at b ⊢
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]

theorem truncate_nth (m n j : Nat) :
    nth j (clip m n) = nth j n - 2^j*(n-clip m n) := by
  induction j generalizing m n with
  | zero =>
    have := clip_le m n
    rw [nth,nth,Nat.pow_zero,Nat.one_mul]; omega
  | succ j ih =>
    rw [nth,nth,Nat.pow_succ,Nat.mul_assoc]
    by_cases h : 0 < F (clip m n)
    · obtain ⟨a,b⟩ := clip_next h
      rw [← a,ih,a,b]
    · have t := truncate m n
      have u := Nat.mul_le_mul_left (2^j) (show F n ≤ 2*(n-clip m n) by omega)
      have := nth_range j (F n)
      rw [show F (clip m n)=0 by omega,zero_nth]
      omega

theorem produced (p : 0 < F (clip m n)) :
    clip m (F n) = clip m (F (clip m n)) := by
  rw [← (clip_next p).1,clip_smaller (by omega)]

def gap (n : Nat) := 2*n - F n
def Bounded (n d : Nat) := ∀ j, gap (nth j n) ≤ d

theorem gap_eq (n : Nat) : F n + gap n=2*n := Nat.add_sub_of_le (range n)
theorem gap_pos (p : 0<n) : 0<gap n := Nat.sub_pos_of_lt (Double.Seven.bound p)

theorem cut_gap (m n) : gap (clip m n) = min (gap n) (2*clip m n) := by
  have := clip_le m n
  unfold gap
  rw [truncate]; omega

theorem cut_positive (m n) : 0 < F (clip m n) ↔ gap n < 2 * clip m n := by
  have := clip_le m n
  have := range n
  unfold gap
  rw [truncate]; constructor <;> omega

theorem Safe.enough (h : Safe m n) (j) : gap (nth j n)<2*clip m (nth j n) := by
  apply (cut_positive _ _).mp
  exact clip_pos ((h.on_orbit j) 1).1

theorem Safe.bounded (h : Safe m n) : Bounded n (2^(m+2)) := by
  intro j
  have := h.enough j
  have := clip_lt m (nth j n)
  rw [Nat.pow_succ]; omega

theorem from_gap (h : LiveAt n) (l : ∀ j, gap (nth j n)<2*clip m (nth j n)) : Safe m n := by
  have g : ∀ j, atBit m j n=clip m (nth j n) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [atBit,ih,← produced ((cut_positive _ _).mpr (l j)),nth_sum,nth,nth]
  intro j
  rw [g,clip_bit]
  exact ⟨by have := l j; omega,(h j).2⟩

theorem safe_gaps (m n) :
    Safe m n ↔ LiveAt n ∧ ∀ j, gap (nth j n)<2*clip m (nth j n) :=
  ⟨fun h => ⟨h.live,h.enough⟩,fun p => from_gap p.1 p.2⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
