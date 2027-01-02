import Decidability.M4N2.Gliders.T19M7.Windows.TriBandAll

/-!
# At most one infinite positive bounded profile per residue

There are three possible suffix types. For a fixed low part, all
types that actually work have the same gaps. The two high types
suffice to exhibit every profile on either A or B.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window

open Double Double.Seven Lap
variable {m n j k a b d r s p q z h i l t u : Nat}
local notation "F" => Double.Seven.B
local notation "G" => Lap.gap

variable {f : Nat → Nat}

def ProfileB (m d : Nat) (f : Nat → Nat) :=
  ∀ i, 0<nth i m ∧ f i=G (nth i m) ∧ f i≤d

def ProfileA (n d : Nat) (f : Nat → Nat) :=
  ∃ x, Tracks x n d ∧ ∀ i, f i+2*x i=x (i+1)

theorem ProfileB.bounded (v : ProfileB m d f) : Bounded m d :=
  fun i => by rw [←(v i).2.1]; exact (v i).2.2

theorem ProfileB.high (l : 2^k≤m) (g : d<2^k) (v : Bounded m d) (i) :
    2^k≤nth i m := by
  induction i with
  | zero => exact l
  | succ i ih =>
    rw [nth_sum,nth,nth]
    have := gap_eq (nth i m)
    have := v i
    omega

theorem ProfileB.copy (v : ProfileB m d f) (g : d<2^(k+1)) (h : Same (k+1) m n) :
    ProfileB n d f := by
  intro i
  obtain ⟨a,b⟩ := h.all g v.bounded i
  have t := (v i).1
  exact ⟨Nat.pos_of_ne_zero (fun r => (Nat.ne_of_gt t) (a.stats.1.mpr r)),
    (v i).2.1.trans b,(v i).2.2⟩

theorem ProfileB.positive (p : ProfileB n d f) (i) : 0<F (nth i n) := by
  have t := (p (i+1)).1; rwa [nth_sum,nth,nth] at t

theorem ProfileB.unique {z : Nat → Nat}
    (c : Cong k m n) (p : ProfileB m d f) (v : ProfileB n d z) (g : d<2^k) :
    f=z := by
  have l : ∀ i, Cong k (nth i m) (nth i n) → G (nth i m)=G (nth i n) :=
    fun i a => gap_unique a (p.positive i) (v.positive i)
      (Nat.lt_of_le_of_lt (p.bounded i) g) (Nat.lt_of_le_of_lt (v.bounded i) g)
  funext i
  rw [(p i).2.1,(v i).2.1]
  apply l
  induction i with
  | zero => exact c
  | succ i ih =>
    rw [nth_sum,nth_sum,nth,nth,nth,nth]
    exact (ih.lift (l i ih)).weaken (by omega)

theorem profiles (p : 0<n) (g : d<2^(k+1)) (l : 2^(k+1)≤m) (a : Matching (k+1) n m) :
    ProfileA n d f ↔ ProfileB m d f := by
  constructor
  · rintro ⟨x,h,q⟩
    have t := h.bounded p a g
    intro i
    have w := q i
    rw [(h.transfer p a g (i+1)).2.2,lift,(h.transfer p a g i).2.2] at w
    have := ProfileB.high l g t i
    have := Nat.two_pow_pos (k+1)
    have := t i
    exact ⟨by omega,by omega,by omega⟩
  · intro v
    exact ⟨_,a.tracks p g v.bounded,fun i => by rw [lift,(v i).2.1,Nat.add_comm]⟩

theorem small_profile (g : d<2^(k+1)) (p : ProfileB n d f) :
    ∃ m, 2^(k+1)≤m ∧ m<3*2^(k+1) ∧ Cong (k+1) n m ∧ ProfileB m d f := by
  by_cases a : n<2^(k+1)
  · let m := n+2^(k+1)
    have t : clip k m=n := by unfold clip m; rw [Nat.add_mod_right,Nat.mod_eq_of_lt a]
    refine ⟨m,by unfold m; omega,by unfold m; omega,cong_iff.mpr ?_,?_⟩
    · rw [Nat.mod_eq_of_lt a]; exact t.symm
    have w : ∀ i, nth i m=nth i n + 2^i*2^(k+1) := by
      intro i
      have q := truncate_nth k m i
      rw [t,show m-n=2^(k+1) by unfold m; omega] at q
      have := (p i).1
      omega
    intro i
    have b := gap_eq (nth i m)
    have h := w (i+1)
    rw [nth_sum,nth,nth,nth_sum,nth,nth,Nat.pow_succ',Nat.mul_assoc] at h
    have := gap_eq (nth i n)
    have := w i
    have := (p i).1
    exact ⟨by omega,(p i).2.1.trans (by omega),(p i).2.2⟩
  have v : 2^(k+1)≤key (k+1) n := by
    have z := Nat.mod_add_div n (2^(k+1))
    have h := Nat.mod_lt n (Nat.two_pow_pos (k+1))
    have y : tail (n/2^(k+1))≠0 := by
      intro e
      rw [(tail_zero _).mp e,Nat.mul_zero] at z
      omega
    have := Nat.le_mul_of_pos_right (2^(k+1)) (Nat.pos_of_ne_zero y)
    unfold key; omega
  exact ⟨_,v,key_range _ _,cong_iff.mpr (by rw [key,Nat.add_mul_mod_self_left,
    Nat.mod_mod]),p.copy g (same_key _ _)⟩

theorem representative (l : 2^k≤m) (a : m<3*2^k) :
    ∃ n, 0<n ∧ n≤2*2^k ∧ Matching k n m := by
  by_cases b : m<2*2^k
  · have e : 2*2^k-m+m=2^(k+1) := by rw [Nat.pow_succ]; omega
    exact ⟨_,by omega,by omega,paired (by omega) e l⟩
  have e : 4*2^k-m+m=2^(k+2) := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  exact ⟨_,by omega,by omega,paired (by omega) e l⟩

theorem shared (g : d<2^(k+1)) :
    (∃ n, 0<n ∧ ProfileA n d f) ↔ (∃ m, ProfileB m d f) := by
  constructor
  · rintro ⟨n,p,h⟩
    exact ⟨_,(profiles p g (mate_range _ _).1 (match_mate _ p)).mp h⟩
  · rintro ⟨m,h⟩
    obtain ⟨r,l,a,_,v⟩ := small_profile g h
    obtain ⟨n,p,_,w⟩ := representative l a
    exact ⟨n,p,(profiles p g l w).mpr v⟩

theorem basis (g : d<2^(k+1)) :
    (∃ m, ProfileB m d f) ↔ (∃ n, 0<n ∧ n≤2*2^(k+1) ∧ ProfileA n d f) := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨r,l,a,_,v⟩ := small_profile g h
    obtain ⟨n,p,b,w⟩ := representative l a
    exact ⟨n,p,b,(profiles p g l w).mpr v⟩
  · rintro ⟨n,p,_,v⟩
    exact (shared g).mp ⟨n,p,v⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Window
