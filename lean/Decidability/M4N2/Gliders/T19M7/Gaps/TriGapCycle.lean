import Decidability.M4N2.Gliders.T19M7.Gaps.TriGapUnique

/-!
# Bounded gaps force bounded recursion in M7
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Double.Seven
variable {m n j k a b d r : Nat}
local notation "F" => Double.Seven.B

theorem near_multiple (u : clip k n=r) (v : clip k m=0)
    (lo : n≤m) (hi : m+r<n+2^(k+1)) : n=m ∧ r=0 := by
  have t := Nat.mod_add_div n (2^(k+1))
  have s := Nat.mod_add_div m (2^(k+1))
  unfold clip at u v
  by_cases a : n/2^(k+1)<m/2^(k+1)
  · have := Nat.mul_le_mul_left (2^(k+1)) (show n/2^(k+1)+1≤m/2^(k+1) by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    exfalso; omega
  · have := Nat.mul_le_mul_left (2^(k+1)) (show m/2^(k+1)≤n/2^(k+1) by omega)
    constructor <;> omega

theorem LiveAt.strict (h : LiveAt n) (j) : nth (j+1) n < 2^(j+1)*n := by
  have e : 0<n := (h 0).1
  rw [nth,Nat.pow_succ,Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (nth_range j _)
    (Nat.mul_lt_mul_of_pos_left (Double.Seven.bound e) (Nat.two_pow_pos _))

theorem return_large (h : LiveAt n) (p : Bounded n d)
    (e : clip k (nth (j+1) n)=clip k n) (l : 2^(j+1)*d < 2^(k+1)) :
    gap n < 2 * clip k n := by
  by_cases t : gap n < 2 * clip k n
  · exact t
  have f : F (clip k n) = 0 := by
    have u : ¬0<F (clip k n) := fun c => t ((cut_positive k n).mp c)
    omega
  have a := truncate_nth k n (j+1)
  have b : nth (j+1) (clip k n)=0 := by rw [nth,f,zero_nth]
  rw [b] at a
  have u : clip k (2^(j+1)*(n-clip k n))=0 := by
    rw [clip_split,Nat.mul_left_comm,clip,Nat.mul_mod_right]
  have z := p.grows (j+1)
  have w := Nat.mul_le_mul_left (2^(j+1)) (clip_le k n)
  have g : clip k n ≤ 2^(j+1)*clip k n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [Nat.mul_sub] at a u
  obtain ⟨eq,r⟩ := near_multiple e u (by omega) (by omega)
  rw [r,Nat.mul_zero] at eq
  have := h.strict j
  omega

theorem LiveAt.collision (h : LiveAt n) (m) :
    ∃ i j, i+(j+1)≤2^m ∧ Cong (m+1) (nth i n) (nth (i+(j+1)) n) := by
  let g (i : Nat) := clip m (nth i n)/2
  have b : ∀ i, i≤2^m → g i<2^m := by
    intro i _
    have a := clip_lt m (nth i n)
    rw [Nat.pow_succ] at a
    unfold g; omega
  obtain ⟨i,j,a,l,c⟩ := collide g _ b
  refine ⟨i,j-i-1,by omega,?_⟩
  rw [show i+(j-i-1+1)=j by omega,cong_iff]
  have e : ∀ u, clip m (nth u n)%2=0 := fun u => (clip_bit _ _).trans (h u).2
  have := e i
  have := e j
  unfold g at c
  change clip m (nth i n)=clip m (nth j n)
  omega

theorem repeated_gap {i : Nat} (h : LiveAt n) (p : Bounded n d)
    (l : d < 2^(m+1)) (e : Cong (m+1) (nth i n) (nth (i+(j+1)) n)) (a : i+(j+1)≤k) :
    gap (nth k n) < 2*clip (m+(j+1)) (nth k n) := by
  have w := e.iter (h.tail _) (h.tail _) (p.tail _) (p.tail _) l (k-i)
  rw [← nth_sum,← nth_sum,show i+(k-i)=k by omega,
    show i+(j+1)+(k-i)=k+(j+1) by omega,nth_sum] at w
  have z := w.weaken (j:=m+(j+1)+1) (by omega)
  apply return_large (j:=j) (h.tail _) (p.tail _)
  · exact (cong_iff.mp z).symm
  · rw [show m+(j+1)+1=j+1+(m+1) by omega,Nat.pow_add 2 (j+1) (m+1)]
    exact Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos _)

theorem Bounded.safe (p : Bounded n d) (h : LiveAt n)
    (l : d < 2^(m+1)) (v : n < 2^k) : Safe (max k m + 2^m) n := by
  obtain ⟨i,j,t,e⟩ := h.collision m
  have s : Safe (m+(j+1)) (nth (i+(j+1)) n) := by
    apply from_gap (h.tail _)
    intro a
    rw [← nth_sum]
    exact repeated_gap h p l e (by omega)
  exact s.before h v (by omega) (by omega)

theorem bounded_iff (n : Nat) :
    (∃ m, Safe m n) ↔ LiveAt n ∧ ∃ d, Bounded n d := by
  constructor
  · rintro ⟨m,s⟩
    exact ⟨s.live,_,s.bounded⟩
  · rintro ⟨h,d,p⟩
    exact ⟨_,p.safe h (m:=d) (k:=n)
      (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
      Nat.lt_two_pow_self⟩

def GapPeriod (n i q : Nat) :=
  ∀ t, gap (nth (i+t) n)=gap (nth (i+q+t) n)

def Eventually (n : Nat) := ∃ i j, GapPeriod n i (j+1)

theorem Bounded.periodic (p : Bounded n d) (h : LiveAt n) (l : d < 2^(m+1)) :
    ∃ i j, i+(j+1)≤2^m ∧ GapPeriod n i (j+1) := by
  obtain ⟨i,j,t,e⟩ := h.collision m
  refine ⟨_,_,t,fun z => ?_⟩
  have a := pair_gap e (h.tail _) (h.tail _) (p.tail _) (p.tail _) l z
  rwa [← nth_sum,← nth_sum] at a

theorem finite_gap (n t) : ∃ d, ∀ i, i<t → gap (nth i n)≤d := by
  induction t with
  | zero => exact ⟨0,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ t ih =>
    obtain ⟨d,h⟩ := ih
    refine ⟨max d (gap (nth t n)),fun i a => ?_⟩
    by_cases q : i=t
    · rw [q]; omega
    · have := h i (by omega); omega

theorem Eventually.bounded (p : Eventually n) : ∃ d, Bounded n d := by
  obtain ⟨i,j,p⟩ := p
  obtain ⟨d,h⟩ := finite_gap n (i+(j+1))
  refine ⟨d,fun t => ?_⟩
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases a : t<i+(j+1)
    · exact h t a
    · have u := p (t-(i+(j+1)))
      rw [show i+(j+1)+(t-(i+(j+1)))=t by omega] at u
      rw [← u]
      exact ih _ (by omega)

theorem periodic_iff (n : Nat) :
    (∃ m, Safe m n) ↔ LiveAt n ∧ Eventually n := by
  rw [bounded_iff]
  constructor
  · rintro ⟨h,d,p⟩
    obtain ⟨i,j,_,g⟩ := p.periodic h (m:=d)
      (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))
    exact ⟨h,i,j,g⟩
  · exact fun g => ⟨g.1,g.2.bounded⟩

def Renewal (n : Nat) := ∃ i j m,
  EvenFor i n ∧ 0<clip m (nth i n) ∧
  EvenFor (j+1) (clip m (nth i n)) ∧
  clip m (nth (j+1) (clip m (nth i n)))=clip m (nth i n)

theorem restore (p : EvenFor j n) (h : LiveAt (nth j n)) : LiveAt n := by
  intro i
  by_cases a : i<j
  · refine ⟨?_,p i a⟩
    by_cases q : nth i n=0
    · have u : 0<nth j n := (h 0).1
      rw [show j=i+(j-i) by omega,nth_sum,q,zero_nth] at u; contradiction
    · omega
  · have := h (i-j)
    rwa [← nth_sum,show j+(i-j)=i by omega] at this

theorem renewal_iff (n : Nat) : (∃ m, Safe m n) ↔ Renewal n := by
  constructor
  · rintro ⟨m,s⟩
    obtain ⟨i,j,_,g⟩ := s.period
    have a := s.tail i
    rw [a.project] at g
    rw [s.project] at g a
    exact ⟨i,j,m,fun t _ => (s.live t).2,a.positive,fun t _ => (a.live t).2,g⟩
  · rintro ⟨i,j,m,e,p,q,g⟩
    have v := Safe.extend (safe_low p (clip_lt _ _) q g)
    have l := restore e v.live
    exact ⟨max (n+i) (m+(j+1)),v.before l (k:=n) Nat.lt_two_pow_self (by omega) (by omega)⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
