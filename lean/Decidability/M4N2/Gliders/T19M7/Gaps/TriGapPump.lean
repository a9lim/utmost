import Decidability.M4N2.Gliders.T19M7.Gaps.TriGapCycle

/-!
# Certifying an M7 gap period from two points of a finite run
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Double.Seven
variable {m n j k a b d r : Nat}
local notation "F" => Double.Seven.B

theorem positive_before (h : 0<nth j n) (l : k≤j) : 0<nth k n := by
  by_cases a : nth k n=0
  · rw [show j=k+(j-k) by omega,nth_sum,a,zero_nth] at h; contradiction
  · omega

theorem truncate_even (a : EvenFor j n) (p : 0<nth j (clip m n)) :
    EvenFor j (clip m n) := by
  intro i l
  have t := positive_before p (Nat.le_of_lt l)
  have f := a i l
  rw [truncate_nth] at t ⊢
  have g := clip_split m n
  rw [Nat.pow_succ,Nat.mul_right_comm] at g
  rw [g,← Nat.mul_assoc] at t ⊢
  omega

theorem truncate_live (h : LiveAt (clip m n)) (j : Nat) :
    nth j n = nth j (clip m n) + 2^j*(n-clip m n) := by
  have := (h j).1
  rw [truncate_nth] at this ⊢
  omega

theorem gap_at_prefix (h : LiveAt (clip m n)) (j : Nat) :
    gap (nth j n)=gap (nth j (clip m n)) := by
  have t := truncate_live h j
  have b := truncate_live h (j+1)
  rw [nth_sum,nth,nth,nth_sum,nth,nth,Nat.pow_succ,Nat.mul_comm (2^j) 2,
    Nat.mul_assoc] at b
  have := gap_eq (nth j n)
  have := gap_eq (nth j (clip m n))
  omega

theorem pump_bound (p : 0<n) (e : clip m (nth (j+1) n)=clip m n)
    (l : 2^(j+1)*n < nth (j+1) n + 2^(m+1)) :
    0<nth (j+1) (clip m n) := by
  by_cases t : 0<nth (j+1) (clip m n)
  · exact t
  rw [truncate_nth] at t
  have u : clip m (2^(j+1)*(n-clip m n))=0 := by
    rw [clip_split,Nat.mul_left_comm,clip,Nat.mul_mod_right]
  have w := Nat.mul_le_mul_left (2^(j+1)) (clip_le m n)
  have g : clip m n ≤ 2^(j+1)*clip m n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [Nat.mul_sub] at t u
  obtain ⟨eq,r⟩ := near_multiple e u (by omega) (by omega)
  rw [r,Nat.mul_zero] at eq
  have f : nth (j+1) n < 2^(j+1)*n := by
    rw [nth,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (nth_range j _)
      (Nat.mul_lt_mul_of_pos_left (Double.Seven.bound p) (Nat.two_pow_pos _))
  omega

theorem pump_certificate (p : 0<n) (a : EvenFor (j+1) n)
    (e : clip m (nth (j+1) n)=clip m n)
    (l : 2^(j+1)*n < nth (j+1) n + 2^(m+1)) :
    LiveAt n ∧ GapPeriod n 0 (j+1) := by
  have b := pump_bound p e l
  have r : 0<clip m n := positive_before b (Nat.zero_le _)
  have z : clip m (nth (j+1) (clip m n))=clip m n := by
    have d := truncate_nth m n (j+1)
    have t : nth (j+1) n =
        nth (j+1) (clip m n) + 2^(j+1)*(n-clip m n) := by omega
    rw [t,clip_split,Nat.mul_left_comm,clip,Nat.add_mul_mod_self_left] at e
    exact e
  have h := (safe_low r (clip_lt _ _) (truncate_even a b) z).live
  have g : LiveAt (clip m (nth (j+1) n)) := by rwa [e]
  refine ⟨h.extend,fun i => ?_⟩
  rw [Nat.zero_add,Nat.zero_add,nth_sum,gap_at_prefix h,gap_at_prefix g,e]

structure GoodBlock (n d k : Nat) : Prop where
  positive : 0<nth k n
  even : EvenFor k n
  bound : ∀ i, i<k → gap (nth i n) ≤ d

theorem GoodBlock.sub (p : GoodBlock n d k) (l : a+b≤k) : GoodBlock (nth a n) d b := by
  refine ⟨?_,fun i h => ?_,fun i h => ?_⟩
  · rw [← nth_sum]; exact positive_before p.positive l
  · rw [← nth_sum]; exact p.even _ (by omega)
  · rw [← nth_sum]; exact p.bound _ (by omega)

theorem GoodBlock.grows (p : GoodBlock n d k) : 2^k*n+d ≤ nth k n+2^k*d := by
  induction k generalizing n with
  | zero => rw [nth,Nat.pow_zero,Nat.one_mul,Nat.one_mul]; omega
  | succ k ih =>
    have u : gap n≤d := p.bound 0 (Nat.succ_pos _)
    have t : 2*n ≤ F n + d := by have := gap_eq n; omega
    have b := Nat.mul_le_mul_left (2^k) t
    rw [Nat.mul_add] at b
    have g : 2^k*F n+d ≤ nth k (F n) + 2^k*d :=
      ih (p.sub (a:=1) (b:=k) (by omega))
    rw [nth,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm (2^k) 2 d]
    omega

theorem GoodBlock.pair (p : GoodBlock n d k) (h : GoodBlock a d k)
    (e : Cong m n a) (l : d<2^m) : Cong (m+k) (nth k n) (nth k a) := by
  induction k generalizing n a m with
  | zero => exact e
  | succ k ih =>
    have b := positive_before p.positive (show 1≤k+1 by omega)
    have c := positive_before h.positive (show 1≤k+1 by omega)
    have g := gap_unique e b c
      (Nat.lt_of_le_of_lt (p.bound 0 (Nat.succ_pos _)) l)
      (Nat.lt_of_le_of_lt (h.bound 0 (Nat.succ_pos _)) l)
    rw [show m+(k+1)=m+1+k by omega,nth,nth]
    exact ih (p.sub (a:=1) (b:=k) (by omega)) (h.sub (a:=1) (b:=k) (by omega)) (e.lift g)
      (by rw [Nat.pow_succ]; omega)

theorem GoodBlock.pump (p : GoodBlock n d (j+1))
    (h : GoodBlock (nth (j+1) n) d (j+1))
    (e : Cong m n (nth (j+1) n)) (l : d<2^m) :
    LiveAt n ∧ GapPeriod n (j+1) (j+1) := by
  have t := (cong_iff.mp (p.pair h e l)).symm
  rw [show m+(j+1)=j+m+1 by omega] at t
  have u := h.grows
  have f := Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos (j+1))
  have b : 2^(j+1)*nth (j+1) n < nth (j+1) (nth (j+1) n) + 2^(j+m+1) := by
    rw [show j+m+1=j+1+m by omega,Nat.pow_add 2 (j+1) m]; omega
  obtain ⟨g,y⟩ := pump_certificate p.positive h.even (m:=j+m) t b
  refine ⟨restore p.even g,fun i => ?_⟩
  have a := y i
  rw [Nat.zero_add,Nat.zero_add,← nth_sum,← nth_sum,← Nat.add_assoc] at a
  exact a

theorem GoodBlock.collide (p : GoodBlock n d (2^(m+1))) :
    ∃ i j, i+(j+1)≤2^m ∧ Cong (m+1) (nth i n) (nth (i+(j+1)) n) := by
  let g (i : Nat) := clip m (nth i n)/2
  have b : ∀ i, i≤2^m → g i<2^m := by
    intro i _
    have a := clip_lt m (nth i n)
    rw [Nat.pow_succ] at a
    unfold g; omega
  obtain ⟨i,j,a,l,c⟩ := Lap.collide g _ b
  refine ⟨i,j-i-1,by omega,?_⟩
  rw [show i+(j-i-1+1)=j by omega,cong_iff]
  have e : ∀ u, u≤2^m → clip m (nth u n)%2=0 := by
    intro u v
    rw [clip_bit]
    exact p.even _ (by have := Nat.two_pow_pos m; rw [Nat.pow_succ]; omega)
  have := e i (by omega)
  have := e j l
  unfold g at c
  change clip m (nth i n)=clip m (nth j n)
  omega

theorem GoodBlock.long (p : GoodBlock n d (2^(m+1))) (l : d<2^(m+1)) :
    LiveAt n ∧ Bounded n d := by
  obtain ⟨i,j,a,t⟩ := p.collide
  have u : i+(j+1)+(j+1)≤2^(m+1) := by rw [Nat.pow_succ]; omega
  have b := p.sub (a:=i) (b:=j+1) (by omega)
  have c := p.sub u
  rw [nth_sum] at c t
  obtain ⟨g,f⟩ := b.pump c t l
  refine ⟨restore (fun y z => p.even y (by omega)) g,fun k => ?_⟩
  induction k using Nat.strongRecOn with
  | _ k ih =>
    by_cases v : k<i+(j+1)+(j+1)
    · exact p.bound _ (by omega)
    have r := f (k-(i+(j+1)+(j+1)))
    rw [← nth_sum,← nth_sum,show i+(j+1+(j+1)+(k-(i+(j+1)+(j+1))))=k by omega] at r
    rw [← r]
    exact ih _ (by omega)

theorem block_iff (l : d<2^(m+1)) (n) :
    GoodBlock n d (2^(m+1)) ↔ LiveAt n ∧ Bounded n d :=
  ⟨fun p => p.long l,fun h => ⟨(h.1 _).1,fun j _ => (h.1 j).2,fun j _ => h.2 j⟩⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
