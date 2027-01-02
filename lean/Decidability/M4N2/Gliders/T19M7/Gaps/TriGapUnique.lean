import Decidability.M4N2.Gliders.T19M7.Gaps.TriGap

/-!
# Small gaps are unique at fixed low bits

Within the positive returns on a residue class mod 2^k,
at most one gap is below 2^k.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap

open Double Double.Seven
variable {m n j k a b d : Nat}
local notation "F" => Double.Seven.B

theorem gap_odd (n) : gap (2*n+1)=2*gap n+2 := by
  have t := gap_eq (2*n+1)
  have := gap_eq n
  rw [Double.Seven.odd] at t
  omega

theorem gap_base (d : E n) : gap (2*n)=1 := by
  have t := gap_eq (2*n)
  rw [Double.Seven.base d] at t
  have := d.pos
  omega

theorem gap_four (d : E n) : gap (4*n)=4*gap n + 2*gap (F n) := by
  have t := gap_eq (4*n)
  rw [Double.Seven.nested d] at t
  have := gap_eq n
  have := gap_eq (F n)
  omega

def Cong (k n m : Nat) := ∃ a b, n+2^k*a=m+2^k*b

theorem cong_iff : Cong k n m ↔ n%2^k=m%2^k := by
  constructor
  · rintro ⟨a,b,t⟩
    have e := congrArg (· % 2^k) t
    rwa [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at e
  · intro h
    refine ⟨m/2^k,n/2^k,?_⟩
    have := Nat.mod_add_div n (2^k)
    have := Nat.mod_add_div m (2^k)
    omega

theorem Cong.symm (p : Cong k n m) : Cong k m n := by
  obtain ⟨a,b,t⟩ := p
  exact ⟨b,a,t.symm⟩

theorem Cong.lift (p : Cong k n m) (h : gap n=gap m) : Cong (k+1) (F n) (F m) := by
  obtain ⟨a,b,t⟩ := p
  have := gap_eq n
  have := gap_eq m
  exact ⟨a,b,by rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2 a,
    Nat.mul_right_comm (2^k) 2 b]; omega⟩

theorem Cong.parity (p : Cong (k+1) n m) : n%2=m%2 := by
  obtain ⟨a,b,t⟩ := p
  rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2 a,Nat.mul_right_comm (2^k) 2 b] at t
  omega

theorem Cong.half (p : Cong (k+1) (2*n+1) (2*m+1)) : Cong k n m := by
  obtain ⟨a,b,t⟩ := p
  rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2 a,Nat.mul_right_comm (2^k) 2 b] at t
  exact ⟨a,b,by omega⟩

theorem Cong.quarter (p : Cong (k+2) (4*n) (4*m)) : Cong k n m := by
  obtain ⟨a,b,t⟩ := p
  rw [Nat.pow_add,show 2^2=4 by decide,Nat.mul_right_comm (2^k) 4 a,
    Nat.mul_right_comm (2^k) 4 b] at t
  exact ⟨a,b,by omega⟩

theorem separate (p : E n) (q : E m) (h : Cong k n (2*m)) : 2^k ≤ gap n := by
  induction k using Nat.strongRecOn generalizing n m with
  | _ k ih =>
    match k with
    | 0 => exact gap_pos p.pos
    | 1 =>
      have := h.parity
      rcases p.split with ⟨_,rfl⟩|⟨j,rfl,u⟩
      · omega
      rw [gap_four u]; have := gap_pos u.pos; omega
    | k+2 =>
      have := h.parity
      rcases p.split with ⟨_,rfl⟩|⟨j,rfl,u⟩
      · omega
      rw [gap_four u]
      rcases q.split with ⟨_,rfl⟩|⟨i,rfl,v⟩
      · obtain ⟨a,b,t⟩ := h
        rw [Nat.pow_add,show 2^2=4 by decide,Nat.mul_right_comm (2^k) 4 a,
          Nat.mul_right_comm (2^k) 4 b] at t
        omega
      · rw [show 2*(4*i)=4*(2*i) by omega] at h
        have := ih k (by omega) u v h.quarter
        rw [Nat.pow_add]; omega

theorem positive_input (h : 0<F n) : 0<n := by
  have := range n; omega

theorem positive_pair (e : E n) (h : 0<F (4*n)) :
    0<F n ∧ 0<F (F n) := by
  rw [Double.Seven.nested e] at h
  have a : 0 < F (F n) := by omega
  exact ⟨positive_input a,a⟩

theorem gap_unique (p : Cong k n m) (a : 0<F n) (b : 0<F m)
    (u : gap n<2^k) (v : gap m<2^k) : gap n=gap m := by
  induction k using Nat.strongRecOn generalizing n m with
  | _ k ih =>
    have e := positive_input a
    have d := positive_input b
    cases k with
    | zero => have := gap_pos e; omega
    | succ k =>
      have t := p.parity
      rcases E.full e with r|⟨x,rfl,r⟩ <;> rcases E.full d with s|⟨y,rfl,s⟩
      · rcases r.split with ⟨x,rfl⟩|⟨x,rfl,f⟩ <;> rcases s.split with ⟨y,rfl⟩|⟨y,rfl,g⟩
        · rw [gap_odd,gap_odd]
          rw [Double.Seven.odd] at a b
          rw [gap_odd,Nat.pow_succ] at u v
          rw [ih k (by omega) p.half (by omega) (by omega) (by omega) (by omega)]
        · omega
        · omega
        · rw [gap_four f,gap_four g]
          rw [gap_four f] at u
          rw [gap_four g] at v
          cases k with
          | zero =>
            have := gap_pos f.pos; omega
          | succ l =>
            rw [Nat.pow_succ,Nat.pow_succ] at u v
            obtain ⟨c,z⟩ := positive_pair f a
            obtain ⟨d,w⟩ := positive_pair g b
            have g₁ := ih l (by omega) p.quarter c d (by omega) (by omega)
            have g₂ := ih (l+1) (by omega) (p.quarter.lift g₁) z w
              (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega)
            rw [g₁,g₂]
      · have := separate r s p; omega
      · have := separate s r p.symm; omega
      · rw [gap_base r,gap_base s]

theorem LiveAt.tail (h : LiveAt n) (i) : LiveAt (nth i n) := by
  intro t
  rw [← nth_sum]; exact h _

theorem Bounded.tail (h : Bounded n d) (i) : Bounded (nth i n) d := by
  intro t
  rw [← nth_sum]; exact h _

theorem LiveAt.next (h : LiveAt n) : 0<F n := (h 1).1

theorem Bounded.grows (h : Bounded n d) (i) :
    2^i*n+d ≤ nth i n + 2^i*d := by
  induction i generalizing n with
  | zero => rw [nth,Nat.pow_zero,Nat.one_mul,Nat.one_mul]; omega
  | succ i ih =>
    have u := h 0
    rw [nth] at u
    have t : 2*n ≤ F n + d := by have := gap_eq n; omega
    have b := Nat.mul_le_mul_left (2^i) t
    rw [Nat.mul_add] at b
    have g : 2^i*F n+d ≤ nth i (F n) + 2^i*d := ih (h.tail 1)
    rw [nth,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm (2^i) 2 d]
    omega

theorem Cong.iter (p : Cong k n m) (a : LiveAt n) (b : LiveAt m)
    (u : Bounded n d) (v : Bounded m d) (h : d < 2^k) (j : Nat) :
    Cong (k+j) (nth j n) (nth j m) := by
  induction j with
  | zero => exact p
  | succ j ih =>
    have t : d < 2^(k+j) := Nat.lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    have f := gap_unique ih (a.tail j).next (b.tail j).next
      (Nat.lt_of_le_of_lt (u _) t) (Nat.lt_of_le_of_lt (v _) t)
    rw [nth_sum,nth_sum,nth,nth,nth,nth,← Nat.add_assoc]
    exact ih.lift f

theorem Cong.weaken (p : Cong k n m) (l : j≤k) : Cong j n m := by
  rw [cong_iff,← Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow _ l),
    ← Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow _ l),(cong_iff.mp p)]

theorem pair_gap (p : Cong k n m) (a : LiveAt n) (b : LiveAt m)
    (u : Bounded n d) (v : Bounded m d) (h : d < 2^k) (j : Nat) :
    gap (nth j n) = gap (nth j m) :=
  gap_unique ((p.iter a b u v h j).weaken (by omega : k ≤ k+j))
    (a.tail j).next (b.tail j).next
    (Nat.lt_of_le_of_lt (u _) h) (Nat.lt_of_le_of_lt (v _) h)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Lap
