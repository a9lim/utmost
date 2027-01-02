import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedPad

/-!
# Sharp cost of allowing one more bit

A uniform even T19 hit budget b+1 at width d is equivalent to trying
at most b intervening zeros on any failed M7 input of at most d+3 bits.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}

def parity : Program → Nat
 | .power j => (j+1)%2
 | .shift x j => (width x+j)%2

theorem flip (v) : parity (twiceP v)=1-parity v := by
  cases v <;> simp only [twiceP,parity] <;> omega

theorem equal (a : Meaning v s) (h : Gives s b) : parity (useP v)=parity v := by
  cases v with
  | power k =>
    rw [Meaning] at a
    subst s
    rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact (Stack.reject_num (power_stop _) h).elim
    · rw [useP,if_pos (by omega : (2*j+1)%2=1),parity,parity,Budget.width_zero,width]; omega
  | shift x j => rw [useP,parity,parity,Band.total]; omega

theorem OpenTop.phase (h : OpenTop n p s) : p=parity (parse n) := by
  induction h with
  | zero => rfl
  | odd _ ih => rw [parse_odd,flip,ih]
  | passed _ d _ ih => rw [parse_pass d,flip,ih]
  | direct e a g ih =>
    rw [parse_four ⟨e,a.miss⟩,equal ((decode a.miss _).mp ⟨_,a⟩) g,ih]

theorem high_iff (g : F n=0) (l : n<2^k) :
    0<F (n+2^k) ↔ k%2=parity (parse n) ∧ ∃ s, Meaning (parse n) s ∧ s<2^(k+1) := by
  constructor
  · intro h
    obtain ⟨_,a,f⟩ := bridge l g h
    exact ⟨a.phase,_,(decode g _).mp ⟨_,a⟩,by omega⟩
  · rintro ⟨p,s,h,t⟩
    obtain ⟨_,a⟩ := (decode g s).mpr h
    exact (a.positive l (p.trans a.phase.symm) t).1

def Budget (d k : Nat) := ∀ x, width x≤d → Accept x → Online.Done x k
def Extension (d k : Nat) := ∀ n j, j≤d → n<2^j → F n=0 → Possible n →
  ∃ i, i≤k ∧ 0<F (n+2^(j+i))

theorem done_later (h : Online.Done x b) (l : b≤k) : Online.Done x k := by
  have t := Travel.runsTogether h (Online.finish_hit _ (put O (k-b) []))
  rw [Control.put_append,List.nil_append,← put_add,show b+(k-b)=k by omega] at t
  exact t

theorem phase_match (l : 0<k) (p : a≤1) (j) :
    ∃ i, i≤k ∧ k≤i+1 ∧ (j+i)%2=a := by
  by_cases q : (j+k)%2=a
  · exact ⟨k,by omega,by omega,q⟩
  · exact ⟨k-1,by omega,by omega,by omega⟩

theorem shift_bound (r : parse n=.shift x b) (g : F n=0)
    (u : n<2^j) (l : width x+3+b≤j) (e : k%2=1)
    (t : Online.Done x (k+1)) :
    ∃ i, i≤k ∧ 0<F (n+2^(j+i)) := by
  obtain ⟨i,a,h,p⟩ := phase_match (by omega : 0<k)
    (by omega : (width x+b)%2≤1) j
  have z : width x+3+b+k≤j+i := by omega
  obtain ⟨w,f⟩ := Online.complete (Online.done_iff.mpr ⟨_,t⟩)
  have := f.gap.2.2 _ t
  have v := Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide : 0<2)
    (show j≤j+i by omega))
  refine ⟨i,a,?_⟩
  rw [high_iff g v,r]
  refine ⟨p,_,⟨_,⟨_,encoded f⟩,rfl⟩,?_⟩
  have y := Nat.mul_lt_mul_of_pos_left ((history_range f).2) (Nat.two_pow_pos (b+1))
  rw [←Nat.pow_add] at y
  rw [←Nat.mul_assoc,←Nat.pow_succ]
  exact Nat.lt_of_lt_of_le y (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

theorem budget_iff (e : k%2=1) (d) : Budget d (k+1) ↔ Extension (d+3) k := by
  constructor
  · intro h n j l u g p
    have q := small u g
    have f := (possible_iff g).mp p
    generalize r : parse n=v at q f
    cases v with
    | power b =>
      rw [Small] at q
      obtain ⟨i,a,_,t⟩ := phase_match (by omega : 0<k)
        (by omega : (b+1)%2≤1) j
      refine ⟨i,a,?_⟩
      have z := Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide : 0<2)
        (show j≤j+i by omega))
      rw [high_iff g z,r]
      have aa := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b≤j+i)
      have := Nat.two_pow_pos b
      exact ⟨t,2^b,rfl,by rw [Nat.pow_succ]; omega⟩
    | shift x b =>
      rw [Small] at q
      rcases q with y|⟨z,rfl⟩
      · exact shift_bound r g u y e (h x (by omega) f)
      · have dead : Accept (W.t W.e) := prefix_closed (w:=W.t W.e) (x:=z) f
        obtain ⟨_,a⟩ := Online.complete dead
        exact (reject_two ⟨_,encoded a⟩).elim
  · intro h x l a
    obtain ⟨i,t,g⟩ := h _ _ (by omega : width x+3≤d+3)
      (code_len x).2 (closed x).off ((accepts x).mpr a)
    exact done_later ((blanks x i).mp g).2 (by omega)

theorem reach_done (h : Reach e x j) : Online.Done x j := by
  induction h with
  | final g => exact .zero (.work g) (.nil _)
  | more g _ ih => exact .zero (.work g) ih

theorem reach_min (h : Reach e x j) (g : Online.Done x k) : j≤k := by
  unfold Online.Done Cross.Start at g
  induction h generalizing k with
  | final =>
    cases k with
    | zero => cases g
    | succ => omega
  | more t _ ih =>
    cases k with
    | zero => cases g
    | succ k =>
      cases g with
      | zero v f =>
        cases v with
        | work q =>
          cases t.unique q
          exact Nat.succ_le_succ (ih f)

theorem reach_iff (d k) :
    Budget d k ↔ ∀ x j, width x≤d → Reach e x j → j≤k := by
  constructor
  · intro h x j l p
    exact reach_min p (h x l ((accept_iff _).mpr ⟨_,p⟩))
  · intro h x l a
    obtain ⟨_,p⟩ := (accept_iff _).mp a
    exact done_later (reach_done p) (h _ _ l p)

theorem search_iff (d k) :
    Extension (d+3) (2*k+1) ↔ ∀ x j, width x≤d → Reach e x j → j≤2*k+2 :=
  (budget_iff (k:=2*k+1) (by omega) d).symm.trans (reach_iff _ _)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
