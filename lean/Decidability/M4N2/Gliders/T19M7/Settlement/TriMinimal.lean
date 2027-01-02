import Decidability.M4N2.Gliders.T19M7.Settlement.TriHeader

/-!
# A smallest arithmetic input without a finite evaluation

Every first failure would come from a large ordinary return on
a smaller input. That return must be an image with even valuation,
and the smaller input must be its least possible preimage.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack

open W Result Joint Suffix

variable {x y z : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {P Q : Nat → Prop} {S T : Prop} {d : Option Nat}

open Double

def Has (n : Nat) : Prop := ∃ d, Double.A n d
def Missing (n : Nat) : Prop := 0<n ∧ ¬Has n
def First (n : Nat) : Prop := Missing n ∧ ∀ m, 0<m → m<n → Has m

theorem has_iff (n : Nat) : Has n ↔ Invoke n (fun _ => True) True := by
  constructor
  · rintro ⟨_|m,p⟩
    · exact .inl ⟨p,trivial⟩
    · exact .inr ⟨_,p,trivial⟩
  · rintro (⟨p,_⟩|⟨_,p,_⟩) <;> exact ⟨_,p⟩

theorem e_of_even (p : Gives n (2*m)) : E n := by
  rcases casesG p with ⟨i,_,rfl,_,_⟩|⟨_,_,_,_⟩|⟨_,_,_,rfl,h,_,_,_⟩
  · exact .odd i
  · exfalso; omega
  · exact h.four

theorem Missing.eligible (h : Missing n) : E n := by
  rcases E.full h.1 with a|⟨i,rfl,a⟩
  · exact a
  exact False.elim (h.2 ⟨_,.base a⟩)

theorem reject_num (h : Double.A n none) (p : Gives n m) : False := by
  generalize he : none=d at h
  induction h generalizing m with
  | one => cases one_only p
  | wall =>
    have t : Data True False (t e) 2 := (data_five _).mpr (by
      rw [Stack]; exact .inr ⟨_,p,trivial⟩)
    exact (data_wall _).mp t
  | base => contradiction
  | @half i u _ ih =>
    obtain ⟨_,a,_⟩ := half_iff.mp p
    cases u with
    | none => exact ih a rfl
    | some => contradiction
  | stop d _ ih =>
    obtain ⟨_,_,a,_,_⟩ := (pair_iff d).mp p
    exact ih a rfl
  | @pair i x u d a _ _ ih =>
    obtain ⟨_,_,g,v,_⟩ := (pair_iff d).mp p
    cases Seven.uniqueA g a
    cases u with
    | none => exact ih v rfl
    | some => contradiction

theorem Missing.back (p : Gives n m) (q : E n) (h : Missing m) : Missing (4*n) := by
  refine ⟨q.four.pos,?_⟩
  rw [has_iff,four q]
  rintro (⟨t,_⟩|⟨k,d,b⟩)
  · exact reject_num t p
  · cases Seven.uniqueA d p
    exact h.2 ((has_iff m).mpr b)

theorem First.form (h : First n) : ∃ i, n=4*i ∧ E i := by
  rcases h.1.eligible.split with ⟨j,rfl⟩|d
  · cases j with
    | zero => exact (h.1.2 ⟨_,.one⟩).elim
    | succ j =>
      obtain ⟨_,a⟩ := h.2 (j+1+1) (by omega) (by omega)
      exact (h.1.2 ⟨_,.half a⟩).elim
  · exact d

theorem First.jump (h : First (4*n)) :
    E n ∧ ∃ m, Gives n m ∧ Missing m ∧ 4*n ≤ m := by
  have d := h.1.eligible.inv
  have := d.pos
  refine ⟨d,?_⟩
  obtain ⟨_|m,p⟩ := h.2 n d.pos (by omega)
  · exact (h.1.2 ⟨_,.stop d p⟩).elim
  · have := grows p
    have q : Missing m := by
      refine ⟨by omega,?_⟩
      rintro ⟨_,a⟩
      exact h.1.2 ⟨_,.pair d p a⟩
    refine ⟨_,p,q,?_⟩
    exact Nat.le_of_not_gt (fun t => q.2 (h.2 m q.1 t))

def LeastPre (n : Nat) := ∀ m j, Gives n m → Gives j m → n ≤ j

theorem First.least (h : First (4*n)) : LeastPre n := by
  intro m j a b
  obtain ⟨e,_,g,t,_⟩ := h.jump
  cases Seven.uniqueA g a
  have d := even_answer e a
  have p := t.back b (e_of_even (m:=m/2) (by rwa [show 2*(m/2)=m by omega]))
  exact Nat.le_of_not_gt (fun l => p.2 (h.2 _ p.1 (by omega)))

theorem gives_pos (p : Gives n m) : 0<n := by
  rcases casesG p with ⟨_,_,rfl,_,_⟩|⟨_,rfl,d,_⟩|⟨_,_,_,rfl,d,_,_,_⟩
  · omega
  · have := d.pos; omega
  · exact d.four.pos

theorem lift_half (p : Gives n m) : Gives (2*n-1) (2*m) := by
  have := gives_pos p
  rw [show 2*n-1=2*(n-1)+1 by omega]
  exact A.half (n:=n-1) (u:=some m) (by rwa [Nat.sub_add_cancel (by omega)])

theorem lift_pair (e : E n) (p : Gives n m) (q : Gives m j) : Gives (4*n) (2*j) :=
  A.pair e p q

theorem LeastPre.half (h : LeastPre (2*n-1)) : LeastPre n := by
  intro m j a b
  have := h _ _ (lift_half a) (lift_half b)
  have := gives_pos b
  omega

theorem LeastPre.quarter (h : LeastPre (4*n)) (e : E n) (g : Gives (4*n) k) :
    LeastPre n := by
  intro m j a b
  obtain ⟨_,_,p,q,rfl⟩ := (pair_iff e).mp g
  cases Seven.uniqueA p a
  have d := even_answer e a
  have f : E j := e_of_even (m:=m/2) (by rwa [show 2*(m/2)=m by omega])
  have := h _ _ (lift_pair e a q) (lift_pair f b q)
  omega

theorem LeastPre.forbid (h : LeastPre (2*n-1)) (g : Gives n m)
    (e : E j) (p : Gives j n) : False := by
  have := h _ _ (lift_half g) (lift_pair e p g)
  have := grows p
  omega

theorem shift_image (p : Image n) (j : Nat) : Image (2^j*n) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    obtain ⟨_,a⟩ := ih
    obtain ⟨_,b⟩ : Image (2*(2^j*n)) := ⟨_,lift_half a⟩
    exact ⟨_,by rw [Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc]; exact b⟩

theorem LeastPre.gap (h : LeastPre (2*n-1)) (g : Gives n m)
    (a : n=2^(j+1)*(4*k+1)) (d : E k) : False := by
  obtain ⟨i,p⟩ := shift_image (n:=4*k+1) ⟨_,.base d⟩ (j+1)
  rw [←a] at p
  have v : n=2*(2^j*(4*k+1)) := by
    rw [a,Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc]
  exact h.forbid g (e_of_even (m:=2^j*(4*k+1)) (by rwa [← v])) p

theorem First.arrow (h : First (4*n)) :
    E n ∧ LeastPre n ∧ ∃ j, Gives n (4*j) ∧ E j ∧ Image j ∧ Missing (4*j) ∧ n ≤ j := by
  obtain ⟨e,m,g,d,t⟩ := h.jump
  have := even_answer e g
  rcases d.eligible.split with ⟨_,_⟩|⟨j,rfl,a⟩
  · exfalso; omega
  · exact ⟨e,h.least,_,g,a,strip (strip (x:=2*j)
      ⟨_,(show 4*j=2*(2*j) by omega) ▸ g⟩),d,by omega⟩

theorem Missing.preceding (p : Reverse.Route Reverse.Arrow k n m) (q : Missing (4*m)) :
    Missing (4*n) := by
  induction p with
  | done => exact q
  | @more n n' _ _ a _ ih =>
    have e := e_of_even (m:=2*n') (n:=n) (by rwa [show 2*(2*n')=4*n' by omega])
    exact (ih q).back a e

theorem First.noEarlier (h : First (4*n))
    (p : Reverse.Route Reverse.Arrow k j n) : n ≤ j := by
  have t := h.1.preceding p
  exact Nat.le_of_not_gt (fun l => t.2 (h.2 _ t.1 (by omega)))

theorem bounded_first (p : Missing n) : ∃ j, First j ∧ j≤n := by
  classical
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : ∀ j, 0<j → j<n → Has j
    · exact ⟨_,⟨p,h⟩,Nat.le_refl _⟩
    · simp only [Classical.not_forall] at h
      obtain ⟨j,t,g,d⟩ := h
      obtain ⟨_,f,l⟩ := ih _ g ⟨t,d⟩
      exact ⟨_,f,by omega⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Stack
