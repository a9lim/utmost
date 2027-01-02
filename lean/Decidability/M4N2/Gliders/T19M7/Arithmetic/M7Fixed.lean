import Decidability.M4N2.Gliders.T19M7.Arithmetic.M7Mirror

/-!
# Inverting the short returns in M7's arithmetic recursion
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Double.Seven

variable {n m k i j x y z u v : Nat}

theorem even_of_E (e : E n) : B n % 2 = 0 := by
  rcases e.split with ⟨i,rfl⟩ | ⟨i,rfl,d⟩
  · rw [odd]; omega
  · rw [nested d]; omega

theorem E_of_even (h : 0 < B n) (e : B n % 2 = 0) : E n := by
  have p : 0<n := by
    by_cases u : n=0
    · rw [u,zero] at h; contradiction
    · omega
  rcases E.full p with a | ⟨i,rfl,a⟩
  · exact a
  · have := a.pos; rw [base a] at e; exfalso; omega

theorem four_of_even (h : 0 < B n) (e : B n % 2 = 0) (t : n % 2 = 0) :
    ∃ i, n = 4*i ∧ E i := by
  rcases (E_of_even h e).split with ⟨i,rfl⟩ | a
  · exfalso; omega
  · exact a

theorem unique_odd (h : B n = 2*x+1) : n = x+1 ∧ ∃ i, n = 2*i ∧ E i := by
  have p : 0<n := by
    by_cases u : n=0
    · rw [u,zero] at h; omega
    · omega
  rcases E.full p with a | ⟨i,rfl,a⟩
  · have := even_of_E a; exfalso; omega
  · rw [base a] at h
    exact ⟨by omega,_,rfl,a⟩

theorem half_image (h : B n = 2*m) (p : 0<m) : ∃ i, B i = m := by
  rcases (E_of_even (n := n) (by omega) (by omega)).split with ⟨i,rfl⟩ | ⟨i,rfl,e⟩
  · rw [odd] at h; exact ⟨i,by omega⟩
  · rw [nested e] at h; exact ⟨B i,by omega⟩

theorem plus_one (h : B n = n+1) : ∃ i, n+1 = 3*2^i := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases e : n%2=0
    · have a := (unique_odd (n := n) (x := n/2) (by omega)).1
      exact ⟨0,by omega⟩
    · obtain ⟨t,rfl⟩ : ∃ t, n = 2*t+1 := ⟨n/2,by omega⟩
      rw [odd] at h
      obtain ⟨i,g⟩ := ih t (by omega) (by omega)
      exact ⟨i+1,by rw [Nat.pow_succ,← Nat.mul_assoc]; omega⟩

theorem even_exponent (g : E (3*2^i)) : ∃ j, i = 2*j := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    match i with
    | 0 => exact ⟨0,rfl⟩
    | 1 => exact False.elim ((E.odd 1).noDouble g)
    | i+2 =>
      rw [Nat.pow_succ,Nat.pow_succ,
        show 3*(2^i*2*2) = 4*(3*2^i) by omega] at g
      obtain ⟨j,e⟩ := ih i (by omega) g.inv
      exact ⟨j+1,by omega⟩

theorem plus_two (h : B n = n+2) (e : n%2=0) :
    ∃ j, n+4 = 24*2^(2*j) := by
  obtain ⟨i,rfl,a⟩ := four_of_even (by omega) (by omega) e
  rw [nested a] at h
  obtain ⟨p,m,q,u⟩ := unique_odd (n := B i) (x := i) (by omega)
  obtain ⟨j,f⟩ := plus_one p
  cases j with
  | zero => rw [Nat.pow_zero] at f; exfalso; omega
  | succ j =>
    rw [Nat.pow_succ] at f
    have r : m = 3*2^j := by omega
    obtain ⟨z,rfl⟩ := even_exponent (r ▸ u)
    exact ⟨z,by omega⟩

theorem shift_two (n : Nat) : B (4*n+3) = 4*B n := by
  rw [show 4*n+3=2*(2*n+1)+1 by omega,odd,odd]; omega

theorem shift_base (e : E n) : B (B (2*n)) = 4*B (n-1) := by
  have := e.pos
  rw [base e,show 4*n-1=4*(n-1)+3 by omega,shift_two]

theorem fixed_pair (p : 0<n) (h : B n=n) :
    ∃ k, n=4*k ∧ E k ∧ B (B k)=2*k := by
  have t : n%2=0 := by
    by_cases b : n%2=0
    · exact b
    · have := even_of_E ((show 2*(n/2)+1=n by omega) ▸ E.odd (n/2) : E n)
      omega
  obtain ⟨k,rfl,e⟩ := four_of_even (by omega) (by omega) t
  rw [nested e] at h
  exact ⟨_,rfl,e,by omega⟩

theorem even_pair (d : E k) (h : B (B k) = 2*k) :
    ∃ p, B k=4*p ∧ E p ∧ B (B p)=k := by
  have := d.pos
  obtain ⟨p,g,e⟩ := four_of_even (by omega) (by omega) (even_of_E d)
  rw [g,nested e] at h
  exact ⟨_,g,e,by omega⟩

theorem odd_pair (h : B (B (4*n+3)) = 2*(4*n+3)) :
    B (B n) = 2*(n+1) := by
  obtain ⟨p,g,e,f⟩ := even_pair ((show 2*(2*n+1)+1=4*n+3 by omega) ▸ E.odd (2*n+1)) h
  rw [shift_two] at g
  have a : B n = p := by omega
  have b := (unique_odd (n := B p) (x := 2*n+1) (by omega)).1
  rw [a]; omega

theorem peel4 (h : B (4*n) = 2*x) (p : x>0) : B (B n) = x := by
  have d := E_of_even (n := 4*n) (by omega) (by omega)
  rw [nested d.inv] at h; omega

theorem peel_odd (h : B (B (B (2*n))) = 2*x) (p : x>0) (e : E n) :
    B (B (B (n-1))) = x := by
  rw [shift_base e] at h
  exact peel4 h p

theorem peel_ones (h : B (4*(16*n+15)) = 4*(16*n+15)) :
    B (B (B n)) = 4*(n+1) := by
  have a : B (B (4*(4*n+3)+3)) = 2*(4*(4*n+3)+3) := by
    rw [show 4*(4*n+3)+3=16*n+15 by omega]
    exact peel4 (by rw [h]; omega) (by omega)
  have f := odd_pair a
  rw [shift_two] at f
  exact peel4 (by rw [f]; omega) (by omega)

theorem peel_next (h : B (4*(16*(2*(2*z+1))+15)) = 4*(16*(2*(2*z+1))+15)) :
    B (B (B (2*z))) = 8*z+6 := by
  have a := peel_ones h
  have b := peel_odd (x := 8*z+6) (n := 2*z+1) (by rw [a]; omega)
    (by omega) (.odd z)
  rwa [Nat.add_sub_cancel] at b

theorem peel_last (g : B (B (B (2*z))) = 8*z+6) (t : z%2 = 1) :
    ∃ j, z+5 = 48*2^(2*j) := by
  have e : E z := (show 2*(z/2)+1=z by omega) ▸ E.odd _
  have f := peel_odd (x := 4*z+3) (n := z) (by rw [g]; omega) (by omega) e
  obtain ⟨a,y,b,d⟩ :=
    unique_odd (n := B (B (z-1))) (x := 2*z+1) (by omega)
  obtain rfl : y=z+1 := by omega
  rcases d.split with ⟨i,r⟩ | ⟨i,r,c⟩
  · exfalso; omega
  · have := c.pos
    have l := shift_base (E.odd (i-1))
    rw [show z-1=2*((2*(i-1))+1) by omega,l] at a
    obtain ⟨j,rj⟩ := plus_two (n := (2*(i-1))+1-1) (by omega) (by omega)
    exact ⟨j,by omega⟩

/-- The entire residue class starting in 00 11110 11 in tape order. -/
theorem classified (g : n%512=444) : B n=n ↔ ∃ j, n=root j := by
  constructor
  · intro h
    obtain ⟨z,t,r⟩ : ∃ z, z%2=1 ∧ n=4*(16*(2*(2*z+1))+15) :=
      ⟨2*(n/512)+1,by omega,by omega⟩
    rw [r] at h
    obtain ⟨j,d⟩ := peel_last (peel_next h) t
    have a := root_eq j
    rw [Nat.pow_add,show 2^12=(4096 : Nat) by decide] at a
    exact ⟨j,by omega⟩
  · rintro ⟨j,rfl⟩; exact fixed _

end Decidability.M4N2.Gliders.Scan.T19.Power.Double.Seven
