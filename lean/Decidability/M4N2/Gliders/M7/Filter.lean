import Decidability.M4N2.Gliders.M7.Core

/-!
# Filtering the parameters of consecutive third-run inputs

Except when m = 0 and x starts in 1, the first odd run has
length three and the second cannot have length seven.
When m is positive the second one cannot have
length three as well, since then the shorter word glides.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m i j : Nat} {x y z u v : Word}

theorem Ends.two (h : Ends (n+2) x) : ∃ y z, R turn x y ∧ R turn y z := by
  obtain ⟨_,s,_⟩ := h
  cases s with
  | cons p t =>
    cases t with
    | cons q => exact ⟨_,_,p,q⟩

theorem first_run (p : R turn (triple a i j m x) y) (q : R turn y z)
    (d : Ends (2*a+4) (core i j m x)) (e : ones (2*m) (O :: x) = zeros (2*k) (I :: u)) :
    i = 1 := by
  match i with
  | 0 =>
    have c : Covered (P (core 0 j m x)) :=
      ⟨1,j,0,k,u,by unfold core body; rw [e]; rfl⟩
    exact False.elim (Nat.succ_ne_zero _ (end_power c (core_power p) q))
  | 1 => rfl
  | i+2 =>
    obtain ⟨v,w,f,g⟩ := d.two
    unfold core body at f
    rw [e] at f
    exact False.elim (strip_blocked i 0 j 0 k u f g)

theorem three_glides (p : Ends (n+3) (runs 1 3 0 k x)) : False := by
  have h := p.next (four 3 0 k x)
  have f := h.next (many 1 1 0 0 (ones (2*k) (O :: x)))
  have g := f.next (two 0 1 0 _)
  exact Ends.not_glider (i := 0) (x := I :: O :: oddRun 0 (oddRun 0 (ones (2*k) (O :: x)))) g

theorem no_three (d : Ends (2*a+4) (core 1 j m x))
    (e : ones (2*m) (O :: x) = zeros (2*k) (I :: u)) : j ≠ 3 := by
  rintro rfl
  unfold core body at d
  rw [e] at d
  exact three_glides (k := k) (x := u) d

def Allowed (i j m : Nat) (x : Word) : Prop :=
  (m = 0 ∧ ∃ t, x = I :: t) ∨ (i = 1 ∧ j ≠ 3 ∧ (0 < m → j ≠ 1))

theorem allowed_core (p : R turn (triple a i j m x) y) (q : R turn y z)
    (d : Ends (2*a+4) (core i j m x)) (h : m = 0 → ∀ u, x ≠ P u) :
    Allowed i j m x := by
  cases m with
  | succ m =>
    have e := first_run (k := 0) p q d (u := ones (2*m+1) (O :: x)) rfl
    subst i
    refine .inr ⟨rfl,no_three (k := 0) (u := ones (2*m+1) (O :: x)) d rfl,?_⟩
    rintro _ rfl
    exact Ends.not_glider (i := 0) (x := ones (2*m+1) (O :: x)) d
  | zero =>
    obtain ⟨v,f⟩ := power_returns (core_power p) q
    obtain ⟨k,t,e⟩ := needs_tail (a := i) (b := 1) (i := j) (j := 0)
      (x := O :: x) f
    match k with
    | 0 => cases e
    | 1 => exact .inl ⟨rfl,t,(List.cons.inj e).2⟩
    | 2 =>
      obtain rfl := first_run (k := 1) p q d e
      exact .inr ⟨rfl,no_three (k := 1) d e,by omega⟩
    | k+3 => exact False.elim (h rfl _ (List.cons.inj e).2)

end Decidability.M4N2.Gliders.M7
