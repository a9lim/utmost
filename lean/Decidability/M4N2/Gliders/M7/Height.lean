import Decidability.M4N2.Gliders.M7.Runs

/-!
# At most seven consecutive returns from the four-run family

The drift itself is excluded by the existing guard. No information
about the remaining tape is used to measure a member of the family.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant

theorem ones_unique {n m x y}
    (h : ones n (O :: x) = ones m (O :: y)) : n = m ∧ x = y := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl,(List.cons.inj h).2⟩
    | succ => cases h
  | succ n ih =>
    cases m with
    | zero => cases h
    | succ =>
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj h).2
      exact ⟨rfl,rfl⟩

theorem run_lengths {b i j c u v x y}
    (h : P (evenRun b (oddRun i (oddRun j x))) =
      P (evenRun c (oddRun u (oddRun v y)))) :
    b = c ∧ i = u ∧ j = v := by
  obtain ⟨h₁,e⟩ := ones_unique (List.cons.inj (List.cons.inj h).2).2
  obtain ⟨h₂,f⟩ := ones_unique e
  obtain ⟨h₃,_⟩ := ones_unique f
  exact ⟨by omega,by omega,by omega⟩

theorem dest {w x y} (p : R turn w x) (q : R turn w y) : x = y :=
  ((r_iff (by decide : turn ≠ plain)).mp p).unique ((r_iff (by decide : turn ≠ plain)).mp q)

def cost : Nat → Nat
  | 0 => 2
  | 1 => 1
  | 2 | 3 => 4
  | _ => 5

def height : Nat → Nat → Nat → Nat
  | 0, 0, j => cost j + 1
  | 0, _+1, _ => 1
  | 1, i, _ => cost i
  | 2, _, _ => 3
  | 3, i, _ => cost i + 2
  | _+4, _, _ => 4

theorem cost_bound (i) : cost i ≤ 5 := by
  unfold cost
  split <;> decide

theorem height_bound (b i j) : height b i j ≤ 7 := by
  have := cost_bound i
  have := cost_bound j
  unfold height
  split <;> omega

theorem height_lt {b i j m c u v n x y}
    (p : Jump turn glide (runs c u v n y) (runs b i j m x))
    (out : glide (runs c u v n y) = false) :
    height c u v < height b i j := by
  obtain ⟨_,r⟩ := p
  match b with
  | 0 =>
    have e := dest (two i j m x) r
    cases i with
    | zero =>
      obtain ⟨rfl,rfl,rfl⟩ := run_lengths (b := 1) (i := j) (j := m)
        (x := x) (c := c) (u := u) (v := v) (y := zeros (2*n) (I :: y)) e
      exact Nat.lt_succ_self _
    | succ i =>
      have t : O = I := (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1
      cases t
  | 1 =>
    have e := dest (four i j m x) r
    rw [← e] at out
    obtain ⟨rfl,rfl,rfl⟩ := run_lengths (b := i) (i := 1) (j := j) (x := oddRun m x)
      (c := c) (u := u) (v := v) (y := zeros (2*n) (I :: y)) e
    match i with
    | 1 =>
      have t := (glide_iff _).mpr ⟨j,ones (2*m) (O :: x),rfl⟩
      exact False.elim (Bool.noConfusion (out.symm.trans t))
    | 0 | 2 | 3 | _+4 => simp only [height, cost] <;> decide
  | 2 =>
    have e := dest (many 0 i j m x) r
    obtain ⟨rfl,rfl,rfl⟩ := run_lengths (b := 0) (i := i) (j := 1)
      (x := oddRun j (oddRun m x)) (c := c) (u := u) (v := v) (y := zeros (2*n) (I :: y)) e
    cases i <;> simp only [height, cost] <;> decide
  | 3 =>
    have e := dest (many 1 i j m x) r
    obtain ⟨rfl,rfl,rfl⟩ := run_lengths (b := 0) (i := 0) (j := i)
      (x := A (oddRun j (oddRun m x))) (c := c) (u := u) (v := v) (y := zeros (2*n) (I :: y)) e
    exact Nat.lt_succ_self _
  | k+4 =>
    have e := dest (many (k+2) i j m x) r
    obtain ⟨rfl,rfl,rfl⟩ := run_lengths (b := 0) (i := 0) (j := 0)
      (x := copies k (oddRun i (A (oddRun j (oddRun m x))))) (c := c) (u := u) (v := v)
      (y := zeros (2*n) (I :: y)) e
    exact Nat.lt_succ_self 3

end Decidability.M4N2.Gliders.M7
