import Decidability.M4N2.Gliders.M7.Filter

/-!
# The shorter word for a single extra zero

The first three factors of the return are independent of a and i.
For positive a, two further returns are possible only when the
result, with 2i leading zeros added, has exactly 2a or 2a+3
ordinary returns to an odd count.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m i j : Nat} {x y z u v : Word}

def Probe (i : Nat) (x y : Word) : Prop :=
  ∃ u v w, inner (P (I :: x)) u ∧ inner u v ∧ inner (P v) w ∧ y = zeros (2*i) w

theorem Probe.size (h : Probe i x y) (a) :
    (single a i x).length = y.length + (2*a+2) := by
  obtain ⟨_,_,_,f,g,p,rfl⟩ := h
  have hf := inside f
  have hg := inside g
  have hp := inside p
  simp only [single,oddPair,frame,oddRun,length_zeros,length_ones,P,List.length_cons] at *
  omega

theorem single_probe (h : R turn (single a i x) y) :
    ∃ t v, Probe i x t ∧ Level 2 t ∧ inner t v ∧ Power turn a (O :: v) y := by
  obtain ⟨u,v,w,t,p,q,r,f,g⟩ := factors_iff.mp h
  cases f with
  | more d s =>
    cases s
    have e := gap_level (k := 0) (j := 0) p q
    have m := Raise.paired (raise_all w.length) r (Nat.le_refl _) e
    exact ⟨_,_,⟨u,v,w,p,q,r,rfl⟩,m.shift _,d,g⟩

theorem probe_odd (g : Level 2 x) (h : inner x y) (p : Off x) : Covered (O :: y) := by
  obtain ⟨k,b,i,j,t,rfl,_⟩ := g
  obtain ⟨a,u,e⟩ := p
  have eq := (zeros_unique (n := k+1) e).1
  rw [eq] at h
  have r : inner (uneven a b i j t) (O :: body a b i (oddRun j t)) := .odd a _
  obtain rfl := dest (.one h) (.one r)
  exact rotate_covered _ _ _ _ _

theorem single_count (p : R turn (single a i x) y) (q : R turn y z)
    (r : R turn z u) :
    a = 0 ∨ ∃ t, Probe i x t ∧ (Ends (2*a) t ∨ Ends (2*a+3) t) := by
  obtain ⟨t,v,h,e,d,g⟩ := single_probe p
  cases d with
  | odd => exact .inl (end_power (probe_odd e (.odd _ _) ⟨_,_,rfl⟩) g q)
  | even s =>
    refine .inr ⟨_,h,?_⟩
    rcases count_cases (safe_result s) g q r with c | c
    · exact .inr (c.prepend s)
    · cases a with
      | zero =>
        obtain ⟨_,f,u⟩ := c
        cases f
        obtain ⟨_,v⟩ := power_returns g q
        cases v with
        | pair b => exact False.elim (u.stop b)
      | succ a => exact .inl (c.prepend s)

end Decidability.M4N2.Gliders.M7
