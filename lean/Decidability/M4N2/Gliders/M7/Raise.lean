import Decidability.M4N2.Gliders.M7.Gap

/-!
# Each outer operation raises the level
Induct on the size bound for results. Peeling off two leading
zeros when the input starts with four or more leaves two
operations on smaller words. The other cases are the explicit
returns and the odd gap calculation.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n i j l : Nat} {x y z : Word}

theorem Level.open_pair (s : Level l x) (p : R turn x y) :
    ∃ a b i j t, x = oddPair a b i j t ∧ Mark l b i j t := by
  obtain ⟨k,b,i,j,t,rfl,g,_⟩ := s
  obtain ⟨m,u,e⟩ := domain p
  have eq := (zeros_unique (n := k+1) e).1
  cases m with
  | zero => exfalso; omega
  | succ a =>
    have : k = 2*a+1 := by omega
    subst k
    exact ⟨a,b,i,j,t,rfl,g⟩

theorem raise_all (n) : Raise n := by
  induction n with
  | zero => exact fun le => False.elim (Nat.not_lt_zero _ le)
  | succ n ih =>
    intro l x y lt s p
    have le := Nat.le_of_lt_succ lt
    obtain ⟨a,b,i,j,t,rfl,g⟩ := s.open_pair p
    cases a with
    | zero => exact ih.base p le g
    | succ a =>
      cases p with
      | pair f q =>
        have := inside q
        exact (ih.lift q le (ih (by omega) (g.frame a) f)).lower (Nat.le_succ _)

theorem Level.next (s : Level l x) (p : R turn x y) : Level (l+1) y :=
  raise_all _ (Nat.lt_succ_self _) s p

theorem Level.streak (s : Level l x) (p : Streak k x y) : Level l y := by
  induction p with
  | done => exact s
  | more h _ ih => exact ih ((s.next h.2).lower (Nat.le_succ _))

end Decidability.M4N2.Gliders.M7
