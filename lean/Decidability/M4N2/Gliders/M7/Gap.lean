import Decidability.M4N2.Gliders.M7.Inner

/-!
# The odd gap after the two odd runs
In this case the first two factors in the return already give
level zero. The third factor adds two levels. Since b is positive
the remaining b inner operations reach level three.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n i j l : Nat} {x y z : Word}

theorem extend_odd (p : inner (zeros (k+2) (evenRun b (oddRun i x))) y) :
    Level 0 y := by
  rcases odd_or_even k with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · have u : inner (zeros (2*m+1+2) (evenRun b (oddRun i x))) (O :: body (m+1) b i x) :=
      .odd (m+1) _
    obtain rfl := dest (.one p) (.one u)
    exact ⟨0,_,_,_,_,rfl,mark_zero (fun e => False.elim (by omega)),fun e => False.elim (by omega)⟩
  · obtain ⟨_,r,rfl⟩ := cut_even (k := m) p
    exact (Level.of_frame (a := m) (b := b) r).zero

theorem gap_level (p : inner (O :: zeros (2*k+1) (I :: x)) y)
    (q : inner (zeros (2*j) y) z) : Level 0 z := by
  obtain ⟨u,h,rfl⟩ := cut_even (k := k) p
  obtain ⟨m,c,t,rfl⟩ := shape h
  have e : zeros m (lead turn :: evenRun c t) = zeros (m+1) (evenRun c t) := by
    rw [show m+1 = 1+m by omega,zeros_add]
    rfl
  rw [e] at h q
  obtain ⟨i,u,rfl⟩ := first_odd (k := m+1) (b := c) h
  change inner (zeros (2*j) (zeros (m+2) (evenRun c (oddRun i u)))) z at q
  rw [← zeros_add,show m+2+2*j = 2*j+m+2 by omega] at q
  exact extend_odd q

theorem Raise.gap (ih : Raise n) (p : R turn (oddPair 0 (b+1) i j (zeros (2*k+1) (I :: x))) y)
    (le : y.length ≤ n) (l) : Level l y := by
  obtain ⟨u,v,w,t,h,r,s,d,f⟩ := factors_iff.mp p
  cases f
  have := power_size d
  rw [length_zeros] at this
  rw [List.length_cons] at le
  have g := ih.paired s (by omega) (gap_level h r)
  exact (ih.finish d (by omega) (g.shift _) l).zero

theorem Raise.base (ih : Raise n) (p : R turn (oddPair 0 b i j x) y)
    (le : y.length ≤ n) (g : Mark l b i j x) : Level (l+1) y := by
  obtain ⟨k,t,rfl⟩ := needs_tail p
  rcases odd_or_even k with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · cases b with
    | zero =>
      obtain ⟨_,_,e⟩ := g.third rfl
      cases e
    | succ b => exact ih.gap p le _
  · cases m with
    | zero => exact level_one g p
    | succ => exact level_later g p

end Decidability.M4N2.Gliders.M7
