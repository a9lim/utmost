import Decidability.M4N2.Gliders.M7.Level

/-!
# Prepending an odd run by the odd rule for J

Shifting the old even run leaves a new odd run in front of
the old pair. A leading pair of zeros gives two levels at once.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n i j l : Nat} {x y z : Word}

theorem Third.no_gap (p : Third x) (j w) : oddRun j x ≠ I :: P w := by
  obtain ⟨m,u,rfl⟩ := p
  intro e
  cases j <;> cases e

theorem mark_odd (g : Mark l b i j x) (d : 1 ≤ l → k = 0 → Third x) :
    Mark (l+1) k b i (oddRun j x) := by
  have t : Third (oddRun j x) := ⟨j,x,rfl⟩
  refine ⟨fun _ => t,fun _ => .inl t,?_,?_,?_⟩
  · intro _ _ e
    exact (g.third e).no_gap j
  · intro h e u
    exact (d (by omega) e).no_gap j (O :: u)
  · intro _ _ _ _ e
    cases e

theorem raised_odd (g : Mark l b i j x) (d : 1 ≤ l → k = 0 → Third x)
    (p : inner (zeros (2*k+1) (body b i j x)) y) : Level (l+1) y := by
  have u : inner (zeros (2*k+1) (body b i j x)) (O :: body k b i (oddRun j x)) :=
    .odd k _
  obtain rfl := dest (.one p) (.one u)
  exact ⟨0,_,_,_,_,rfl,mark_odd g d,fun _ _ => ⟨_,_,rfl⟩⟩

theorem raised_pair_odd (g : Mark 0 b i j x)
    (p : inner (P (zeros (2*k+1) (body b i j x))) y) : Level 2 y := by
  have u : inner (P (zeros (2*k+1) (body b i j x))) (O :: body (k+1) b i (oddRun j x)) :=
    .odd (k+1) _
  obtain rfl := dest (.one p) (.one u)
  have t : Third (oddRun j x) := ⟨j,x,rfl⟩
  exact ⟨0,_,_,_,_,rfl,⟨fun _ => t,fun _ => .inl t,
    fun _ _ e => (g.third e).no_gap j,by omega,by omega⟩,fun _ _ => t⟩

theorem cut_even (p : inner (zeros (2*k+2) (I :: x)) y) :
    ∃ t, R turn (zeros (2*k+2) (I :: x)) t ∧ y = O :: t := by
  obtain ⟨u,h,rfl⟩ := inner_power (k := k+1) p
  exact ⟨_,h.resume,rfl⟩

theorem inside (p : inner x y) : y.length = x.length + 2 := by
  have h := ((r_iff (by decide : turn ≠ plain)).mp (.one p)).size
  simpa only [List.length_cons] using h

theorem outside (p : R turn x y) : y.length = x.length + 1 :=
  ((r_iff (by decide : turn ≠ plain)).mp p).size

theorem power_size (p : Power turn k x y) : y.length = x.length + 2*k := by
  induction p with
  | refl => rfl
  | more h _ ih => have := inside h; omega

end Decidability.M4N2.Gliders.M7
