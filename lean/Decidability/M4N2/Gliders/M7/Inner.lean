import Decidability.M4N2.Gliders.M7.AtOne

/-!
# Raising the level under the inner operation
Bound the size of the output. For J on an even run of zeros the
recursive call to R has a strictly shorter result. For J on an odd
run of zeros the prefix alone determines the new level.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n i j l r : Nat} {x y z : Word}

theorem Level.full (p : Level 3 x) (r) : Level r x := by
  obtain ⟨k,b,i,j,t,rfl,g,u⟩ := p
  exact ⟨_,_,_,_,_,rfl,⟨g.third,fun _ => g.pair (by decide),fun _ => g.first (by decide),
    fun _ => g.second (by decide),fun _ => g.last (by decide)⟩,fun _ => u (by decide)⟩

def Raise (n : Nat) := ∀ {l x y}, List.length y < n → Level l x → R turn x y → Level (l+1) y

theorem Raise.lift (ih : Raise n) (p : inner x y) (le : y.length ≤ n)
    (g : Level l x) : Level (l+1) y := by
  have orig := g
  obtain ⟨k,b,i,j,x,rfl,g,d⟩ := g
  rcases odd_or_even k with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · obtain ⟨q,r,rfl⟩ := cut_even (k := m) p
    exact (ih (Nat.lt_of_succ_le le) orig r).zero
  · exact raised_odd (k := m) g (fun h e => d h (by omega)) p

theorem Raise.keep (ih : Raise n) (p : Power turn k x y) (le : y.length ≤ n)
    (g : Level l x) : Level l y := by
  induction p with
  | refl => exact g
  | more h t ind =>
    have := power_size t
    exact ind le ((ih.lift h (by omega) g).lower (Nat.le_succ _))

theorem Raise.finish (ih : Raise n) (p : Power turn (k+1) x y) (le : y.length ≤ n)
    (g : Level 2 x) (l) : Level l y := by
  cases p with
  | more h t =>
    have := power_size t
    exact ih.keep t le ((ih.lift h (by omega) g).full _)

theorem Raise.paired (ih : Raise n) (p : inner (P x) y) (le : y.length ≤ n)
    (g : Level 0 x) : Level 2 y := by
  have orig := g
  obtain ⟨k,b,i,j,x,rfl,g,_⟩ := g
  rcases odd_or_even k with ⟨m,rfl⟩ | ⟨m,rfl⟩
  · obtain ⟨q,r,rfl⟩ := cut_even (k := m+1) p
    cases r with
    | pair f h =>
      have := inside h
      rw [List.length_cons] at le
      exact (ih.lift h (by omega) (ih (by omega) orig f)).zero
  · exact raised_pair_odd (k := m) g p

end Decidability.M4N2.Gliders.M7
