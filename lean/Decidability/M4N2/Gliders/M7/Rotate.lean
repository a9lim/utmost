import Decidability.M4N2.Gliders.M7.Count

/-!
# The two effects of J on a leading pair of zeros

It normally preserves the pair and takes two R steps on the
suffix. An odd count on the first step rotates the parameters into
a covered word. An odd count on the second step gives an odd count
on the result, ruling out any further R even after more powers.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m i j : Nat} {x y z u v : Word}

abbrev uneven (a b i j : Nat) (x : Word) := zeros (2*a+1) (body b i j x)

abbrev rotate (a b i j : Nat) (x : Word) := oddPair 0 a b i (oddRun j x)

def Safe (w : Word) := ∀ {y}, R turn w y → Off y → Level 0 y

theorem safe_frame (a b x) : Safe (frame turn a b x) :=
  fun p _ => Level.of_frame p

theorem safe_result (p : R turn x y) : Safe y := by
  intro u q _
  obtain ⟨a,b,t,rfl⟩ := consecutive (by decide : turn ≠ plain) p q
  exact Level.of_frame q

theorem rotate_covered (a b i j t) : Covered (rotate a b i j t) :=
  ⟨a,b,i,0,ones (2*j) (O :: t),rfl⟩

theorem end_power (c : Covered x) (p : Power turn k x y) (q : R turn y z) : k = 0 := by
  cases p with
  | refl => rfl
  | more h s =>
    obtain ⟨a,t,f⟩ := covered_result c
    obtain rfl := dest (.one h) (.one (.even f))
    exact False.elim ((Off.power ⟨a+1,t,rfl⟩ s).stop q)

theorem rotate_one (r : R turn x (uneven a b i j u)) : inner (P x) (rotate a b i j u) :=
  .even (.pair r (.odd a _))

theorem rotate_of_off (g : Safe x) (r : R turn x y) (d : Off y) :
    ∃ a b i j t, y = uneven a b i j t := by
  obtain ⟨k,b,i,j,t,rfl,_⟩ := g r d
  obtain ⟨a,u,e⟩ := d
  have he := (zeros_unique (n := k+1) e).1
  exact ⟨a,b,i,j,t,by rw [he]⟩

theorem rotate_cases (g : Safe x) (h : inner (P x) y) (p : R turn (P x) z) :
    (∃ u v, R turn x u ∧ R turn u v ∧ y = P v) ∨
    (∃ a b i j t, R turn x (uneven a b i j t) ∧ y = rotate a b i j t) := by
  have e₀ := dest (.one h) (.one (.even p))
  subst y
  rcases peel p with ⟨k,c,t,f,e⟩ | ⟨_,_,_,_,r,s,e⟩
  · obtain ⟨a,b,i,j,t,d⟩ := rotate_of_off g f ⟨k,_,rfl⟩
    rw [d] at f
    exact .inr ⟨_,_,_,_,_,f,dest (.one (.even p)) (.one (rotate_one f))⟩
  · exact .inl ⟨_,_,r,s,congrArg (O :: ·) e⟩

end Decidability.M4N2.Gliders.M7
