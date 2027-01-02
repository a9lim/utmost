import Decidability.M4N2.Gliders.M7.Handoff

/-!
# The shorter word for a third odd run on M7

Stripping the outer pairs and applying the two-ones rule gives
00 followed by a word shorter than the input by 2a+3. If the
power produces an uncovered word with two further returns, the
shorter word must reach its first odd output at exactly 2a+4.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m i j : Nat} {x y z u v : Word}

abbrev core (i j m : Nat) (x : Word) :=
  zeros (2*i) (body 1 j 0 (ones (2*m) (O :: x)))

theorem core_size (a i j m x) :
    (triple a i j m x).length = (core i j m x).length + (2*a+3) := by
  simp only [triple,core,oddPair,frame,body,oddRun,evenRun,length_zeros,length_ones,
    List.length_cons]
  omega

theorem core_power (p : R turn (triple a i j m x) y) :
    Power turn (a+1) (P (core i j m x)) y := by
  have e : triple a i j m x =
      zeros (2*(a+1)) (runs 0 i j 0 (ones (2*m) (O :: x))) := by
    unfold triple oddPair frame
    rw [show 2*(a+1)+2 = 2+2*(a+1) by omega,zeros_add]
    rfl
  rw [e,pairs] at p
  obtain ⟨_,f,g⟩ := p
  have r : R turn (runs 0 i j 0 (ones (2*m) (O :: x))) (P (core i j m x)) :=
    two i j 0 _
  obtain rfl := dest f r
  exact g

theorem core_safe (i j m x) : Safe (core i j m x) := by
  cases i with
  | zero =>
    intro y p h
    have r : R turn (core 0 j m x)
        (zeros 4 (H (ones (2*j) (O :: oddRun 0 (ones (2*m) (O :: x)))))) :=
      .one ((first _).shift 3)
    obtain rfl := dest p r
    obtain ⟨k,t,e⟩ := h
    have := (zeros_unique (n := 4) e).1
    exfalso
    omega
  | succ i => exact safe_frame i 1 _

theorem triple_level (h : m = 0 → ∀ u, x ≠ P u) : Level 3 (triple a i j m x) := by
  apply Mark.frame (k := a+1) (b := 0) (i := i) (j := j) (x := oddRun m x)
  have t : Third (oddRun m x) := ⟨_,_,rfl⟩
  refine ⟨fun _ => t,fun _ => .inl t,by omega,?_,by omega⟩
  intro _ _ u e
  cases m with
  | zero => exact h rfl u (List.cons.inj (List.cons.inj e).2).2
  | succ => cases e

theorem core_count (p : R turn (triple a i j m x) y) (q : R turn y z)
    (r : R turn z u) : Covered y ∨ Ends (2*a+4) (core i j m x) := by
  rcases predict (core_safe _ _ _ _) (core_power p) q with ⟨t,h,rfl⟩ |
    ⟨_,_,_,_,_,_,_,_,rfl⟩
  · rw [show 2*a+4 = 2+2*(a+1) by omega]
    exact .inr (h.finish (pair_ends q r))
  · exact .inl (rotate_covered _ _ _ _ _)

end Decidability.M4N2.Gliders.M7
