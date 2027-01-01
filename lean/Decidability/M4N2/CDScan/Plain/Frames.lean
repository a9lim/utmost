import Decidability.M4N2.CDScan.Plain.Pairs

/-!
# Every pair of consecutive down steps keeps the initial 00

The exception at the first step is an input starting with 1.
Once the input begins with 00, leaving it for a word starting
with 1 prevents another down step.
-/

namespace Decidability.M4N2.CDScan.Plain

open Decidability.M4N2.CDScan Variant Utmost

open Kind

def Frame (x : Word) : Prop := ∃ n w, x = zeros (2*n) (I :: I :: w)

variable {x y z : Word} {k : Kind}

theorem Frame.pair (p : Frame x) : Frame (P x) := by
  obtain ⟨n,w,rfl⟩ := p
  exact ⟨n+1,w,rfl⟩

theorem Flip.frame (p : Flip x y) : Frame y := by
  cases p <;> exact ⟨0,_,rfl⟩

theorem Move.frame (p : Move k x y) : Frame y := by
  induction p with
  | base => exact ⟨0,_,rfl⟩
  | lift _ h => exact h
  | lower _ h => exact h.pair
  | wrap _ f _ => exact f.frame
  | next _ _ _ h => exact h
  | twice _ _ _ h => exact h.pair

theorem down_ones (p : Down (I :: I :: x) y) : ∃ t, Down x t ∧ y = P t := by
  cases p with
  | lower g => exact ⟨_,down_iff.mpr g,rfl⟩

theorem no_down (p : Frame x) (q : Flip x y) (r : Down y z) : False := by
  obtain ⟨n,t,rfl⟩ := p
  induction n generalizing y z with
  | zero =>
    change Flip (I :: I :: t) y at q
    cases q
    obtain ⟨_,g,_⟩ := down_ones r
    have e := g.even.1
    cases e
  | succ n ih =>
    change Flip (P (zeros (2*n) (I :: I :: t))) y at q
    cases q with
    | pair f =>
      obtain ⟨_,g,_⟩ := down_ones r
      exact ih g f

theorem keep_pair (p : Down (P x) y) (q : Down y z) :
    ∃ t u, y = P u ∧ Up x t ∧ Up t u := by
  cases p with
  | wrap g h => exact False.elim (no_down g.frame h q)
  | twice g h => exact ⟨_,_,rfl,g,h⟩

theorem enter_pair (f : Frame x) (p : Down x y) (q : Down y z) : ∃ t, y = P t := by
  obtain ⟨n,t,rfl⟩ := f
  cases n with
  | zero =>
    obtain ⟨_,_,e⟩ := down_ones p
    exact ⟨_,e⟩
  | succ =>
    obtain ⟨_,_,e,_⟩ := keep_pair p q
    exact ⟨_,e⟩

end Decidability.M4N2.CDScan.Plain
