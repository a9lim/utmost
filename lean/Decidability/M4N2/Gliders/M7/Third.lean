import Decidability.M4N2.Gliders.M7.Cases

/-!
# A third odd run on M7

For a continuing output with a first run of two ones, the two
odd runs in the general shape theorem extend to three. Peeling
an initial 00 reduces the number of leading zeros in the output.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k : Nat} {x y z : Word}

theorem even_two_zeros (p : R turn (evenRun b x) y) : ∃ t, y = P t := by
  cases p with
  | one h =>
    obtain ⟨u,q,rfl⟩ := strip_ones (2*b+1) h
    cases b with
    | zero =>
      cases q with
      | odd => exact ⟨_,rfl⟩
      | even => exact ⟨_,rfl⟩
    | succ => exact ⟨_,rfl⟩

theorem frame_three (p : R turn (frame turn a b x) (zeros k (evenRun 0 y))) :
    ∃ i j m t, y = oddRun i (oddRun j (oddRun m t)) := by
  induction k generalizing a b x with
  | zero =>
    rcases peel p with ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,e⟩ <;> cases e
  | succ k ih =>
    rcases peel p with ⟨n,d,t,r,e⟩ | ⟨f,d,t,u,_,q,e⟩
    · obtain ⟨_,rfl,rfl⟩ := head_eq (m := 1) (c := n) e
      cases a with
      | zero =>
        obtain ⟨w,h⟩ := even_two_zeros (b := b) r
        cases h
      | succ a =>
        obtain ⟨i,j,v,rfl⟩ := frame_odd (a := a) (c := b) r
        exact ⟨_,_,_,_,rfl⟩
    · have h := (List.cons.inj e).2
      subst u
      exact ih q

theorem three (p : R turn (P x) (frame turn a 0 y)) :
    ∃ i j m t, y = oddRun i (oddRun j (oddRun m t)) := by
  rcases peel p with ⟨_,_,_,_,e⟩ | ⟨c,d,u,v,_,r,e⟩
  · cases e
  · have h := (List.cons.inj e).2
    subst v
    exact frame_three (k := 2*a+1) r

end Decidability.M4N2.Gliders.M7
