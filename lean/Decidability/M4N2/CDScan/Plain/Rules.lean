import Decidability.M4N2.CDScan.Shape

/-!
# Two kinds of scan on #33

Keep words with an even initial run of zeros followed by a one.
An up step is a frontier return whose result stays in this set.
A down step is an up step with an extra input one. They have
disjoint domains and give a recursion on the blocks 1, 00 and 10.
-/

namespace Decidability.M4N2.CDScan.Plain

open Variant Out

inductive Even : Word → Prop where
  | one : Even (I :: x)
  | pair : Even x → Even (P x)

/-- Replace the initial 2k zeros and a one by 2k+2 ones and a zero. -/
inductive Flip : Word → Word → Prop where
  | one : Flip (I :: x) (H x)
  | pair : Flip x y → Flip (P x) (I :: I :: y)

inductive Kind where
  | up | down

open Kind

inductive Move : Kind → Word → Word → Prop where
  | base : Flip x y → Move down (T x) (I :: I :: y)
  | lift : Move down x y → Move up (I :: x) y
  | lower : Move up x y → Move down (I :: x) (P y)
  | wrap : Move down x y → Flip y z → Move down (P x) z
  | next : Move up x y → Move down y z → Move up (P x) z
  | twice : Move up x y → Move up y z → Move down (P x) (P z)

abbrev Up := Move up
abbrev Down := Move down

variable {x y z : Word} {k : Kind}

theorem Even.disjoint (p : Even x) : ¬ Even (O :: x) := by
  induction p with
  | one => intro q; cases q
  | pair _ ih => intro q; cases q with | pair g => exact ih g

theorem Even.form (p : Even x) : ∃ n w, x = zeros (2*n) (I :: w) := by
  induction p with
  | one => exact ⟨0,_,rfl⟩
  | pair _ ih =>
    obtain ⟨n,w,rfl⟩ := ih
    exact ⟨n+1,w,rfl⟩

theorem Flip.even (p : Flip x y) : Even x ∧ Even y := by
  induction p with
  | one => exact ⟨.one,.one⟩
  | pair _ ih => exact ⟨.pair ih.1,.one⟩

theorem Flip.eval (p : Flip x y) : Eval plain (O :: x) (a y) := by
  induction p with
  | one => exact .hit
  | pair _ ih => exact .pass ih

theorem Flip.unique (p : Flip x y) (q : Flip x z) : y = z :=
  Out.a.inj (p.eval.unique q.eval)

theorem Even.flip (p : Even x) : ∃ y, Flip x y := by
  induction p with
  | one => exact ⟨_,.one⟩
  | pair _ ih =>
    obtain ⟨_,f⟩ := ih
    exact ⟨_,.pair f⟩

theorem Move.even (p : Move k x y) : Even x ∧ Even y := by
  induction p with
  | base => exact ⟨.one,.one⟩
  | lift _ h => exact ⟨.one,h.2⟩
  | lower _ h => exact ⟨.one,.pair h.2⟩
  | wrap _ f h => exact ⟨.pair h.1,f.even.2⟩
  | next _ _ h g => exact ⟨.pair h.1,g.2⟩
  | twice _ _ h g => exact ⟨.pair h.1,.pair g.2⟩

end Decidability.M4N2.CDScan.Plain
