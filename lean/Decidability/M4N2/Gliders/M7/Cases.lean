import Decidability.M4N2.Gliders.M7.Factor
import Decidability.M4N2.Gliders.M7.Skip

/-!
# The two remaining kinds of M7 words

If the last zero run has even length, use the factored operation.
If its length is odd, the only case to retain has at least four
initial zeros and exactly two ones in the first run.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {x y z : Word} {a b i j m : Nat}

theorem can_strip (p : R turn (P x) y) (q : R turn y z) :
    ∃ u v, R turn x u ∧ R turn u v ∧ y = O :: v := by
  obtain ⟨_,_,_,rfl⟩ := consecutive (by decide : turn ≠ plain) p q
  rcases peel p with ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,f,g,e⟩
  · cases e
  · exact ⟨_,_,f,g,e⟩

theorem covered_result (h : Covered x) : ∃ k t, R turn x (zeros (2*k+2) (I :: t)) := by
  obtain ⟨b,i,j,m,t,rfl⟩ := h
  match b with
  | 0 => exact ⟨i,_,two i j m t⟩
  | 1 => exact ⟨0,_,four i j m t⟩
  | k+2 => exact ⟨0,_,many k i j m t⟩

theorem covered_next (b i j m x) : ∃ t, R turn (runs (b+1) i j m x) t ∧ Covered t := by
  cases b with
  | zero => exact ⟨_,four i j m x,i,1,j,0,_,rfl⟩
  | succ k =>
    refine ⟨_,many k i j m x,?_⟩
    match k with
    | 0 => exact ⟨0,i,1,0,_,rfl⟩
    | 1 => exact ⟨0,0,i,0,_,rfl⟩
    | 2 => exact ⟨0,0,0,0,_,rfl⟩
    | _+3 => exact ⟨0,0,0,0,_,rfl⟩

theorem strip_blocked (a b i j m x)
    (p : R turn (oddPair (a+1) (b+1) i j (zeros (2*m) (I :: x))) y)
    (q : R turn y z) : False := by
  induction a generalizing y z with
  | zero =>
    obtain ⟨u,v,r,s,rfl⟩ := can_strip p q
    obtain ⟨t,h,c⟩ := covered_next b i j m x
    obtain rfl := dest r h
    obtain ⟨k,w,d⟩ := covered_result c
    obtain rfl := dest s d
    obtain ⟨n,t,e⟩ := domain q
    have := (zeros_unique (n := 2*k+3) e).1
    omega
  | succ a ih =>
    obtain ⟨_,_,r,s,_⟩ := can_strip p q
    exact ih r s

/-- The extra zeros are counted *after* the delimiter in oddPair. -/
def Residual : Prop :=
  (∀ a b i j m x, Acc Cross (oddPair a b i j (zeros (2*m+1) (I :: x)))) ∧
  (∀ a i j m x, Acc Cross (oddPair (a+1) 0 i j (zeros (2*m) (I :: x))))

theorem odd_or_even (k : Nat) : (∃ m, k = 2*m+1) ∨ ∃ m, k = 2*m := by
  induction k with
  | zero => exact .inr ⟨0,rfl⟩
  | succ k ih =>
    rcases ih with ⟨m,rfl⟩ | ⟨m,rfl⟩
    · exact .inr ⟨m+1,rfl⟩
    · exact .inl ⟨m,rfl⟩

theorem residual_iff : Residual ↔ Termination := by
  constructor
  · intro h
    apply outside_iff.mp
    intro a b i j t e
    constructor
    intro u p
    obtain ⟨_,_,r,_,_⟩ := p.2.2
    obtain ⟨k,x,rfl⟩ := needs_tail r.2
    rcases odd_or_even k with ⟨m,rfl⟩ | ⟨m,rfl⟩
    · exact (h.1 _ _ _ _ _ _).inv p
    cases a with
    | zero =>
      have d := (covered_iff _).mpr (show Covered (runs b i j m x) from ⟨_,_,_,_,_,rfl⟩)
      exact Bool.noConfusion (e.symm.trans d)
    | succ a =>
      cases b with
      | zero => exact (h.2 _ _ _ _ _).inv p
      | succ b =>
        obtain ⟨_,_,v,n,s,g,_⟩ := p
        constructor
        intro w q
        cases g with
        | done =>
          obtain ⟨_,_,f,_,_⟩ := q.2.2
          exact False.elim (strip_blocked a b i j m x s.2 f.2)
        | more f _ => exact False.elim (strip_blocked a b i j m x s.2 f.2)
  · intro h
    exact ⟨fun _ _ _ _ _ _ => compressFrom (h _ _ _) .done,
      fun _ _ _ _ _ => compressFrom (h _ _ _) .done⟩

theorem decided_of_residual (h : Residual) :
    MachineDecidedBy (TM.ofCode 4 2 255486813) (decider (residual_iff.mp h)) :=
  decided_of_termination _

end Decidability.M4N2.Gliders.M7
