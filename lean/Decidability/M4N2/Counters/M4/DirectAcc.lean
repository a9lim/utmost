import Decidability.M4N2.Counters.M4.Entry

/-!
# All direct starts reduce to Three
-/

namespace Decidability.M4N2.Counters.M4

open Out Mode

variable {x y z u v w : Word} {i j k n : Nat} {r : Out}

def Jump (z w : Node) : Prop := Three w.1 w.2 z.1 z.2
abbrev Direct (i : Nat) (w : Word) := Acc (Step direct) (i,w)

theorem direct_zero (h : ∀ y, F 0 w 4 y → Direct 1 y) : Direct 0 w := by
  constructor
  rintro ⟨j,y⟩ p
  obtain ⟨rfl,_⟩ := p.direct_zero
  exact h _ (Seq.even (j:=2) p.2.2)

theorem direct_one (h : ∀ y, F 1 w 2 y → Direct 0 y)
    (q : ∀ y, F 1 w 4 y → Direct 1 y) : Direct 1 w := by
  constructor
  rintro ⟨j,y⟩ ⟨_,l,p⟩
  change j < 2 at l
  match j with
  | 0 => exact h _ (Seq.even (j:=1) p)
  | 1 => exact q _ (Seq.even (j:=2) p)
  | _+2 => exfalso; omega

theorem direct_plain (w) : Direct 1 (P w) :=
  direct_one (fun _ g => g.noPlain.elim) (fun _ g => g.noPlain.elim)

theorem direct_triple (p : Acc Jump (i,w)) : Direct 1 (U (X i w)) := by
  generalize e : (i,w) = z at p
  induction p generalizing i w with
  | intro z _ ih =>
    subst z
    apply direct_one (fun _ g => g.noTripleTwo.elim)
    intro y g
    rcases g.tripleFour with ⟨_,rfl⟩ | ⟨j,t,h,rfl⟩
    · exact direct_plain _
    · exact ih (j,t) h rfl

variable (term : ∀ z, Acc Jump z)
include term

theorem direct_exit (h : Exit w) : Direct 1 w := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · exact direct_plain _
  · exact direct_triple (term _)

theorem direct_zero_exit (h : Exit w) : Direct 0 w := by
  apply direct_zero
  intro y g
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · exact direct_exit term g.fourP
  · exact g.noZeroTripleFour.elim

theorem direct_pair (w) : Direct 1 (pair w) :=
  direct_one (fun _ g => direct_zero_exit term g.two_pair) (fun _ g => g.noPairFour.elim)

theorem direct_region (h : Region w) : Direct 1 w := by
  cases h with
  | plain => exact direct_plain _
  | @block j t =>
    cases j with
    | zero => exact direct_plain _
    | succ => exact direct_pair term _
  | triple => exact direct_triple (term _)

theorem direct_zero_all (w) : Direct 0 w := by
  apply direct_zero
  intro y g
  obtain ⟨_,_,p⟩ := g.zeroFour
  exact direct_region term p.two_region

theorem direct_all (z) : Acc (Step direct) z := by
  match z with
  | (0,w) => exact direct_zero_all term w
  | (1,w) =>
    apply direct_one (fun _ _ => direct_zero_all term _)
    intro y g
    rcases g.four_entry with h | ⟨_,rfl⟩
    · exact direct_region term h
    · exact direct_pair term _
  | (i+2,_) =>
    constructor
    intro z p
    have h : i+2 < 2 := p.1
    exfalso; omega

end Decidability.M4N2.Counters.M4
