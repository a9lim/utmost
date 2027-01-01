import Decidability.M4N2.Gliders.M7.Predict

/-!
# Returning from a covered streak

Only the two-ones rule can lead out of a streak, and it always
produces a run of four ones. Thus at level three only the single
family is needed once a covered word has occurred.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

variable {a b k n m i j : Nat} {x y z u v : Word}

def Singles : Prop := ∀ a i x, Acc Step (single a i x)

theorem covered_exit (p : Streak n x y) (c : Covered x) (e : covered y = false) :
    ∃ a i j t, y = oddPair a 1 i j t := by
  induction p with
  | done =>
    have h := (covered_iff _).mpr c
    exact False.elim (Bool.noConfusion (e.symm.trans h))
  | @more b i j m x y z n r s ih =>
    cases n with
    | zero =>
      cases s
      cases b with
      | zero => exact ⟨i,j,m,x,dest r.2 (two _ _ _ _)⟩
      | succ b =>
        obtain ⟨t,f,g⟩ := covered_next b i j m x
        obtain rfl := dest r.2 f
        exact False.elim (Bool.noConfusion (e.symm.trans ((covered_iff _).mpr g)))
    | succ n =>
      apply ih _ e
      cases s
      exact ⟨_,_,_,_,_,rfl⟩

theorem Level.mark (g : Level n (oddPair a b i j x)) : Mark n b i j x := by
  obtain ⟨k,c,m,d,t,e,h,_⟩ := g
  obtain ⟨_,rfl,u⟩ := head_eq (k := 2*a+2) (m := k+1) (b := b) (c := c) e
  obtain ⟨f,s⟩ := ones_unique u
  obtain ⟨l,rfl⟩ := ones_unique s
  obtain rfl : i = m := by omega
  obtain rfl : j = d := by omega
  exact h

theorem after_covered (h : Singles) (c : Covered x) (g : Level 3 x) : Acc Step x := by
  apply restore
  intro n y p e
  have f := g.streak p
  obtain ⟨a,i,j,t,rfl⟩ := covered_exit p c e
  have m := f.mark
  constructor
  intro z q
  obtain ⟨k,x,rfl⟩ := needs_tail q.2
  rcases odd_or_even k with ⟨b,rfl⟩ | ⟨b,rfl⟩
  · rcases m.pair (by decide) with ⟨_,_,d⟩ | ⟨_,rfl⟩
    · cases d
    cases b with
    | zero => exact (h a i x).inv q
    | succ b => exact False.elim (m.last (by decide) rfl rfl _ rfl)
  · cases a with
    | zero =>
      have d := (covered_iff _).mpr (show Covered (runs 1 i j b x) from ⟨_,_,_,_,_,rfl⟩)
      exact False.elim (Bool.noConfusion (e.symm.trans d))
    | succ a =>
      constructor
      intro u r
      exact False.elim (strip_blocked a 0 i j b x q.2 r.2)

end Decidability.M4N2.Gliders.M7
