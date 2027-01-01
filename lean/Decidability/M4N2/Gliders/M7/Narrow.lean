import Decidability.M4N2.Gliders.M7.Raise

/-!
# The two narrower families of M7 inputs
After four returns and deleting covered streaks, the unresolved
cases are a single extra zero after the pair, or a third odd run
with at least four leading zeros and just two leading ones.
In the latter case the shortest third run excludes 00 after it.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

abbrev single (a i : Nat) (x : Word) := oddPair a 1 i 0 (O :: I :: x)

abbrev triple (a i j m : Nat) (x : Word) :=
  oddPair (a+1) 0 i j (oddRun m x)

def Narrow : Prop :=
  (∀ a i x, Acc Cross (single a i x)) ∧
  (∀ a i j m x, (m = 0 → ∀ u, x ≠ P u) → Acc Cross (triple a i j m x))

variable {a b k i j m : Nat} {x y z : Word}

theorem even_end (h : Narrow) (e : covered (oddPair a b i j (zeros (2*m) (I :: x))) = false)
    (g : Mark 3 b i j (zeros (2*m) (I :: x))) :
    Acc Cross (oddPair a b i j (zeros (2*m) (I :: x))) := by
  cases a with
  | zero =>
    have p := (covered_iff _).mpr (show Covered (runs b i j m x) from ⟨_,_,_,_,_,rfl⟩)
    exact False.elim (Bool.noConfusion (e.symm.trans p))
  | succ a =>
    cases b with
    | zero =>
      obtain ⟨k,t,f⟩ := g.third rfl
      rw [f] at g ⊢
      apply h.2 a i j k t
      rintro rfl u rfl
      exact g.second (by decide) rfl u rfl
    | succ b =>
      constructor
      rintro u ⟨_,_,v,n,s,g,_⟩
      constructor
      intro w q
      obtain ⟨_,_,f,_,_⟩ := q.2.2
      cases g with
      | done => exact False.elim (strip_blocked a b i j m x s.2 f.2)
      | more p _ => exact False.elim (strip_blocked a b i j m x s.2 p.2)

theorem narrow_cross (h : Narrow) (g : Mark 3 b i j x)
    (e : covered (oddPair a b i j x) = false) : Acc Cross (oddPair a b i j x) := by
  rcases g.pair (by decide) with ⟨m,u,rfl⟩ | ⟨rfl,rfl⟩
  · exact even_end (a := a) (b := b) (i := i) (j := j) (m := 0)
      (x := ones (2*m) (O :: u)) h e g
  · constructor
    intro w p
    obtain ⟨_,_,r,_,_⟩ := p.2.2
    obtain ⟨n,u,rfl⟩ := needs_tail r.2
    rcases odd_or_even n with ⟨m,rfl⟩ | ⟨m,rfl⟩
    · cases m with
      | zero => exact (h.1 a i u).inv p
      | succ m => exact False.elim (g.last (by decide) rfl rfl _ rfl)
    · exact (even_end h e g).inv p

theorem narrow_iff : Narrow ↔ Termination := by
  constructor
  · intro h a b t
    constructor
    intro w s
    constructor
    intro y p
    constructor
    intro u q
    constructor
    intro v r
    have g := (((Level.of_pair s.2 p.2).next p.2).next q.2).next r.2
    apply restore
    intro n z d e
    constructor
    intro u f
    obtain ⟨a,b,i,j,t,rfl,m⟩ := (g.streak d).open_pair f.2
    exact (expand (narrow_cross h m e) e).inv f
  · intro h
    exact ⟨fun _ _ _ => compressFrom (h _ _ _) .done,
      fun _ _ _ _ _ _ => compressFrom (h _ _ _) .done⟩

theorem decided_of_narrow (h : Narrow) :
    MachineDecidedBy (TM.ofCode 4 2 255486813) (decider (narrow_iff.mp h)) :=
  decided_of_termination _

end Decidability.M4N2.Gliders.M7
