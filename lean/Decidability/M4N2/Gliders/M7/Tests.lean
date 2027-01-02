import Decidability.M4N2.Gliders.M7.Single

/-!
# M7 reduced to two tests on strictly shorter words

Both tests have a prescribed finite number of returns, even
though the unrestricted iteration is still open. In the first
test the restriction is needed only for a positive value of a.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

def SingleTest (a i : Nat) (x : Word) : Prop :=
  a = 0 ∨ ∃ t, Probe i x t ∧ (Ends (2*a) t ∨ Ends (2*a+3) t)

def TripleTest (a i j m : Nat) (x : Word) : Prop :=
  (m = 0 → ∀ u, x ≠ P u) ∧ Allowed i j m x ∧ Ends (2*a+4) (core i j m x)

def Tested : Prop :=
  (∀ a i x, SingleTest a i x → Acc Step (single a i x)) ∧
  (∀ a i j m x, TripleTest a i j m x → Acc Step (triple a i j m x))

theorem Tested.singles (h : Tested) : Singles := by
  intro a i x
  constructor
  intro y p
  constructor
  intro z q
  constructor
  intro u r
  exact (((h.1 a i x (single_count p.2 q.2 r.2)).inv p).inv q).inv r

theorem tested_iff : Tested ↔ Termination := by
  constructor
  · intro h
    apply narrow_iff.mp
    refine ⟨fun a i x => compressFrom (h.singles a i x) .done,?_⟩
    intro a i j m x d
    refine compressFrom ?_ .done
    constructor
    intro y p
    constructor
    intro z q
    constructor
    intro u r
    rcases core_count p.2 q.2 r.2 with c | f
    · have g := ((triple_level d).next p.2).lower (by decide : 3 ≤ 4)
      exact ((after_covered h.singles c g).inv q).inv r
    · have e := allowed_core p.2 q.2 f d
      exact (((h.2 a i j m x ⟨d,e,f⟩).inv p).inv q).inv r
  · intro h
    exact ⟨fun _ _ _ _ => h _ _ _,fun _ _ _ _ _ _ => h _ _ _⟩

theorem decided_of_tested (h : Tested) :
    MachineDecidedBy (TM.ofCode 4 2 255486813) (decider (tested_iff.mp h)) :=
  decided_of_termination _

end Decidability.M4N2.Gliders.M7
