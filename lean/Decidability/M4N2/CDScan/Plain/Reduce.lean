import Decidability.M4N2.CDScan.Plain.Dual

/-!
# Either monochromatic iteration suffices for #33
-/

namespace Decidability.M4N2.CDScan.Plain

open Decidability.M4N2.CDScan Variant Utmost

open Kind

def Edge (k : Kind) (y x : Word) : Prop := Move k x y
def Ends (k : Kind) := ∀ x, Acc (Edge k) x
abbrev Step := Next plain (fun _ => false)
abbrev Termination := Remaining plain (fun _ => false)

variable {x : Word}

theorem up_of_down_pair (p : Acc (Edge down) (P x)) : Acc (Edge up) x := by
  suffices ∀ w, Acc (Edge down) w → ∀ v, w = P v → Acc (Edge up) v from
    this _ p _ rfl
  intro w h
  induction h with
  | intro w _ ih =>
    rintro v rfl
    constructor
    intro y f
    constructor
    intro z g
    exact ih _ (Move.twice f g) _ rfl

theorem down_pair_of_up (p : Acc (Edge up) x) : Acc (Edge down) (P x) := by
  suffices Acc (Edge down) (P x) ∧ (∀ y, Up x y → Acc (Edge down) (P y)) from this.1
  induction p with
  | intro x _ ih =>
    refine ⟨?_,fun _ g => (ih _ g).1⟩
    constructor
    intro y f
    constructor
    intro z g
    obtain ⟨_,_,rfl,u,v⟩ := keep_pair f g
    exact ((ih _ u).2 _ v).inv g

theorem dual_iff : Ends up ↔ Ends down := by
  constructor
  · intro h x
    constructor
    intro y p
    constructor
    intro z q
    constructor
    intro t r
    obtain ⟨_,rfl⟩ := enter_pair (Move.frame p) q r
    exact (down_pair_of_up (h _)).inv r
  · exact fun h x => up_of_down_pair (h _)

theorem term_of_up (p : Acc (Edge up) x) : Acc Step x := by
  induction p with
  | intro x _ ih =>
    constructor
    intro y f
    constructor
    intro z g
    exact (ih _ (up_iff.mpr ⟨f.2,return_even g.2⟩)).inv g

theorem up_of_term (p : Acc Step x) : Acc (Edge up) x := by
  induction p with
  | intro x _ ih => exact .intro _ fun _ g => ih _ ⟨rfl,up_return g⟩

theorem termination_iff : Termination ↔ Ends up :=
  ⟨fun h x => up_of_term (h x),fun h x => term_of_up (h x)⟩

def decider (h : Ends down) := decideWith (termination_iff.mpr (dual_iff.mpr h))

theorem decided_of_down (h : Ends down) :
    MachineDecidedBy (TM.ofCode 4 2 255152729) (decider h) :=
  decided33 _

end Decidability.M4N2.CDScan.Plain
