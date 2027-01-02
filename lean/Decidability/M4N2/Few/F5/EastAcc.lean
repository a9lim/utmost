import Decidability.M4N2.Few.F5.EastProject
import Decidability.M4N2.Few.F5.EastVisit
import Decidability.M4N2.Few.F5.Decided

/-!
# Termination at the right frontier of #5

The block iteration is equivalent to termination of all blank-frontier
visits. This includes tapes with no complete blocks at the outset.
-/

namespace Decidability.M4N2.Few.F5.East

open Utmost Letter Exit

variable {p x : Letters} {e : Exit Letters}

theorem visits (all : ∀ p, Acc Next p) (r) : ∀ p, Acc Visit (pack r p) := by
  induction r using WellFounded.induction (measure cost).wf with
  | h r ih =>
    intro p
    induction all p with
    | intro p _ ig =>
      constructor
      intro x s
      rcases s.project with a | ⟨y, g, rfl⟩
      · obtain ⟨q, w, rfl, lt⟩ := a
        exact ih w lt q
      · exact ig y g

theorem G.scan (h : G p x) (r) : Scan (slide (zero (pack r p))) (b (pack r x)) := by
  have move {w t} (s : Scan (slide w) t) : Scan (slide (zero w)) (M t) :=
    Scan.again Scan.first s
  induction h with
  | last => exact move (move (Scan.pass Scan.both))
  | more _ ih => exact move (move ih)

theorem Scan.up {w u t} (s : Scan w u) (p : Pass u t) : Scan (Z w) t := by
  cases p with
  | pass => exact s.pass
  | again g => exact s.again g

theorem F.scan (h : F p e) (r) : Scan (pack r p) (e.map (pack r)) := by
  induction h using F.rec (motive_2 := fun u t _ =>
      Pass (u.map (pack r)) (t.map (pack r))) with
  | glide g => exact g.scan r
  | xxx _ _ _ a b c => exact (a.up b).up c
  | xxy _ _ _ a b c =>
    rw [Exit.map_m] at c
    exact (a.up b).merge.up c
  | pass => exact .pass
  | again _ g =>
    rw [Exit.map_m]
    exact .again g

theorem termination_iff : (∀ w, Acc Visit w) ↔ (∀ p, Acc Next p) := by
  constructor
  · intro all p
    have lift {w} (h : Acc Visit w) : ∀ p, w = pack [] p → Acc Next p := by
      induction h with
      | intro w _ ih =>
        intro p eq
        subst w
        exact .intro _ fun x g => ih (pack [] x) (g.scan []) x rfl
    exact lift (all _) p rfl
  · exact fun all w => visits all w []

def decider (all : ∀ p, Acc Next p) : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine (settles (termination_iff.mpr all))

theorem code_decided (all : ∀ p, Acc Next p) :
    MachineDecidedBy (TM.ofCode 4 2 3762747870) (decider all) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches machineClosed_check (settles (termination_iff.mpr all))

end Decidability.M4N2.Few.F5.East
