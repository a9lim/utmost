import Decidability.M4N2.Narrow.N50.Stack

/-! # Decision of #50 by induction on the remaining input word -/

namespace Decidability.M4N2.Narrow.N50

open Utmost DScan Stack

theorem readOne (p) : ∃ s, Takes p s one := by
  cases p with
  | any => exact ⟨any, fun _ _ => trivial⟩
  | A => exact ⟨t A, fun _ h => done h⟩
  | B => exact ⟨e A, fun _ h => again (pairRun (fun _ g => again_pair g 1) h)⟩
  | f p => exact ⟨t p, fun _ h => h⟩
  | t p =>
    obtain ⟨s, a, _⟩ := blockCost p
    exact ⟨e s, fun _ h => pairRun a h⟩
  | e p => exact ⟨f p, fun _ h => h⟩
  | q p => exact ⟨any, fun _ _ => trivial⟩

/-- An empty input can still return 11. From 11 only a pending
T needs a fresh test on 11, and its context has smaller cost. -/
theorem endPair (p) : Test p [I,I] := by
  cases p with
  | any => trivial
  | A => exact .stop (fun _ => ⟨0, rfl⟩)
  | B => exact again_pair (.next passNil (.stop (fun _ => ⟨0, rfl⟩))) 0
  | f p => exact .inl (fun _ => ⟨0, rfl⟩)
  | t p =>
    obtain ⟨s, a, b⟩ := blockCost p
    exact triple a (.inr ⟨_, passNil, endPair s⟩)
  | e p => exact .inl stopI
  | q p => trivial
termination_by cost p
decreasing_by simp only [cost]; omega

theorem empty (p) : Test p [] := by
  cases p with
  | any | e | q => trivial
  | A => exact .next passNil (endPair A)
  | B => exact .stop stopI
  | f p => exact .inr ⟨_, passNil, endPair p⟩
  | t p => exact .inl stopI

theorem total (w : Word) (p) : Test p w := by
  induction w generalizing p with
  | nil => exact empty p
  | cons j w ih =>
    rcases bit j with rfl | rfl
    · obtain ⟨_, a, _⟩ := zeroCost p
      exact a _ (ih _)
    · obtain ⟨_, a⟩ := readOne p
      exact a _ (ih _)

theorem terminates (w) : Done I w := total w A

def decider : Fin 4 → Tape 2 → Bool := decideWith terminates

theorem decided : MachineDecidedBy (TM.ofCode 4 2 842973857) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_of_done terminates

end Decidability.M4N2.Narrow.N50
