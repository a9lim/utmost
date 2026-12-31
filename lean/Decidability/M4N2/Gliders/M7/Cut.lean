import Decidability.M4N2.Gliders.M7.Drift
import Decidability.M4N2.CDScan.Shape

/-!
# Cutting M7's glider family at the frontier

The remaining question concerns the two operations R and J on
finite words. It suffices to start at a positive even run of
zeros followed by a positive even run of ones and a zero.
-/

namespace Decidability.M4N2.Gliders.M7

open Decidability.M4N2.CDScan Variant Utmost

def oddEnd : Word → Bool
  | 1 :: 0 :: 1 :: _ => true
  | 1 :: 1 :: w => oddEnd w
  | _ => false

theorem end_ok (w) : oddEnd w = true ↔ ∃ j x, w = tail j x := by
  constructor
  · intro h
    induction w using oddEnd.induct with
    | case1 => exact ⟨0,_,rfl⟩
    | case2 _ ih =>
      obtain ⟨j,x,rfl⟩ := ih h
      exact ⟨j+1,x,rfl⟩
    | case3 => rw [oddEnd] at h <;> first | assumption | contradiction
  · rintro ⟨j,x,rfl⟩
    induction j with
    | zero => rfl
    | succ j ih => exact ih

def glide : Test
  | 0 :: 0 :: 1 :: 1 :: 1 :: 1 :: 0 :: 1 :: 1 :: 1 :: 0 :: x => oddEnd x
  | _ => false

theorem glide_iff (w) : glide w = true ↔ ∃ j x, w = key j x := by
  constructor
  · intro h
    unfold glide at h
    split at h
    · obtain ⟨j,x,rfl⟩ := (end_ok _).mp h
      exact ⟨j,x,rfl⟩
    · contradiction
  · rintro ⟨j,x,rfl⟩
    exact (end_ok _).mpr ⟨j,x,rfl⟩

theorem sound : Sound turn glide := by
  intro w h
  obtain ⟨j,x,rfl⟩ := (glide_iff w).mp h
  exact forever j x

abbrev Termination := OnFrames turn glide

def decider (h : Termination) := decideWith ((frames_iff (by decide : turn ≠ plain) _).mp h)

theorem decided_of_termination (h : Termination) :
    MachineDecidedBy (TM.ofCode 4 2 255486813) (decider h) :=
  decidedM7 _ sound

end Decidability.M4N2.Gliders.M7
