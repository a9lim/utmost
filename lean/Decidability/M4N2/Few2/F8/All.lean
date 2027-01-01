import Decidability.M4N2.Few2.F8.Tape
import Utmost.Cell

/-!
# All starting states and all finite tapes for #8

A left half is ready if every return in A, B or C can be
settled, regardless of the right word. At a blank left end
all three halt within three transitions.
-/

namespace Decidability.M4N2.Few2.F8

open Out Utmost

def Ready (l : Word) : Prop :=
  ∀ x, Settles (left 0 l x) ∧ Settles (left 1 l x) ∧ Settles (left 2 l x)

variable {l : Word}

theorem Ready.finish (r : Ready l) (h : Total) (w) : Settles (scan w l) := by
  obtain ⟨t,p⟩ := h w
  apply p.sound
  cases t with
  | stop => trivial
  | a => exact (r _).1
  | b => exact (r _).2.1
  | c => exact (r _).2.2

theorem Ready.blank (r : Ready l) : Ready (O :: l) := by
  intro x
  exact ⟨⟨1,rfl⟩,Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (r (I :: x)).2.2,
    Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (r (I :: x)).1⟩

theorem ready (h : Total) (l : Word) : Ready l := by
  induction l with
  | nil => exact fun _ => ⟨⟨1,rfl⟩,⟨3,rfl⟩,⟨2,rfl⟩⟩
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ih.blank
    intro x
    exact ⟨Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih (I :: x)).2.1,
      Rank.reaches_of_reaches ⟨1,by cases x <;> rfl⟩ (ih.blank.finish h x),
      Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih (O :: x)).2.2⟩

theorem settles (h : Total) (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,w⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (ready h (i :: l) w).1
    · exact (ready h (i :: l) w).2.1
    · exact (ready h (i :: l) w).2.2
    · exact (ready h l).finish h (i :: w)

def decider (h : Total) := decideByStop machine walk (settles h)

theorem code_eq : machine.code = 257707655 := by decide +kernel

theorem code_decided_of_total (h : Total) :
    MachineDecidedBy (TM.ofCode 4 2 257707655) (decider h) := by
  rw [← code_eq,TM.ofCode_code]
  exact machineDecidedBy_of_stop walk_sound _

end Decidability.M4N2.Few2.F8
