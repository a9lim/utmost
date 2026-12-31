import Utmost.Cell
import Decidability.M4N2.Counters.M4.Visits

/-!
# Reduction of M4 to two iterations on words

Induction on the unprocessed left half suffices for arbitrary starts.
At a blank with no further left input the proof uses the frontier lemma.
-/

namespace Decidability.M4N2.Counters.M4

open Utmost Out

structure Left (l : Word) : Prop where
  a : ∀ w, Settles (enter 0 l w)
  b : ∀ w, Settles (enter 1 l w)

theorem leftB {l} (a : ∀ w, Settles (enter 0 l w))
    (b : ∀ x, Settles (enter 1 l (pair x))) (w) : Settles (enter 1 (O :: l) w) := by
  obtain ⟨r, p⟩ := scans w
  have h : Settles (start (I :: l) w) := by
    cases r with
    | stop => exact p.sound _
    | a => exact Rank.reaches_of_reaches (p.sound _) (Rank.reaches_of_reaches ⟨1, by
        cases l <;> rfl⟩ (b _))
    | b => exact Rank.reaches_of_reaches (p.sound _) (Rank.reaches_of_reaches ⟨1, by
        cases l <;> rfl⟩ (a (O :: pair _)))
  exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ h

theorem left (h : Termination) (l : Word) : Left l := by
  induction l with
  | nil => exact ⟨escape, leftB escape (frontier h)⟩
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ⟨fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.a (O :: w)),
        leftB ih.a (fun _ => ih.b _)⟩
    · exact ⟨fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.b (I :: w)),
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.a (O :: w))⟩

theorem settles (h : Termination) (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (left h (i :: l)).a r
    · exact (left h (i :: l)).b r
    · obtain ⟨u, p⟩ := scans (i :: r)
      cases u with
      | stop => exact p.sound l
      | a => exact Rank.reaches_of_reaches (p.sound l) ((left h l).a _)
      | b => exact Rank.reaches_of_reaches (p.sound l) ((left h l).b _)
    · rcases bit i with rfl | rfl
      · match r with
        | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (sweepB (O :: l))
        | j :: r => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((left h (j :: O :: l)).b r)
      · exact ⟨1, rfl⟩

def decideWith (h : Termination) : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine (settles h)

theorem code_eq : machine.code = 673166935 := by decide +kernel

theorem decided_of_termination (h : Termination) :
    MachineDecidedBy (TM.ofCode 4 2 673166935) (decideWith h) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches machineClosed_check (settles h)

end Decidability.M4N2.Counters.M4
