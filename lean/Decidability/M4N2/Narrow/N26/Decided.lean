import Utmost.Cell
import Decidability.M4N2.Narrow.N26.Frontier

/-!
# All states and finite tapes of #26

B, C and D advance over each 1 or halt. B on a zero launches
a scan with a 1 waiting, so the scan and the step on that 1
together consume one cell of the unprocessed right half.
-/

namespace Decidability.M4N2.Narrow.N26

open Utmost Out

structure Right (r : Word) : Prop where
  b : ∀ l, Settles (enter 1 l r)
  c : ∀ l, Settles (enter 2 l r)
  d : ∀ l, Settles (enter 3 l r)

theorem rightNil : Right [] :=
  ⟨frontier, fun l => Rank.reaches_of_reaches ⟨2, rfl⟩ (frontier (Z l)),
    fun l => Rank.reaches_of_reaches ⟨1, rfl⟩ (frontier (I :: l))⟩

theorem Right.finish {r} (h : Right r) (w) : Settles (start w r) := by
  obtain ⟨u, p⟩ := scans w
  cases u with
  | stop => exact p.sound r
  | b => exact Rank.reaches_of_reaches (p.sound r) (h.b _)
  | c => exact Rank.reaches_of_reaches (p.sound r) (h.c _)
  | d => exact Rank.reaches_of_reaches (p.sound r) (h.d _)

theorem Right.one {r} (h : Right r) : Right (I :: r) :=
  ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.c (O :: l)),
    fun _ => ⟨1, rfl⟩,
    fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (O :: l))⟩

theorem Right.zero {r} (h : Right r) : Right (O :: r) :=
  ⟨fun l => Rank.reaches_of_reaches (launch l r) (h.one.finish l),
    fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.d (I :: l)),
    fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.b (I :: l))⟩

theorem right (r) : Right r := by
  induction r with
  | nil => exact rightNil
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · exact ih.zero
    · exact ih.one

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (right r).finish (i :: l)
    · exact (right (i :: r)).b l
    · exact (right (i :: r)).c l
    · exact (right (i :: r)).d l

def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine settles

theorem code_eq : machine.code = 472056025 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 472056025) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches machineClosed_check settles

end Decidability.M4N2.Narrow.N26
