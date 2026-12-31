import Utmost.Cell
import Decidability.M4N2.Narrow.N31.Frontier

/-!
# All states and finite tapes of #31

Process the unexamined left half one cell at a time in B, C
and D, using the right scan in B on zero. From A, first cross
the initial string of zeros in the left half.
-/

namespace Decidability.M4N2.Narrow.N31

open Utmost Phase Out

structure Left (l : Word) : Prop where
  b : ∀ r, Settles (exit 1 l r)
  c : ∀ r, Settles (exit 2 l r)
  d : ∀ r, Settles (exit 3 l r)

theorem leftNil : Left [] :=
  ⟨frontier, fun r => Rank.reaches_of_reaches ⟨2, rfl⟩ (frontier (I :: I :: r)),
    fun r => Rank.reaches_of_reaches ⟨1, rfl⟩ (frontier (I :: r))⟩

theorem Left.finish {l} (h : Left l) (r) : Settles (exit 1 (O :: l) r) := by
  obtain ⟨u, p⟩ := scans r
  cases u with
  | stop => exact p.sound l
  | ret q =>
    cases q with
    | b => exact Rank.reaches_of_reaches (p.sound l) (h.b _)
    | c => exact Rank.reaches_of_reaches (p.sound l) (h.c _)
    | d => exact Rank.reaches_of_reaches (p.sound l) (h.d _)

theorem Left.zero {l} (h : Left l) : Left (O :: l) :=
  ⟨h.finish,
    fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.d (I :: r)),
    fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.b (I :: r))⟩

theorem Left.one {l} (h : Left l) : Left (I :: l) :=
  ⟨fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.c (O :: r)),
    fun _ => ⟨1, rfl⟩,
    fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (h.d (O :: r))⟩

theorem left (l) : Left l := by
  induction l with
  | nil => exact leftNil
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ih.zero
    · exact ih.one

theorem stateA (l r) : Settles (exit 0 l r) := by
  induction l generalizing r with
  | nil => exact escape r
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih (O :: r))
    match r with
    | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((left (O :: O :: l)).b [])
    | j :: r => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((left (j :: O :: l)).b r)

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact stateA (i :: l) r
    · exact (left (i :: l)).b r
    · exact (left (i :: l)).c r
    · exact (left (i :: l)).d r

def decider : Fin 4 → Tape 2 → Bool := decideByStop machine perpetual settles

theorem code_eq : machine.code = 573931921 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 573931921) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound settles

end Decidability.M4N2.Narrow.N31
