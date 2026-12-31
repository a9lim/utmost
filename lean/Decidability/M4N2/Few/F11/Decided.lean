import Decidability.M4N2.Few.F11.Tape
import Decidability.M4N2.Few.F11.Total
import Decidability.M4N2.Few.F11.Tail
import Utmost.Cell

/-!
# Reduction of #11 on all states and finite tapes

Use the left scan to return from D. In B and C recurse on the
number of unexamined cells to the right.
-/

namespace Decidability.M4N2.Few.F11

open Utmost Out

structure Right (r : Word) : Prop where
  b : ∀ l, Settles (exit 1 l r)
  c : ∀ l, Settles (exit 2 l r)

theorem Right.zero {r} (h : Right r) : Right (O :: r) :=
  ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.c (I :: l)),
    fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (h.b (I :: l))⟩

theorem Right.d {r} (h : Right r) (ht : Total) (l) : Settles (enter 3 l r) := by
  match l with
  | [] => exact Rank.reaches_of_reaches ⟨3, by cases r <;> rfl⟩ (h.c [I,I])
  | i :: l =>
    rcases bit i with rfl | rfl
    · match l with
      | [] => exact Rank.reaches_of_reaches ⟨3, by cases r <;> rfl⟩ (h.c [I,I])
      | j :: l =>
        rcases bit j with rfl | rfl
        · exact Rank.reaches_of_reaches ⟨3, by cases r <;> rfl⟩ (h.c (I :: I :: l))
        · exact Rank.reaches_of_reaches ⟨3, by cases r <;> rfl⟩ (h.b (I :: O :: l))
    match l with
    | [] => exact ⟨2, rfl⟩
    | j :: l =>
      rcases bit j with rfl | rfl
      · exact ⟨2, rfl⟩
      obtain ⟨u, p⟩ := ht l
      cases u with
      | stop => exact p.sound r
      | b => exact Rank.reaches_of_reaches (p.sound r) (h.b _)
      | c => exact Rank.reaches_of_reaches (p.sound r) (h.c _)

theorem right (ht : Total) (r) : Right r := by
  induction r with
  | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨0, rfl⟩⟩
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · exact ih.zero
    exact ⟨fun l => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.zero.d ht l),
      fun l => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih.c (O :: l))⟩

theorem settles (ht : Total) (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact ⟨1, rfl⟩
      match l with
      | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right ht (O :: O :: r)).b [])
      | j :: l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ ((right ht (j :: O :: r)).b l)
    · exact (right ht (i :: r)).b l
    · exact (right ht (i :: r)).c l
    · exact (right ht r).d ht (i :: l)

def deciderOfDigits (h : DigitTotal) : Fin 4 → Tape 2 → Bool :=
  decideByStop machine perpetual (settles (total_of_digits h))

theorem code_eq : machine.code = 69977942 := by decide +kernel

theorem code_decided_of_total (h : DigitTotal) :
    MachineDecidedBy (TM.ofCode 4 2 69977942) (deciderOfDigits h) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound (settles (total_of_digits h))

theorem code_decided_of_tail (h : TailTotal) :
    MachineDecidedBy (TM.ofCode 4 2 69977942) (deciderOfDigits (digits_of_tail h)) :=
  code_decided_of_total (digits_of_tail h)

end Decidability.M4N2.Few.F11
