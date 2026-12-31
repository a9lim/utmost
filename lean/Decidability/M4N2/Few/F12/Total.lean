import Decidability.M4N2.Few.F12.Sound
import Utmost.Cell

/-!
# Reduction of #12 on all finite tapes

Consume the data on the right, two bits or one at a time. The only
call that can replenish it is B on 1111 at the blank end. This gives
the iteration Next on the isolated part of the left half. The remaining
left half need only handle the three ways a scan can exhaust its stack.
-/

namespace Decidability.M4N2.Few.F12

open Utmost Cmd Out

theorem wall_settles {l k} (hl : Ready l) (h : Acc Next k) : Settles (wall l k) := by
  induction h with
  | intro k _ ih =>
    obtain ⟨u, g⟩ := total k
    cases u with
    | done => exact g.sound (V []) hl
    | three t => exact Rank.reaches_of_reaches (g.sound _) (glider l t)
    | four t =>
      apply Rank.reaches_of_reaches (g.sound _)
      obtain ⟨v, j⟩ := total (triple t)
      cases v with
      | done => exact add_one (j.sound [I]) hl
      | three u =>
        exact Rank.reaches_of_reaches (add_one (j.sound [I]))
          (Rank.reaches_of_reaches (hit_blank _ _) (ih u (.mk g j)))
      | four u => exact Rank.reaches_of_reaches (add_one (j.sound [I])) (runner l (R :: u))

def Data (l w : Word) : Prop :=
  ∀ k, Settles (F l k w) ∧ Settles (F l k (I :: w))

theorem data_ten {l w} (hl : Ready l) (ih : Data l w) (k) :
    Settles (F l k (I :: O :: w)) := by
  apply Rank.reaches_of_reaches (ten _ _ _)
  obtain ⟨u, g⟩ := total k
  cases u with
  | done => exact g.sound _ hl
  | three t =>
    exact Rank.reaches_of_reaches (g.sound _)
      (Rank.reaches_of_reaches ⟨7, rfl⟩ (ih (T :: R :: t)).2)
  | four t =>
    apply Rank.reaches_of_reaches (g.sound _)
    obtain ⟨v, p⟩ := total (triple t)
    cases v with
    | done => exact add_one (p.sound _) hl
    | three u => exact Rank.reaches_of_reaches (add_one (p.sound _)) (ih u).2
    | four u => exact Rank.reaches_of_reaches (add_one (p.sound _)) (ih (R :: u)).1

theorem right_data {l} (hl : Ready l) (ht : Termination) (w) : Data l w := by
  induction w with
  | nil => exact fun k => ⟨runner _ _,
      Rank.reaches_of_reaches (hit_blank _ _) (wall_settles hl (ht.apply k))⟩
  | cons i w ih =>
    intro k
    rcases bit i with rfl | rfl
    · exact ⟨Rank.reaches_of_reaches ⟨5, rfl⟩ (ih (T :: k)).1, data_ten hl ih k⟩
    exact ⟨(ih k).2, Rank.reaches_of_reaches ⟨2, rfl⟩ (ih (R :: k)).1⟩

theorem ready (ht : Termination) (l) : Ready l := by
  match l with
  | [] =>
    exact ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨1, rfl⟩, fun _ => ⟨1, rfl⟩⟩
  | i :: l =>
    have ih := ready ht l
    rcases bit i with rfl | rfl
    · exact ⟨fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.b w),
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.c (I :: I :: w)),
        fun w => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.c (O :: O :: I :: w))⟩
    refine ⟨?_, fun w => (right_data ih ht w []).1, fun w =>
      Rank.reaches_of_reaches ⟨3, by cases l <;> rfl⟩ (ih.b (O :: I :: w))⟩
    intro w
    match l with
    | [] => exact ⟨3, rfl⟩
    | j :: l =>
      rcases bit j with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨2, by cases l <;> rfl⟩ ((ready ht l).a w)
      exact ⟨2, rfl⟩

theorem b_start (ht : Termination) (l w) : Settles (right l w) := by
  match w with
  | [] => exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ ((ready ht l).c [])
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ ((ready ht l).c w)
    match w with
    | [] => exact Rank.reaches_of_reaches ⟨3, by cases l <;> rfl⟩ ((ready ht l).b [])
    | j :: w =>
      rcases bit j with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨3, by cases l <;> rfl⟩ ((ready ht l).b w)
      exact Rank.reaches_of_reaches ⟨2, by cases w <;> rfl⟩ (b_start ht (I :: O :: l) w)

theorem a_start (ht : Termination) (l i w) :
    Settles (.running 0 ⟨l, i, w⟩) := by
  rcases bit i with rfl | rfl
  · cases l with
    | nil => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (b_start ht [] (O :: O :: w))
    | cons j l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (b_start ht l (j :: O :: w))
  exact ⟨1, rfl⟩

theorem settles (ht : Termination) (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, w⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact a_start ht l i w
    · exact b_start ht l (i :: w)
    · rcases bit i with rfl | rfl
      · cases l with
        | nil => exact ⟨0, rfl⟩
        | cons j l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (b_start ht l (j :: I :: w))
      cases l with
      | nil => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (a_start ht [] O (O :: w))
      | cons j l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (a_start ht l j (O :: w))
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ ((ready ht l).c w)
      exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ (b_start ht (I :: l) w)

def deciderOfTermination (ht : Termination) : Fin 4 → Tape 2 → Bool :=
  decideByStop machine perpetual (settles ht)

theorem code_eq : machine.code = 837013561 := by decide +kernel

theorem code_decided_of_termination (ht : Termination) :
    MachineDecidedBy (TM.ofCode 4 2 837013561) (deciderOfTermination ht) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound (settles ht)

end Decidability.M4N2.Few.F12
