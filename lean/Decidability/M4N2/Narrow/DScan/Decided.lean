import Decidability.M4N2.Narrow.DScan.Pass

/-! # Lifting termination at D to all starting states -/

namespace Decidability.M4N2.Narrow.DScan

open Utmost

variable {d : Fin 2} {w x : Word}

def onZero (w r : Word) : Config 4 2 := .running 3 ⟨w, O, r⟩

theorem Pass.visit (h : Pass d w x) (r) :
    Reaches (machine d) (onZero (O :: w) r) (enter (O :: x) r) := by
  have a : Reaches (machine d) (onZero (O :: w) r) (start w (I :: r)) := ⟨1, rfl⟩
  exact (a.trans (h _)).trans ⟨1, by cases r <;> rfl⟩

theorem Stops.visit (h : Stops d w) (r) : Settles d (onZero (O :: w) r) :=
  Rank.reaches_of_reaches (show Reaches (machine d) (onZero (O :: w) r)
    (start w (I :: r)) from ⟨1, rfl⟩) (h _)

theorem Done.frontier (h : Done d w) : Settles d (enter (O :: w) []) := by
  induction h with
  | stop h => exact h.visit []
  | next h _ ih => exact Rank.reaches_of_reaches (h.visit []) ih

theorem zero_all {r} (h : ∀ w, Settles d (onZero (O :: w) r)) (l) :
    Settles d (onZero l r) := by
  match l with
  | [] =>
    obtain ⟨k, hk⟩ := h []
    cases k with
    | zero => contradiction
    | succ k => exact ⟨k+1, hk⟩
  | j :: w =>
    rcases bit j with rfl | rfl
    · exact h _
    · exact ⟨2, rfl⟩

theorem right (all : ∀ w, Done d w) (r : Word) (l) : Settles d (enter l r) := by
  induction r generalizing l with
  | nil => exact zero_all (r := []) (fun w => (all w).frontier) _
  | cons j r ih =>
    rcases bit j with rfl | rfl
    · apply zero_all (r := r)
      intro w
      cases all w with
      | stop h => exact h.visit _
      | next h _ => exact Rank.reaches_of_reaches (h.visit _) (ih _)
    · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih (O :: l))

theorem settles (all : ∀ w, Done d w) (s) : Settles d s := by
  have c (t : Tape 2) : Settles d (.running 2 t) := by
    obtain ⟨l, i, r⟩ := t
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (right all r (I :: l))
    · match l with
      | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (right all (O :: (if d == O then I else O) :: r) [])
      | j :: l => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (right all (j :: (if d == O then I else O) :: r) l)
  have b (t : Tape 2) : Settles d (.running 1 t) := by
    obtain ⟨l, i, r⟩ := t
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (c (Tape.atR (d :: l) r))
    · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (c (Tape.atL l (I :: r)))
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (b (Tape.atL l (O :: r)))
      · exact ⟨1, rfl⟩
    · exact b _
    · exact c _
    · exact right all (i :: r) l

def decideWith (all : ∀ w, Done d w) : Fin 4 → Tape 2 → Bool :=
  decideByStop (machine d) (escape d) (settles all)

theorem decided_of_done (all : ∀ w, Done d w) :
    MachineDecidedBy (machine d) (decideWith all) :=
  machineDecidedBy_of_stop (escape_sound _) (settles all)

end Decidability.M4N2.Narrow.DScan
