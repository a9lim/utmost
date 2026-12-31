import Utmost.Cell
import Decidability.M4N2.Gliders.T11T12.Scan

/-!
# Deciding T11 and T12

Before the first scan the tape words are arbitrary. A scan that
returns supplies a leading zero, which is enough at the empty
left end. Away from this end the next move consumes one or two
left cells, even if it launches a fresh scan.
-/

namespace Decidability.M4N2.Gliders.T11T12

open Utmost Letter Tag

def Left (d l) := ∀ t x, Settles d (out t x l)

variable {d : Bool} {l : Word} {k : Config 4 2}

theorem Left.use (h : Left d l) (e : Returns d k l) : Settles d k := by
  rcases e with g | ⟨_, _, g⟩
  · exact g
  exact Rank.reaches_of_reaches g (h _ _)

theorem leftNil (d) : Left d [] := by
  intro t x
  cases t with
  | b => exact ⟨0, rfl⟩
  | c =>
    apply Rank.reaches_of_reaches (c := out c x []) (c' := G x [])
      (M := machine d) ⟨2, by cases x <;> rfl⟩
    rcases atG d x [] with e | ⟨q, y, e⟩
    · exact e
    apply Rank.reaches_of_reaches e
    cases q with
    | b => exact ⟨0, rfl⟩
    | c => exact Rank.reaches_of_reaches (cS d y []) ⟨0, rfl⟩

theorem onOne (d x l) (h : Left d l) : Settles d (out b x (I :: l)) := by
  apply Rank.reaches_of_reaches (bOne d x l)
  rcases atJ d x (X (X l)) with e | ⟨q, y, e⟩
  · exact e
  apply Rank.reaches_of_reaches e
  cases q with
  | b => exact Rank.reaches_of_reaches ((bS d _ _).trans (cS d _ _)) (h _ _)
  | c => exact Rank.reaches_of_reaches ((cS d _ _).trans (bS d _ _)) (h _ _)

theorem left (d l) : Left d l := by
  match l with
  | [] => exact leftNil d
  | i :: l =>
    intro t x
    cases t with
    | b =>
      rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches (bS d x l) (left d l _ _)
      exact onOne d x l (left d l)
    | c =>
      rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨2, by cases x <;> rfl⟩
          ((left d l).use (atG d x l))
      match l with
      | [] => exact ⟨2, rfl⟩
      | j :: l =>
        rcases bit j with rfl | rfl
        · exact Rank.reaches_of_reaches ⟨2, by cases l <;> rfl⟩ (left d l b (X x))
        exact ⟨2, rfl⟩
termination_by l.length

theorem atF (d w l) : Settles d (F w l) := by
  match w with
  | [] => exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (left d l c [])
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (left d l c w)
    match w with
    | [] => exact Rank.reaches_of_reaches ⟨3, rfl⟩ ((left d _).use (atG d [] (X l)))
    | i :: w =>
      rcases bit i with rfl | rfl
      · match w with
        | [] => exact Rank.reaches_of_reaches ⟨3, rfl⟩ ((left d _).use (atG d [] (X l)))
        | i :: w =>
          rcases bit i with rfl | rfl
          · exact Rank.reaches_of_reaches ⟨3, by cases w <;> rfl⟩
              ((left d _).use (atG d w (X l)))
          exact Rank.reaches_of_reaches ⟨3, by cases w <;> rfl⟩
            ((left d _).use (atJ d w (X (X l))))
      exact Rank.reaches_of_reaches ⟨3, by cases l <;> rfl⟩ (left d l b w)

theorem atD (d) (w l : Word) : Settles d (.running 3 (Tape.atR l w)) := by
  induction w generalizing l with
  | nil => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (atF d [] (I :: l))
  | cons i w ih =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ (atF d w (I :: l))
    cases d with
    | false => exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ (atF false w (X l))
    | true => exact Rank.reaches_of_reaches ⟨1, by cases w <;> rfl⟩ (ih (X l))

theorem atA (d) (l r : Word) : Settles d (.running 0 (Tape.atL l r)) := by
  have zero (x : Word) : Settles d (.running 0 ⟨x,O,r⟩) := by
    match x with
    | [] => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (atF d (O :: O :: r) [])
    | i :: x => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (atF d (i :: O :: r) x)
  match l with
  | [] => exact zero []
  | i :: l =>
    rcases bit i with rfl | rfl
    · exact zero l
    exact ⟨1, rfl⟩

theorem settles (d k) : Settles d k := by
  match k with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact atA d (i :: l) r
    · exact atF d (i :: r) l
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (atD d r (X l))
      exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (atA d l (I :: r))
    exact atD d (i :: r) l

def decideWith (d : Bool) : Fin 4 → Tape 2 → Bool := decideByStop (machine d) perpetual (settles d)

theorem correct (d) : MachineDecidedBy (machine d) (decideWith d) :=
  machineDecidedBy_of_stop (perpetual_sound d) (settles d)

end Decidability.M4N2.Gliders.T11T12

namespace Decidability.M4N2.Gliders

open Utmost T11T12

namespace T11

abbrev machine := T11T12.machine false
def decider := decideWith false

theorem code_eq : machine.code = 825563713 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 825563713) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact correct false

end T11

namespace T12

abbrev machine := T11T12.machine true
def decider := decideWith true

theorem code_eq : machine.code = 825563715 := by decide +kernel

theorem decided : MachineDecidedBy (TM.ofCode 4 2 825563715) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact correct true

end T12

end Decidability.M4N2.Gliders
