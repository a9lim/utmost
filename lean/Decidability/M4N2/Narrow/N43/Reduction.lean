import Utmost.Cell
import Decidability.M4N2.Narrow.N43.Scan

/-!
# Reduction to C returns at the left blank edge

A B return at the edge halts via A. In all other left contexts,
each pass consumes at least one of the remaining left cells.
-/

namespace Decidability.M4N2.Narrow.N43

open Tag Utmost

def Next (y x : Word) : Prop := Eval x c y
def Remaining := ∀ x, Acc Next x

theorem atWall {x} (h : Acc Next x) : Settles (D x []) := by
  induction h with
  | intro x _ ih =>
    rcases total x [] with h | ⟨q,y,h⟩
    · exact h
    apply Rank.reaches_of_reaches (sound h _)
    cases q with
    | b => exact ⟨2,rfl⟩
    | c => exact ih _ h

def Left (l : Word) : Prop := ∀ q x, Settles (out q x l)

theorem Left.scan {l} (h : Left l) (x) : Settles (F x l) := by
  match x with
  | [] => exact ⟨0,rfl⟩
  | i :: x =>
    rcases bit i with rfl | rfl
    · rcases total x l with g | ⟨q,y,g⟩
      · exact g
      apply Rank.reaches_of_reaches (sound g _)
      cases q with
      | b => exact h b _
      | c => exact h c _
    exact Rank.reaches_of_reaches (hit _ _) (h b _)

theorem left (hw : Remaining) (l) : Left l := by
  intro q x
  match l with
  | [] =>
    cases q with
    | b => exact ⟨2,rfl⟩
    | c =>
      match x with
      | [] => exact ⟨0,rfl⟩
      | i :: x =>
        rcases bit i with rfl | rfl
        · exact atWall (hw x)
        exact Rank.reaches_of_reaches (hit _ []) ⟨2,rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · cases q with
      | c => exact (left hw l).scan _
      | b =>
        match l with
        | [] => exact ⟨2,rfl⟩
        | j :: l =>
          rcases bit j with rfl | rfl
          · exact ⟨2,rfl⟩
          exact Rank.reaches_of_reaches (leftB _ _) (left hw l b _)
    cases q with
    | c => exact Rank.reaches_of_reaches (carryC _ _) (left hw l c _)
    | b => exact Rank.reaches_of_reaches (carryB _ _) (left hw l c _)
termination_by l.length

theorem atA (hw : Remaining) (t : Tape 2) : Settles (.running 0 t) := by
  obtain ⟨l,i,r⟩ := t
  rcases bit i with rfl | rfl
  · exact ⟨1,rfl⟩
  exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (left hw l b r)

theorem atC (hw : Remaining) (t : Tape 2) : Settles (.running 2 t) :=
  left hw (t.head :: t.left) c t.right

theorem settles (hw : Remaining) (k) : Settles k := by
  match k with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact atA hw _
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (atA hw (Tape.atL l (O :: r)))
      exact Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (atC hw (Tape.atR (I :: l) r))
    · exact atC hw _
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (atC hw (Tape.atR (O :: l) r))
    exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (atA hw (Tape.atL l (I :: r)))

def decider (h : Remaining) := decideByStop machine perpetual (settles h)

theorem code_eq : machine.code = 244127965 := by decide +kernel

theorem decided_of (h : Remaining) :
    MachineDecidedBy (TM.ofCode 4 2 244127965) (decider h) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound (settles h)

end Decidability.M4N2.Narrow.N43
