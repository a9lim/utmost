import Utmost.Cell
import Decidability.M4N2.Gliders.M3.Scan

/-!
# Reduction of M3 to iteration at the left blank edge

D sees a blank and halts via A. Only B can launch another scan.
Away from that edge each completed scan consumes a left cell.
-/

namespace Decidability.M4N2.Gliders.M3

open Utmost Tag

def Next (y x : Word) : Prop := glide x = false ∧ Eval x b y
def Remaining := ∀ x, Acc Next x

theorem next_sound {x y} (h : Next y x) : Reaches machine (out b x []) (out b y []) :=
  (start _ []).trans (sound h.2 _)

theorem atWall {x} (h : Acc Next x) : Settles (out b x []) := by
  induction h with
  | intro x _ ih =>
    cases hg : glide x with
    | true => exact stop _ hg
    | false =>
      rcases total x [] with h | ⟨q,y,h⟩
      · exact Rank.reaches_of_reaches (start _ []) h
      apply Rank.reaches_of_reaches ((start _ []).trans (sound h _))
      cases q with
      | d => exact ⟨2,rfl⟩
      | b => exact ih _ ⟨hg,h⟩

theorem left (hw : Remaining) (l q x) : Settles (out q x l) := by
  match l with
  | [] =>
    cases q with
    | b => exact atWall (hw x)
    | d => exact ⟨2,rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · cases q with
      | b =>
        apply Rank.reaches_of_reaches (start _ _)
        rcases total x l with g | ⟨q,y,g⟩
        · exact g
        exact Rank.reaches_of_reaches (sound g _) (left hw l q y)
      | d =>
        match l with
        | [] => exact ⟨2,rfl⟩
        | j :: l =>
          rcases bit j with rfl | rfl
          · exact ⟨2,rfl⟩
          exact Rank.reaches_of_reaches (turn _ _) (left hw l _ _)
    exact Rank.reaches_of_reaches (consume _ _ _) (left hw l _ _)
termination_by l.length

theorem atB (hw : Remaining) (t : Tape 2) : Settles (.running 1 t) :=
  left hw (t.head :: t.left) b t.right

theorem atC (hw : Remaining) (l r) : Settles (.running 2 (Tape.atR l r)) := by
  induction r generalizing l with
  | nil => exact ⟨1,rfl⟩
  | cons i r ih =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (atB hw (Tape.atR (O :: l) r))
    exact Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (ih (I :: l))

theorem settles (hw : Remaining) (k) : Settles k := by
  match k with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact ⟨1,rfl⟩
      exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (left hw l b (I :: r))
    · exact atB hw _
    · exact atC hw l (i :: r)
    exact left hw (i :: l) d r

def decider (h : Remaining) := decideByStop machine perpetual (settles h)

theorem code_eq : machine.code = 263041597 := by decide +kernel

theorem decided_of (h : Remaining) :
    MachineDecidedBy (TM.ofCode 4 2 263041597) (decider h) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound (settles h)

end Decidability.M4N2.Gliders.M3
