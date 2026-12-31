import Utmost.Cell
import Decidability.M4N2.BDScan.Scan

/-!
# Reduction to repeated returns at a blank left edge

Away from the edge a scan consumes a left cell. At the edge D
halts via A and only a return to B can start another scan.
-/

namespace Decidability.M4N2.BDScan

open Utmost Variant Tag

def Next (v : Variant) (y x : Word) : Prop := glide v x = false ∧ Eval v x b y
def Remaining (v) := ∀ x, Acc (Next v) x

theorem next_sound {v x y} (h : Next v y x) :
    Reaches (machine v) (out b x []) (out b y []) :=
  (start v _ []).trans (sound h.2 _)

theorem atWall {v x} (h : Acc (Next v) x) : Settles v (out b x []) := by
  induction h with
  | intro x _ ih =>
    cases hg : glide v x with
    | true => exact stop hg
    | false =>
      rcases total v x [] with h | ⟨q,y,h⟩
      · exact Rank.reaches_of_reaches (start v _ []) h
      apply Rank.reaches_of_reaches ((start v _ []).trans (sound h _))
      cases q with
      | d => exact ⟨2,rfl⟩
      | b => exact ih _ ⟨hg,h⟩

theorem left {v} (hw : Remaining v) (l q x) : Settles v (out q x l) := by
  match l with
  | [] =>
    cases q with
    | b => exact atWall (hw x)
    | d => exact ⟨2,rfl⟩
  | i :: l =>
    rcases bit i with rfl | rfl
    · cases q with
      | b =>
        apply Rank.reaches_of_reaches (start _ _ _)
        rcases total v x l with g | ⟨q,y,g⟩
        · exact g
        exact Rank.reaches_of_reaches (sound g _) (left hw l q y)
      | d =>
        match l with
        | [] => exact ⟨2,rfl⟩
        | j :: l =>
          rcases bit j with rfl | rfl
          · exact ⟨2,rfl⟩
          exact Rank.reaches_of_reaches (turn _ _ _) (left hw l _ _)
    exact Rank.reaches_of_reaches (consume _ _ _ _) (left hw l _ _)
termination_by l.length

theorem atB {v} (hw : Remaining v) (t : Tape 2) : Settles v (.running 1 t) :=
  left hw (t.head :: t.left) b t.right

theorem settles {v} (hw : Remaining v) (k) : Settles v k := by
  match k with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit i with rfl | rfl
      · exact ⟨1,rfl⟩
      exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (left hw l b (I :: r))
    · exact atB hw _
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1,by cases r <;> rfl⟩ (atB hw (Tape.atR (O :: l) r))
      exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (left hw l d (O :: r))
    exact left hw (i :: l) d r

def decider {v} (h : Remaining v) := decideByStop (machine v) (perpetual v) (settles h)

theorem code19 : (machine keep).code = 262871378 := by decide +kernel
theorem code38 : (machine swap).code = 263038418 := by decide +kernel

theorem decided19 (h : Remaining keep) :
    MachineDecidedBy (TM.ofCode 4 2 262871378) (decider h) := by
  rw [← code19, TM.ofCode_code]
  exact machineDecidedBy_of_stop (perpetual_sound _) (settles h)

theorem decided38 (h : Remaining swap) :
    MachineDecidedBy (TM.ofCode 4 2 263038418) (decider h) := by
  rw [← code38, TM.ofCode_code]
  exact machineDecidedBy_of_stop (perpetual_sound _) (settles h)

end Decidability.M4N2.BDScan
