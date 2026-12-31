import Utmost.Cell
import Decidability.M4N2.Gliders.T24.Scan

/-!
# Reduction of T24 to iteration on a single tagged word

At the blank right edge, B launches a scan on 0x with 01 pending.
D launches a scan on x with 111 pending. The theorem below asks for
accessibility only at that edge and cuts both detected drifts.
-/

namespace Decidability.M4N2.Gliders.T24

open Utmost Exit Op

/-- The successor is written first for use with `Acc`. -/
inductive Next : Exit → Exit → Prop where
  | fromB {x e f} : glide (b x) = false → Eval (L (O :: x)) e → Eval (T e) f →
      Next f (b x)
  | fromD {x e} : glide (d x) = false → Eval (L x) e → Next (V e) (d x)

def Remaining := ∀ e, Acc Next e

theorem blankD (x) : Reaches machine (out (d x) []) (F x (W [])) :=
  ⟨4, by cases x <;> rfl⟩

theorem next_sound {e f} (h : Next f e) : Reaches machine (out e []) (out f []) := by
  cases h with
  | fromB _ p q => exact (zeroB _ []).trans ((sound p _).trans (sound q _))
  | fromD _ p => exact (blankD _).trans ((sound p _).trans (triple _ []))

theorem atWall {e} (h : Acc Next e) : Settles (out e []) := by
  induction h with
  | intro e _ ih =>
    cases hg : glide e with
    | true => exact stop _ hg
    | false =>
      cases e with
      | b x =>
        rcases total (L (O :: x)) (U []) with h | ⟨y, h⟩
        · exact Rank.reaches_of_reaches (zeroB _ []) h
        rcases total (T y) [] with g | ⟨z, g⟩
        · exact Rank.reaches_of_reaches ((zeroB _ []).trans (sound h _)) g
        have m := Next.fromB hg h g
        exact Rank.reaches_of_reaches (next_sound m) (ih _ m)
      | d x =>
        rcases total (L x) (W []) with h | ⟨y, h⟩
        · exact Rank.reaches_of_reaches (blankD _) h
        have m := Next.fromD hg h
        exact Rank.reaches_of_reaches (next_sound m) (ih _ m)

def Right (r : Word) : Prop := ∀ e, Settles (out e r)

theorem Right.after {r} (h : Right r) (o : Op) : Settles (o.start r) := by
  rcases total o r with g | ⟨e, g⟩
  · exact g
  exact Rank.reaches_of_reaches (sound g _) (h _)

theorem right (hw : Remaining) (r) : Right r := by
  match r with
  | [] => exact fun e => atWall (hw e)
  | i :: r =>
    intro e
    rcases bit i with rfl | rfl
    · cases e with
      | b x =>
        apply Rank.reaches_of_reaches (zeroB x r)
        rcases total (L (O :: x)) (U r) with g | ⟨e, g⟩
        · exact g
        exact Rank.reaches_of_reaches (sound g _) ((right hw r).after (T e))
      | d x =>
        match r with
        | [] => exact atWall (hw (d x))
        | j :: r =>
          rcases bit j with rfl | rfl
          · apply Rank.reaches_of_reaches (zerosD x r)
            rcases total (L x) (W r) with h | ⟨e, h⟩
            · exact h
            exact Rank.reaches_of_reaches ((sound h _).trans (triple _ r)) (right hw r _)
          exact Rank.reaches_of_reaches (pairD x r) (right hw r _)
    exact Rank.reaches_of_reaches (single e r) (right hw r _)
termination_by r.length

theorem atB (hw : Remaining) (t : Tape 2) : Settles (.running 1 t) :=
  (right hw t.right).after (L (t.head :: t.left))

theorem atA (hw : Remaining) (t : Tape 2) : Settles (.running 0 t) := by
  obtain ⟨l,i,r⟩ := t
  rcases bit i with rfl | rfl
  · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ ((right hw (I :: r)).after (L l))
  exact ⟨1, rfl⟩

theorem settles (hw : Remaining) (k) : Settles k := by
  match k with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l,i,r⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact atA hw _
    · exact atB hw _
    · rcases bit i with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩
          ((right hw (O :: r)).after (L l))
      exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (atA hw (Tape.atL l (I :: r)))
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (atB hw (Tape.atR (I :: l) r))
    exact Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (atB hw (Tape.atR (O :: l) r))

def decider (h : Remaining) := decideByStop machine perpetual (settles h)

theorem code_eq : machine.code = 4119685996 := by decide +kernel

theorem decided_of (h : Remaining) :
    MachineDecidedBy (TM.ofCode 4 2 4119685996) (decider h) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_stop perpetual_sound (settles h)

end Decidability.M4N2.Gliders.T24
