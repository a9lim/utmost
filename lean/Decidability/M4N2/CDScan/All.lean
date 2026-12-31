import Utmost.Cell
import Decidability.M4N2.CDScan.Total

/-!
# From the frontier to every initial configuration

A left half is ready if all three scan results settle there.
Prepending a one to a ready half just applies `push` to a
result. Prepending a zero can start another scan.
-/

namespace Decidability.M4N2.CDScan

open Variant Out Utmost

def Ready (v : Variant) (g : Test) (l : Word) := ∀ t, Settles v g (out l t)

variable {v : Variant} {g : Test} {l : Word}

theorem Ready.one (h : Ready v g l) : Ready v g (I :: l) :=
  fun _ => Rank.reaches_of_reaches (pushed _ _ _) (h _)

theorem Ready.finish (h : Ready v g l) (x) : Settles v g (scan x l) := by
  rcases total v g x l with a | ⟨_,p⟩
  · exact a
  exact Rank.reaches_of_reaches (p.sound _) (h _)

theorem Ready.start (h : Ready v g l) (w) : Settles v g (left 2 (O :: l) w) := by
  match w with
  | [] => exact ⟨1,rfl⟩
  | i :: x =>
    rcases bit i with rfl | rfl
    · exact Rank.reaches_of_reaches ⟨1,rfl⟩ (h.one.finish x)
    · exact Rank.reaches_of_reaches ⟨3,by cases l <;> rfl⟩ (h (b (O :: x)))

theorem ready (p : Remaining v g) (l) : Ready v g l := by
  induction l with
  | nil =>
    intro t
    cases t with
    | a => exact ⟨1,rfl⟩
    | b => exact ⟨2,rfl⟩
    | c w =>
      match w with
      | [] => exact ⟨1,rfl⟩
      | i :: x =>
        rcases bit i with rfl | rfl
        · exact frontier (p x)
        · exact ⟨5,rfl⟩
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · intro t
      cases t with
      | a => exact ⟨1,rfl⟩
      | b x => exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ih (a (I :: I :: x)))
      | c => exact ih.start _
    · exact ih.one

theorem onB (h : Ready v g l) (i w) : Settles v g (left 1 (i :: l) w) := by
  rcases bit i with rfl | rfl
  · exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (h (a (I :: w)))
  cases v with
  | plain => exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (h (c (I :: w)))
  | clear => exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (h (c (O :: w)))
  | turn =>
    match w with
    | [] => exact ⟨2,rfl⟩
    | j :: w =>
      rcases bit j with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1,rfl⟩ (h.one.start w)
      · exact h.one (b w)

theorem settles (p : Remaining v g) (s) : Settles v g s := by
  match s with
  | .halted _ => exact ⟨0,rfl⟩
  | .running q ⟨l,i,w⟩ =>
    have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact ready p (i :: l) (a w)
    · exact onB (ready p l) i w
    · exact ready p (i :: l) (c w)
    · rcases bit i with rfl | rfl
      · exact (ready p l).finish w
      · exact Rank.reaches_of_reaches ⟨1,by cases l <;> rfl⟩ (ready p l (a (O :: w)))

def decideWith (p : Remaining v g) := decideByStop (machine v) (avoid g) (settles p)

theorem decided (p : Remaining v g) (h : Sound v g) :
    MachineDecidedBy (machine v) (decideWith p) :=
  machineDecidedBy_of_stop (avoid_sound h) _

theorem code33 : (machine plain).code = 255152729 := by decide +kernel
theorem codeM6 : (machine clear).code = 254484561 := by decide +kernel
theorem codeM7 : (machine turn).code = 255486813 := by decide +kernel

theorem decided33 (p : Remaining plain (fun _ => false)) :
    MachineDecidedBy (TM.ofCode 4 2 255152729) (decideWith p) := by
  rw [← code33, TM.ofCode_code]
  exact decided p (fun _ e => False.elim (Bool.false_ne_true e))

theorem decidedM6 (p : Remaining clear g) (h : Sound clear g) :
    MachineDecidedBy (TM.ofCode 4 2 254484561) (decideWith p) := by
  rw [← codeM6, TM.ofCode_code]
  exact decided p h

theorem decidedM7 (p : Remaining turn g) (h : Sound turn g) :
    MachineDecidedBy (TM.ofCode 4 2 255486813) (decideWith p) := by
  rw [← codeM7, TM.ofCode_code]
  exact decided p h

end Decidability.M4N2.CDScan
