import Decidability.M4N2.Counters.M4
import Decidability.M4N2.Counters.M4.Scan
import Utmost.Sweep

/-!
# Realizing the right scans of M4

The unprocessed left half is arbitrary. All the escapes, including
the one-cell translation on 10001, use M4's original closed set.
-/

namespace Decidability.M4N2.Counters.M4

open Utmost Out

abbrev Settles (s) := Rank.Reaches machine (Rank.settled machineClosed) s

def enter (q : Fin 4) (l w : Word) : Config 4 2 :=
  .running q (Tape.atL l w)

def start (l w : Word) : Config 4 2 := .running 2 (Tape.atR l w)

def Arrive (s : Config 4 2) (l : Word) : Out → Prop
  | stop => Settles s
  | a x => Reaches machine s (enter 0 l (O :: x))
  | b x => Reaches machine s (enter 1 l (pair x))

variable {s s' : Config 4 2} {l w x : Word} {u : Out}

theorem rightClass (w : Word) : machineClosed.classR w < 11 := by
  obtain ⟨_, h, _, d, _⟩ :=
    machineClosed.wellFormed_spec 2 (Mitm.wellFormed_of_check machineClosed_check)
  exact machineClosed.classR_lt h d w

theorem leftClass (l : Word) : machineClosed.classL l < 7 := by
  obtain ⟨h, _, d, _⟩ :=
    machineClosed.wellFormed_spec 2 (Mitm.wellFormed_of_check machineClosed_check)
  exact machineClosed.classL_lt h d l

theorem sweepB (l : Word) : Settles (.running 1 (Tape.atR l [])) := by
  have c : ∀ i : Fin 7, machineClosed.nonhalt i.val 1 0 0 = true := by decide
  exact ⟨0, c ⟨_, leftClass l⟩⟩

theorem sweepC (l : Word) : Settles (start l []) := by
  have c : ∀ i : Fin 7, machineClosed.nonhalt i.val 2 0 0 = true := by decide
  exact ⟨0, c ⟨_, leftClass l⟩⟩

theorem escape (w : Word) : Settles (enter 0 [] w) := by
  have c : ∀ i : Fin 11, machineClosed.nonhalt 0 0 0 i.val = true := by decide
  exact ⟨0, c ⟨_, rightClass w⟩⟩

theorem glider (w : Word) : Settles (enter 1 [] (pair (O :: O :: I :: w))) := by
  let d := machineClosed.dR
  have c : ∀ i : Fin 11,
      machineClosed.nonhalt 0 1 0 (d (d (d (d (d i.val 1) 0) 0) 0) 1) = true := by decide
  exact ⟨0, c ⟨_, rightClass w⟩⟩

theorem Arrive.before (p : Arrive s' l u) (h : Reaches machine s s') :
    Arrive s l u := by
  cases u with
  | stop => exact Rank.reaches_of_reaches h p
  | a | b => exact h.trans p

theorem Arrive.flip (p : Arrive s (I :: l) u) : Arrive s l (M4.flip u) := by
  cases u with
  | stop => exact p
  | a | b => exact Reaches.trans p ⟨1, by cases l <;> rfl⟩

theorem launch (l w) :
    Reaches machine (start l (pair (O :: w))) (start (I :: O :: O :: l) w) :=
  ⟨3, by cases w <;> rfl⟩

theorem again (l x) :
    Reaches machine (enter 0 (I :: O :: l) (O :: x)) (start (I :: l) (pair x)) :=
  ⟨2, rfl⟩

theorem Scan.sound (p : Scan w u) (l) : Arrive (start l w) l u := by
  induction p generalizing l with
  | nil => exact sweepC _
  | zero => exact Rank.reaches_of_reaches ⟨1, rfl⟩ (sweepB (I :: l))
  | @zz w _ _ ih =>
    exact (ih (I :: I :: l)).flip.flip.before ⟨2, by cases w <;> rfl⟩
  | zi => exact ⟨3, by cases l <;> rfl⟩
  | one | empty => exact Rank.reaches_of_reaches ⟨2, rfl⟩ (sweepB (O :: O :: l))
  | ii => exact ⟨2, rfl⟩
  | i => exact ⟨5, by cases l <;> rfl⟩
  | cut _ ih => exact Rank.reaches_of_reaches (launch _ _) (ih _)
  | rb _ ih =>
    exact (launch _ _).trans ((ih _).trans ⟨3, by cases l <;> rfl⟩)
  | mid _ _ ih ig =>
    exact Rank.reaches_of_reaches ((launch _ _).trans ((ih _).trans (again _ _))) (ig _)
  | ab _ _ ih ig =>
    exact (launch _ _).trans ((ih _).trans
      ((again _ _).trans ((ig _).trans ⟨2, by cases l <;> rfl⟩)))
  | aa _ _ _ ih ig it =>
    exact (it (I :: l)).flip.before ((launch _ _).trans ((ih _).trans
      ((again _ _).trans ((ig _).trans (again _ _)))))

end Decidability.M4N2.Counters.M4
