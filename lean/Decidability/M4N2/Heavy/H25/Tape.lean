import Decidability.M4N2.Heavy.H25.Scan
import Utmost.Exempt
import Utmost.Sweep

/-!
# Realizing the left scans of #25

The unprocessed right half is arbitrary. A scan that returns in C
always has a 1 available to its left. This is the cell on which a
fresh E scan starts when C is reading a zero.
-/

namespace Decidability.M4N2.Heavy.H25

/-- Standard-format TM (4, 2): `---0LB_0LC1LB_1LA0RD_1RD1RC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 2 2
    [0, 1, 0, 1]
    [0, 1, 1, 1]
    0x10001000

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

open Utmost Phase Out

abbrev Settles (s) := Rank.Reaches machine (Rank.settled machineClosed) s

def enter (q : Fin 4) (x r : Word) : Config 4 2 :=
  .running q (Tape.atR x r)

def start : Phase → Word → Word → Config 4 2
  | b, w, r => .running 1 (Tape.atL w r)
  | e, w, r => .running 0 (Tape.atL (I :: w) r)

def Arrive (s : Config 4 2) (r : Word) : Out → Prop
  | stop => Settles s
  | d x => Reaches machine s (enter 3 x r)
  | c x => Reaches machine s (enter 2 (I :: x) r)

variable {s s' : Config 4 2} {r w x : Word} {u : Out} {q : Phase}

theorem Arrive.before (p : Arrive s' r u) (h : Reaches machine s s') :
    Arrive s r u := by
  cases u with
  | stop => exact Rank.reaches_of_reaches h p
  | d | c => exact h.trans p

theorem Arrive.flip (p : Arrive s (I :: r) u) : Arrive s r (H25.flip u) := by
  cases u with
  | stop => exact p
  | d | c => exact Reaches.trans p ⟨1, by cases r <;> rfl⟩

theorem start001 (w r) :
    Reaches machine (start b (O :: O :: I :: w) r) (start e w (I :: O :: r)) :=
  ⟨2, rfl⟩

theorem startE (w r) :
    Reaches machine (start e w r) (start b w (O :: r)) :=
  ⟨1, by cases w <;> rfl⟩

theorem Scan.sound (p : Scan q w u) (r) : Arrive (start q w r) r u := by
  induction p generalizing r with
  | nil | zero | zz | zzz => exact ⟨3, rfl⟩
  | zi => exact ⟨3, by cases r <;> rfl⟩
  | @i w _ _ ih =>
    exact (ih (I :: r)).flip.before ⟨1, by cases w <;> rfl⟩
  | cut _ ih => exact Rank.reaches_of_reaches (start001 _ _) (ih _)
  | zzc _ ih =>
    exact (start001 _ _).trans ((ih _).trans ⟨2, by cases r <;> rfl⟩)
  | zzd _ _ ih ig =>
    exact (ig (I :: r)).flip.before ((start001 _ _).trans ((ih _).trans ⟨2, rfl⟩))
  | halt _ ih => exact Rank.reaches_of_reaches (startE _ _) (ih _)
  | ed _ ih =>
    exact (startE _ _).trans ((ih _).trans ⟨1, by cases r <;> rfl⟩)
  | ec _ _ ih ig =>
    exact (ig (I :: r)).flip.before ((startE _ _).trans ((ih _).trans ⟨1, rfl⟩))

end Decidability.M4N2.Heavy.H25
