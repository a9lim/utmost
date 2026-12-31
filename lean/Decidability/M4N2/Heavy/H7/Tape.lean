import Decidability.M4N2.Heavy.H7.Rules
import Decidability.M4N2.Extend.Kind2
import Utmost.Sweep

/-!
# Realizing the rules for #7

Two left cells 01 are waiting when D has read XX. Three cells
011 wait for YX and four cells 0111 for the V scan. In the last
two cases a B return starts a D scan on Y followed by the returned
word. In the V case a C return restarts V on the shortened word.
-/

namespace Decidability.M4N2.Heavy.H7

open Utmost Letter Phase Decidability.M4N2.Extend.Kind2

abbrev Bits := List (Fin 2)
abbrev Settles (c) := Rank.Reaches machine (Rank.settled machineClosed) c

def bits : Word → Bits
  | [] => []
  | X :: w => I :: bits w
  | Y :: w => O :: I :: bits w
  | Z :: w => O :: O :: I :: bits w

def D (w : Word) (l : Bits) : Config 4 2 := .running sD (Tape.atR l (bits w))
def B (w : Word) (l : Bits) : Config 4 2 := .running sB (Tape.atL l (bits w))
def C (w : Word) (l : Bits) : Config 4 2 := .running sC (Tape.atL l (bits w))
def A (w : Word) (l : Bits) : Config 4 2 := .running sA (Tape.atL l (bits w))

abbrev V (w : Word) := D (Z :: X :: w)
abbrev frame (l : Bits) := O :: I :: l
abbrev triple (l : Bits) := O :: I :: I :: l
abbrev four (l : Bits) := O :: I :: I :: I :: l

def From : Phase → Word → Bits → Config 4 2
  | v => V
  | _ => D

def To : Phase → Word → Bits → Config 4 2
  | cy, z => C (Y :: z)
  | cz, z => C (Z :: z)
  | _, z => B z

theorem stepXX (w l) : Reaches machine (D (X :: X :: w) l) (D w (frame l)) :=
  ⟨2, by cases w with | nil => rfl | cons i _ => cases i <;> rfl⟩

theorem stepYX (w l) : Reaches machine (D (Y :: X :: w) l) (D w (triple l)) :=
  ⟨3, by cases w with | nil => rfl | cons i _ => cases i <;> rfl⟩

theorem stepV (w l) : Reaches machine (V w l) (D w (four l)) :=
  ⟨4, by cases w with | nil => rfl | cons i _ => cases i <;> rfl⟩

theorem stepZY (w l) : Reaches machine (D (Z :: Y :: w) l) (V w (O :: l)) := ⟨7, rfl⟩
theorem stepZZ (w l) : Reaches machine (D (Z :: Z :: w) l) (V w (O :: O :: l)) := ⟨14, rfl⟩

theorem retryB (z l) :
    Reaches machine (B z (triple l)) (D (Y :: z) (O :: l)) := ⟨3, rfl⟩

theorem retryY (z l) :
    Reaches machine (C (Y :: z) (four l)) (V z (O :: O :: l)) := ⟨11, rfl⟩

theorem retryZ (z l) :
    Reaches machine (C (Z :: z) (four l)) (V z (O :: O :: O :: l)) := ⟨18, rfl⟩

theorem Scan.sound {q w z} (h : Scan q w z) (l) :
    Reaches machine (From q w l) (To q z l) := by
  induction h generalizing l with
  | x | xy | xz => exact ⟨3, by cases l <;> rfl⟩
  | y | yy | yz => exact ⟨5, by cases l <;> rfl⟩
  | xxb _ ih | xxy _ ih | xxz _ ih =>
    exact (stepXX _ _).trans ((ih _).trans ⟨2, by cases l <;> rfl⟩)
  | yxy _ ih | yxz _ ih =>
    exact (stepYX _ _).trans ((ih _).trans ⟨3, by cases l <;> rfl⟩)
  | zx _ ih => exact ih l
  | zy _ ih => exact (stepZY _ _).trans ((ih _).trans ⟨1, by cases l <;> rfl⟩)
  | zz _ ih => exact (stepZZ _ _).trans ((ih _).trans ⟨2, by cases l <;> rfl⟩)
  | vb _ _ ih ig =>
    exact (stepV _ _).trans ((ih _).trans ((retryB _ (I :: l)).trans
      ((ig _).trans ⟨2, by cases l <;> rfl⟩)))
  | vy _ _ ih ig =>
    exact (stepV _ _).trans ((ih _).trans ((retryY _ _).trans
      ((ig _).trans ⟨2, by cases l <;> rfl⟩)))
  | vz _ _ ih ig =>
    exact (stepV _ _).trans ((ih _).trans ((retryZ _ _).trans
      ((ig _).trans ⟨3, by cases l <;> rfl⟩)))

end Decidability.M4N2.Heavy.H7
