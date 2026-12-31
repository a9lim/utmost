import Decidability.M4N2.Heavy.H63
import Decidability.M4N2.Heavy.H63.Scan
import Utmost.Sweep

/-! # Realizing the left scans on #63 -/

namespace Decidability.M4N2.Heavy.H63

open Utmost Out

abbrev Settles (s) := Rank.Reaches machine (Rank.settled machineClosed) s

def enter (q : Fin 4) (l r : Word) : Config 4 2 :=
  .running q (Tape.atR l r)

def start (w r : Word) : Config 4 2 :=
  .running sA (Tape.atL w r)

def Arrive (s : Config 4 2) (r : Word) : Out → Prop
  | stop => Settles s
  | d x => Reaches machine s (enter sD (L x) r)
  | c x => Reaches machine s (enter sC (K x) r)

theorem beginK (w r) :
    Reaches machine (start (K (L w)) r) (start w (I :: O :: I :: r)) :=
  ⟨3, by cases w <;> rfl⟩

theorem secondK (x r) :
    Reaches machine (enter sD (L x) (I :: O :: I :: r)) (start (K x) (I :: I :: r)) :=
  ⟨2, rfl⟩

theorem Scan.sound {w u} (p : Scan w u) (r) : Arrive (start w r) r u := by
  induction p generalizing r with
  | nil => exact ⟨0, closed_A _⟩
  | one | pair => exact ⟨3, closed_A _⟩
  | ii => exact ⟨2, rfl⟩
  | @z w u _ g =>
    have h : Reaches machine (start (L w) r) (start w (I :: r)) :=
      ⟨1, by cases w <;> rfl⟩
    cases u with
    | stop => exact Rank.reaches_of_reaches h (g _)
    | c | d => exact h.trans ((g _).trans ⟨1, by cases r <;> rfl⟩)
  | ioi => exact ⟨5, by cases r <;> rfl⟩
  | cut _ g => exact Rank.reaches_of_reaches (beginK _ _) (g _)
  | kc _ g => exact (beginK _ _).trans ((g _).trans ⟨3, by cases r <;> rfl⟩)
  | endD _ _ g h =>
    exact Rank.reaches_of_reaches ((beginK _ _).trans ((g _).trans (secondK _ _))) (h _)
  | kd _ _ g h =>
    exact (beginK _ _).trans ((g _).trans ((secondK _ _).trans ((h _).trans
      ⟨2, by cases r <;> rfl⟩)))

end Decidability.M4N2.Heavy.H63
