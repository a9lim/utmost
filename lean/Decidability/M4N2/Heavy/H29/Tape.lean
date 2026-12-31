import Decidability.M4N2.Heavy.H29.Scan
import Decidability.M4N2.Heavy.H29
import Utmost.Sweep

/-!
# Realizing the right scans on #29

Use the original orientation `---0LB_1RC0LD_0RB1RB_1LB0LA`.
The only nonhalting configurations needed by the decider are B
or C on a blank with only blanks to the right.
-/

namespace Decidability.M4N2.Heavy.H29

open Utmost Phase Out

abbrev table := machine.reflect

def closed : Mitm := Mitm.ofTables 4 2 1 2 [0, 0] [0, 1, 1, 1] 272

theorem closed_check : closed.check table = true := by decide +kernel

abbrev Settles (s) := Rank.Reaches table (Rank.settled closed) s

def exit (q : Fin 4) (l w : Word) : Config 4 2 :=
  .running q (Tape.atL l w)

abbrev start (l w : Word) := exit sB (L l) w

theorem glide (l) : Settles (start l []) := by
  obtain ⟨hl, _, hd, _⟩ := closed.wellFormed_spec 2 (Mitm.wellFormed_of_check closed_check)
  have h : closed.classL l < 1 := closed.classL_lt hl hd l
  have e : closed.classL l = 0 := by omega
  refine ⟨0, ?_⟩
  change closed.nonhalt (closed.classL l) 1 0 0 = true
  rw [e]
  rfl

def state : Phase → Fin 4
  | a => sA
  | b => sB
  | d => sD

def Arrive (s : Config 4 2) (l : Word) : Out → Prop
  | stop => Settles s
  | ret q x => Reaches table s (exit (state q) l (L x))

theorem enter (l w i) :
    Reaches table (start l (i :: O :: w)) (start (i :: I :: l) w) :=
  ⟨2, by rcases bit i with rfl | rfl <;> rfl⟩

theorem Scan.sound {w u} (p : Scan w u) (l) : Arrive (start l w) l u := by
  induction p generalizing l with
  | nil => exact glide l
  | @one i =>
    exact Rank.reaches_of_reaches ⟨2, by rcases bit i with rfl | rfl <;> rfl⟩
      (glide (i :: I :: l))
  | oi | ii => exact ⟨5, by cases l <;> rfl⟩
  | cut _ g => exact Rank.reaches_of_reaches (enter _ _ _) (g _)
  | @k _ q _ _ g =>
    exact (enter _ _ _).trans ((g _).trans ⟨2, by cases q <;> cases l <;> rfl⟩)
  | sd _ g => exact (enter _ _ _).trans ((g _).trans ⟨2, by cases l <;> rfl⟩)
  | sa _ g => exact Rank.reaches_of_reaches ((enter _ _ _).trans (g _)) ⟨1, rfl⟩
  | endB _ _ g h => exact Rank.reaches_of_reaches ((enter _ _ _).trans (g _)) (h _)
  | @sb _ _ q _ _ _ g h =>
    exact (enter _ _ _).trans ((g _).trans ((h _).trans
      ⟨1, by cases q <;> cases l <;> rfl⟩))

end Decidability.M4N2.Heavy.H29
