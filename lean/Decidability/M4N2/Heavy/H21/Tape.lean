import Decidability.M4N2.Heavy.H21.Scan
import Decidability.M4N2.Heavy.H21
import Utmost.Sweep

/-!
# Realizing the right scans on #21

Return to the original orientation. On a blank left half a B
return restarts immediately and a D return halts in two steps.
Induction on the unexamined left half handles all other starts.
-/

namespace Decidability.M4N2.Heavy.H21

open Utmost Out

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

def Arrive (s : Config 4 2) (l : Word) : Out → Prop
  | stop => Settles s
  | b x => Reaches table s (exit sB l x)
  | d x => Reaches table s (exit sD l (L x))

abbrev flip (i : Fin 2) := if i == O then I else O

theorem enter (l w i) :
    Reaches table (start l (i :: O :: w)) (start (flip i :: I :: l) w) :=
  ⟨2, by rcases bit i with rfl | rfl <;> rfl⟩

theorem Scan.sound {w u} (p : Scan w u) (l) : Arrive (start l w) l u := by
  induction p generalizing l with
  | nil => exact glide l
  | @one i =>
    exact Rank.reaches_of_reaches ⟨2, by rcases bit i with rfl | rfl <;> rfl⟩
      (glide (flip i :: I :: l))
  | hit | pair => exact ⟨5, by cases l <;> rfl⟩
  | cut _ g => exact Rank.reaches_of_reaches (enter _ _ _) (g _)
  | passD _ g | passB _ g | emit _ g =>
    exact (enter _ _ _).trans ((g _).trans ⟨2, by cases l <;> rfl⟩)
  | endB _ _ g h => exact Rank.reaches_of_reaches ((enter _ _ _).trans (g _)) (h _)
  | twice _ _ g h | again _ _ g h =>
    exact (enter _ _ _).trans ((g _).trans ((h _).trans ⟨1, by cases l <;> rfl⟩))

def Jump (x w : Word) : Prop := Scan w (b x)

abbrev Termination := ∀ w, Acc Jump w

theorem jump_sound {x w} (p : Jump x w) :
    Reaches table (start [] w) (start [] x) := Scan.sound p []

theorem frontier {w} (h : Acc Jump w) : Settles (start [] w) := by
  induction h with
  | intro w _ prev =>
    obtain ⟨u, g⟩ := scans w
    cases u with
    | stop => exact g.sound []
    | b x => exact Rank.reaches_of_reaches (g.sound []) (prev _ g)
    | d x => exact Rank.reaches_of_reaches (g.sound []) ⟨2, rfl⟩

structure Left (l : Word) : Prop where
  a : ∀ w, Settles (exit sA l w)
  b : ∀ w, Settles (exit sB l w)
  d : ∀ w, Settles (exit sD l w)

theorem Left.finish {l} (h : Left l) (w) : Settles (start l w) := by
  obtain ⟨u, p⟩ := scans w
  cases u with
  | stop => exact p.sound l
  | b => exact Rank.reaches_of_reaches (p.sound l) (h.b _)
  | d => exact Rank.reaches_of_reaches (p.sound l) (h.d _)

theorem left (h : Termination) (l) : Left l := by
  induction l with
  | nil => exact ⟨fun _ => ⟨1, rfl⟩, fun w => frontier (h w), fun _ => ⟨2, rfl⟩⟩
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ⟨fun _ => ⟨1, rfl⟩, ih.finish,
        fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.a (L r))⟩
    · exact ⟨fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.b (L r)),
        fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.d (L r)),
        fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.b (I :: r))⟩

theorem settles (h : Termination) (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (left h (i :: l)).a r
    · exact (left h (i :: l)).b r
    · match r with
      | [] =>
        exact Rank.reaches_of_reaches ⟨1, by rcases bit i with rfl | rfl <;> rfl⟩
          ((left h (O :: flip i :: l)).b [])
      | j :: r =>
        exact Rank.reaches_of_reaches ⟨1, by rcases bit i with rfl | rfl <;> rfl⟩
          ((left h (j :: flip i :: l)).b r)
    · exact (left h (i :: l)).d r

def decideWith (h : Termination) : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches closed table (settles h)

theorem decided_of_termination (h : Termination) :
    MachineDecidedBy (TM.ofCode 4 2 69977620) (decideWith h) := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches closed_check (settles h)

end Decidability.M4N2.Heavy.H21
