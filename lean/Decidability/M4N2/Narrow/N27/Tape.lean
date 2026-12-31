import Decidability.M4N2.Narrow.N27.Scan
import Utmost.Cell
import Utmost.Exempt
import Utmost.Sweep

/-!
# Realizing the left scans of #27

Three zeros in C launch another C scan with 101 waiting on the
right. A D return over the first 1 launches a nested scan with
just one 1 waiting, accounting for the operation `turn`.
-/

namespace Decidability.M4N2.Narrow.N27

open Utmost Out

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- Standard-format TM (4, 2): `0LB---_1LC1RD_1LA0RD_1RB0RC`. -/
def machine : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step O .L sB
  | 1, 0 => .step I .L sC
  | 1, 1 => .step I .R sD
  | 2, 0 => .step I .L sA
  | 2, 1 => .step O .R sD
  | 3, 0 => .step I .R sB
  | 3, 1 => .step O .R sC
  | _, _ => .halt

theorem code_eq : machine.code = 837678883 := by decide +kernel

/-- A, B and C on a blank with only blanks further left. -/
def closed : Mitm := Mitm.ofTables 4 2 2 1 [0, 1, 1, 1] [0, 0] 21

theorem closed_check : closed.check machine = true := by decide +kernel

abbrev Settles (s) := Rank.Reaches machine (Rank.settled closed) s

def enter (q : Fin 4) (l r : Word) : Config 4 2 := .running q (Tape.atR l r)
def launch (l r : Word) : Config 4 2 := .running sC (Tape.atL l r)
def start (w r : Word) := launch (Z w) r

theorem escape {l : Word} (r : Word) (e : closed.classL l = 0) :
    Settles (launch (O :: l) r) := by
  obtain ⟨_, hr, _, h, _, _⟩ := closed.wellFormed_spec 2
    (Mitm.wellFormed_of_check closed_check)
  have f : closed.classR r < 1 := closed.classR_lt hr h r
  have g : closed.classR r = 0 := by omega
  refine ⟨0, ?_⟩
  change closed.nonhalt (closed.classL l) 2 0 (closed.classR r) = true
  rw [e, g]
  rfl

def Arrive (s : Config 4 2) (r : Word) : Out → Prop
  | stop => Settles s
  | c x => Reaches machine s (enter sC (O :: x) r)
  | d x => Reaches machine s (enter sD x r)

variable {s s' : Config 4 2} {r w x : Word} {u : Out}

theorem Arrive.before (p : Arrive s' r u) (h : Reaches machine s s') :
    Arrive s r u := by
  cases u with
  | stop => exact Rank.reaches_of_reaches h p
  | c | d => exact h.trans p

theorem Arrive.turn (p : Arrive s (I :: r) u) : Arrive s r (N27.turn u) := by
  cases u with
  | stop => exact p
  | c | d => exact Reaches.trans p ⟨1, by cases r <;> rfl⟩

theorem Scan.sound (p : Scan w u) (r) : Arrive (start w r) r u := by
  induction p generalizing r with
  | nil | zero | two => exact escape r rfl
  | endOne =>
    exact Rank.reaches_of_reaches ⟨5, rfl⟩ (escape (l := Z []) (I :: r) rfl)
  | halt => exact ⟨5, rfl⟩
  | one => exact ⟨5, by cases r <;> rfl⟩
  | single _ h => exact (h (I :: r)).turn.before ⟨5, rfl⟩
  | pair _ h => exact (h (P r)).turn.turn.before ⟨10, rfl⟩
  | cut _ h => exact Rank.reaches_of_reaches ⟨3, rfl⟩ (h (I :: O :: I :: r))
  | reset _ h =>
    exact Reaches.trans ⟨3, rfl⟩
      (Reaches.trans (h (I :: O :: I :: r)) ⟨3, by cases r <;> rfl⟩)
  | nest _ _ g h =>
    exact (h (I :: r)).turn.before (Reaches.trans ⟨3, rfl⟩
      (Reaches.trans (g (I :: O :: I :: r)) ⟨1, rfl⟩))

end Decidability.M4N2.Narrow.N27
