import Decidability.M4N2.Gliders.T19M7.Control.T19Balance

/-!
# Boolean queue operations on T19

Each record contains any function Bool → Option Bool specified by the
two entries of its table. None switches execution mode.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.FIFO

open Utmost Control Formula Balance
open Row (header)

abbrev Op := Option Bool × Option Bool
def applyOp (o : Op) (b : Bool) := if b then o.2 else o.1
def marker (b : Bool) := if b then trap else miss

def gate : Option Bool → Word
  | some false => [I,O,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O] -- 10000001000100010
  | some true => [I,I,I,I,I,I,I,O,O,O,O,I,O,O,O,O,O,I,O,I,O] -- 111111100001000001010
  | none => [I,I,I,I,I,O,O,O,O,I,O,I,O,I,O,O,I,O,I,O,O,O,I,O,O] -- 1111100001010100101000100
def record : Op → Word
  | (some false,some true) => [] --
  | (some true,some true) => [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 11100001011111111100100010001011111110000101001000100010111110000101111111001000100010
  | (some false,some false) => [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 1110000101111111110010001000101111100001011111110010001000101111111000010111001000100010111110000101111111001000100010
  | (some true,some false) => [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 1110000101111111110010001000101111111110000101001000100010111111100001011111111100100010001011111000010111111111001000100010
  | (none,none) => [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 111000010111111111001000100010111111100001010010001000101111111110000101001000100010
  | (none,some true) => [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 11100001011111111100100010001011111000010111111100100010001011111000010111111100100010001011111110000101001000100010
  | (some true,none) => [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 11100001011111111100100010001011111000010111110010001000101111111000010111111100100010001011111110000101001000100010
  | (some false,none) => [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 1110000101111111110010001000101111100001011111110010001000101111111110000101001000100010111111100001011111001000100010
  | (none,some false) => [I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,I,I,I,I,I,I,I,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O,I,I,I,I,I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 11100001011111111100100010001011111000010111111100100010001011111111111000010100100010001011111110000101111111111100100010001011111110000101001000100010
def write : Op → Word
  | (some false,some true) => [] --
  | (some true,some true) => [O,I,I,O,I,I,O,I,O,I,O,O,I,I,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0T0TT00TT0TT0T00T00T0TT0T0TTT0T00T00T0T0TTT00TT0T0
  | (some false,some false) => [O,I,I,O,I,I,O,I,O,I,O,O,I,I,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,I,I,O,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,I,I,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0T0TT00TT0TT0T00T00T0T000TT0TTT0T00T00T0T0TT00TT0TT0T00T00T0T0TTT00TT0T0
  | (some true,some false) => [O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0T0TTT00TT0TT0T00T00T0T0TTT00TT0TTT0T00T00T0TT0T0TTTT0T00T00T0T0TTT00TT0T0
  | (none,none) => [O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,O,I,O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0TT0T0TTTT0T00T00T0TT0T0TTT0T00T00T0T0TTT00TT0T0
  | (none,some true) => [O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,I,I,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,I,I,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0TT0T0TTT0T00T00T0T0TT00TT0TT0T00T00T0T0TT00TT0TT0T00T00T0T0TTT00TT0T0
  | (some true,none) => [O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,I,I,O,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,I,I,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0TT0T0TTT0T00T00T0T0TT00TT0TTT0T00T00T0T0T00TT0TT0T00T00T0T0TTT00TT0T0
  | (some false,none) => [O,I,I,O,I,I,O,I,O,I,O,I,I,O,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,I,I,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0T0T00TT0TTT0T00T00T0TT0T0TTTT0T00T00T0T0TT00TT0TT0T00T00T0T0TTT00TT0T0
  | (none,some false) => [O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,O,I,I,O,O,I,O,O,O,I,O,I,I,O,I,I,O,I,O,O,I,O,I,O,O,O,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,I,I,O,O,I,O,O,I,O,I,I,O,I,I,O,I,O,I,O,O,O,I,I,O,O,I,O,I] -- T00T00T0TT0T0TTT0T00T00T0T0TTTT00TT0TTT0T00T00T0TT0T0TTTTT0T00T00T0T0TT00TT0TT0T00T00T0T0TTT00TT0T0
def closeOp : Word := [O,O,I,I,O,I,I,I,I,I,O,O,I,O,I] -- TT00T00000TT0T0

def changed : Option Bool → Word
  | none => flag
  | some b => header ++ marker b

def tickOp (o : Op) := passOp ++ write o
def addOp (o : Op) := copyOp ++ write o

set_option maxRecDepth 50000
set_option maxHeartbeats 24000000

variable {w x y z : Word}

theorem readRecord (o : Op) :
    Replay.peel 600 [O] (record o) = some (O :: write o) := by
  rcases o with ⟨_ | (_|_), _ | (_|_)⟩ <;> decide +kernel

theorem store (o : Op) (x : Word) :
    Acts (write o) (header ++ x) (header ++ (record o ++ x)) := by
  rw [← List.append_assoc]
  apply run_ok (n := 150)
  rcases o with ⟨_ | (_|_), _ | (_|_)⟩ <;> decide +kernel

theorem preserve (o : Op) : Sends (write o) flag flag := by
  apply Balance.passed
  rcases o with ⟨_ | (_|_), _ | (_|_)⟩ <;> decide +kernel

theorem serve (o : Op) (b : Bool) :
    Sends passOp (header ++ (record o ++ marker b)) (changed (applyOp o b)) := by
  apply Balance.passed
  rcases o with ⟨_ | (_|_), _ | (_|_)⟩ <;> cases b <;> decide +kernel

theorem direct (o : Op) (v : Option Bool) :
    Sends (tickOp o) (gate v) (gate (applyOp o (v.getD true))) := by
  apply Balance.passed
  rcases o with ⟨_ | (_|_), _ | (_|_)⟩ <;> rcases v with _|(_|_) <;> decide +kernel

theorem reset (b : Bool) :
    Sends copyOp (gate (some b)) (header ++ marker b) := by
  apply Balance.passed
  cases b <;> decide +kernel

theorem endYes (v : Option Bool) : Sends closeOp (gate v) (state 4) := by
  apply Balance.passed
  rcases v with _|(_|_) <;> decide +kernel

theorem endNo : Sends closeOp header (state 0) := Balance.passed (by decide +kernel)

/-- A further, newer record executes its own writing operation on
return from the deeper pass. -/
theorem liftPass (o : Op) (h : Acts passOp (header ++ x) y)
    (a : Acts (write o) y w) (t : Acts copyOp w z) :
    Acts passOp (header ++ (record o ++ (stripe ++ x))) z := by
  have g := Row.peel_back _ peelHead h
  have u := Replay.peel_ok _ peelStripe g
  have p := Replay.peel_ok _ (readRecord o) (u.append a)
  cases p with
  | call j e =>
    cases e
    exact Replay.peel_ok _ peelHead (.call j t)

end Decidability.M4N2.Gliders.Scan.T19.Power.FIFO
