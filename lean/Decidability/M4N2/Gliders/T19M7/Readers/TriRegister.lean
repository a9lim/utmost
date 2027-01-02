import Decidability.M4N2.Gliders.T19M7.Trits.TriMachine

/-!
# Write and inspect the first bit of an arbitrary stored row

All commands are binary programs from TriJoint, in program order.
The data are trit strings. There are two equally long writers and a
single reader. Reading uses the same computation on both boundaries
up to a response at the oldest record.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register

open Utmost W Result Joint Suffix Engine Engine.State

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def tr : List Nat → W → W
 | [], x => x
 | 0 :: a, x => o (tr a x)
 | 1 :: a, x => i (tr a x)
 | _ :: a, x => t (tr a x)

def top (x : W) := tr [1,1,0,2] x
def frame (x : W) := State.go (exit (top x))
def probe (b x : W) := callT (tr [1,0,1,0,1,0] (jump b x))
def copy (x : W) := tr [0,1,0,2] x
def alt (x : W) := tr [0,1,0,0,1,2,1,2,0,0,0,1,2,1,0,2] x

def putB : Word := [I,O,O,I,O,O,I,O,I]
def putAlt : Word := [I,I,I,O,O,O,O,O,O,O,I,I,I,I,O,I,I,I,I,O,O,O,O,I,I,O,O,O,I,I,O,O,I,I,O,I]
def readB : Word := [I,O,O,I,O,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O,O,I]

def pass : Word := [I,O,I,I,I,I,O,I,O]
def across : Word := [I,O,I,I,O,I,O,I,I,O,O,I,O,O,O,I,O,I]
def finishB : Word := pass ++ [I,O,I,I,O,I,O,O,I]

variable {b x y : W} {w u z : Word} {s l f : State} {r : Tri.Result}

theorem writeB : Same b (frame x,putB) (frame (copy x),[]) :=
  calculate 13 rfl

theorem writeAlt : Same b (frame x,putAlt) (frame (alt x),[]) :=
  calculate 36 rfl

theorem inspect : Same b (frame x,readB) (probe b x,finishB) :=
  calculate 184 rfl

theorem copy_effect : Same b (probe b (copy x),[]) (probe b x,pass) :=
  calculate 112 rfl

theorem alt_effect : Same b (probe b (alt x),[]) (probe b x,pass ++ across ++ pass) :=
  calculate 371 rfl

theorem done : Same b (frame x,finishB) (frame (copy (copy x)),[]) :=
  calculate 35 rfl

theorem relay : Same b (go (exit (i x)),pass) (go (exit (i (tr [1,0,2,0] x))),[]) :=
  calculate 19 rfl

theorem relay2 : Same b (go (exit (i x)),across)
    (go (exit (i (tr [1,0,2,0,1,0,2,0] x))),[]) :=
  calculate 31 rfl

def mark (x : W) := go (nextW (tr [2,1,2,2,1,0,1,0,2] x))

theorem mark_write : Same b (mark x,[O,I,O,O,O,I,O,O]) (mark (tr [1,1,1,0] x),[]) :=
  calculate 130 rfl

theorem join (g : Same b (s,w) (l,[])) (h : Same b (l,u) (f,z)) :
    Same b (s,w ++ u) (f,z) := (g.append u).chain h

def writer : Bool → Word
 | false => putB ++ putB ++ putB ++ putB
 | true => putAlt

def letter : Bool → W → W
 | false, x => copy (copy (copy (copy x)))
 | true, x => alt x

def code : Bool → Word
 | false => pass ++ pass ++ pass ++ pass
 | true => pass ++ across ++ pass

theorem lengths (d : Bool) : (writer d).length = 36 ∧ (code d).length = 36 :=
  by cases d <;> decide

theorem write (d : Bool) : Same b (frame x,writer d) (frame (letter d x),[]) := by
  cases d
  · exact join (join (join writeB writeB) writeB) writeB
  · exact writeAlt

theorem scan (d : Bool) :
    Same b (probe b (letter d x),[]) (probe b x,code d) := by
  cases d
  · exact calculate 448 rfl
  · exact alt_effect

def emit : List Bool → Word
 | [] => []
 | d :: ds => writer d ++ emit ds

def echoes : List Bool → Word
 | [] => []
 | d :: ds => code d ++ echoes ds

def store : List Bool → W → W
 | [], x => x
 | d :: ds, x => store ds (letter d x)

theorem write_row (ds : List Bool) :
    Same b (frame x,emit ds) (frame (store ds x),[]) := by
  induction ds generalizing x with
  | nil => exact fun _ _ => Iff.rfl
  | cons d _ ih => exact join (write d) ih

theorem scan_row (ds : List Bool) :
    Same b (probe b (store ds x),[]) (probe b x,echoes ds) := by
  induction ds generalizing x with
  | nil => exact fun _ _ => Iff.rfl
  | cons d ds ih => exact (ih (x := letter d x)).chain ((scan d).append (echoes ds))

def embellish (x : W) := tr [1,0,2,0,1,0,2,0,1,0,2,0,1,0,2,0] x

theorem erase (d : Bool) : Same b (go (exit (i x)),code d) (go (exit (i (embellish x))),[]) := by
  cases d
  · exact calculate 76 rfl
  · exact calculate 69 rfl

def expand : Nat → W → W
 | 0, x => x
 | n+1, x => expand n (embellish x)

theorem erase_row (ds : List Bool) :
    Same b (go (exit (i x)),echoes ds) (go (exit (i (expand ds.length x))),[]) := by
  induction ds generalizing x with
  | nil => exact fun _ _ => Iff.rfl
  | cons d ds ih => exact join (erase d) ih

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register
