import Decidability.M4N2.Gliders.T19M7.Readers.TriPhysical

/-!
# An M7 program with three full rewrites of a binary row

The reader is supplied once. A use of it takes seven copies of pass,
leaves another copy of the reader, and emits 59 extra bits behind it.
The next restart recovers the row in a new encoding. The header changes
on each pass and forces a halt at the fourth site.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register.Recycle

open Utmost W Result Joint Suffix Engine Engine.State Boundary

set_option maxRecDepth 16384
set_option maxHeartbeats 4800000

inductive Stage | a | b | c | d
open Stage

def advance : Stage → Stage
 | a => b
 | b => c
 | _ => d

def fuel : Nat → Word
 | 0 => []
 | n+1 => pass ++ fuel n

def reader : Word := [I,O,I,I,I,I,I,I,O,I,O,I,I,O,O,I,O,O,O,I,O,I,O,I,O,I,O,O,O,I,O,I,I,O,O,I,O,I,O,I,O]
def logBits : Word := [I,O,O,O,I,O,I,O,I,I,O,I,O,I,I,O,O,I,O,I,O,I,I,I,O,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,O,O,O,O,I,O,I,O,O,I,O,I,O,I,I,O,I]
def writeT : Word := [I,O,O,I,O,I,I,I,I,I,I,O,I,O,O,O,O,O,O,I,O,I,O,O,O,O,I,O,I,I,O,I,O,O,I,O,I,O,I]
def firstEcho : Word := [I,O,I,I,I,I,I,I,I,I,I,I,I,I,O,O,O,I,O,I,I,O,O,I,O,O,O,I,O,I]
def secondEcho : Word := [I,O,I,I,I,I,I,I,O,I,O,I,I,O,I,I,I,I,O,I,O,I,O,I,I,I,I,O,I,O]
def thirdEcho : Word := [O,O,I,O,I,I,I,I,I,I,I,I,I,I,I,O,O,I,O,I,I,I,O,I,I,I,I,I,O,I,O,I,O,I,I,O,I,O,I,O,O,I,O,I,O,O,I,O,O,O,I,O,I,I,I,O,I,O,I,O,I,O,I,O,O,I,O,I,O,I,I,O,O,O,I,O,O,O,I,O,O,O,I,O,I,O,I,I,O,I,O,I,I,O,I,I]

def record : Stage → Bool → Word
 | a, false => putB ++ writeT ++ putB ++ writeT ++ putB ++ putB
 | a, true => writeT ++ putB ++ writeT ++ putB ++ putB ++ putB
 | b, false => fuel 2 ++ firstEcho ++ fuel 2 ++ firstEcho ++ fuel 2
 | b, true => pass ++ firstEcho ++ fuel 2 ++ firstEcho ++ fuel 3
 | c, false => fuel 2 ++ secondEcho ++ fuel 2 ++ secondEcho ++ fuel 2
 | c, true => pass ++ secondEcho ++ fuel 2 ++ secondEcho ++ fuel 3
 | d, false => fuel 2 ++ thirdEcho
 | d, true => pass ++ thirdEcho ++ pass

def payload : Stage → W → W
 | a => tr [0,0,2,2,0,1,1,2,0,0,0,0,2]
 | b => tr [0,1,0,2,0,1,0,0,1,2,2,0,2]
 | _ => tr [0,1,0,1,0,2,1,0,1,2,2,0,2]

def block (j : Stage) (d : Bool) (x : W) :=
  let two := fun w => copy (copy w)
  let f := fun w => two (payload j (two (payload j w)))
  if d then copy (f (copy x)) else f (two x)

def head : Stage → Word
 | a => [I,O,I,I,O,I,I,O,O,O,O,I,I,O,O,O,I,I,O,I,I,O,I,I,O,O,O,I,I,I,I,I,I,I,I,I,I,O,I,I,O,O,I,I,O,I]
 | b => [I,I,I,O,O,I,O,O,O,I,O,I,O,I,O,I,O,O,O,I,O,O,O,I,O,I,I,O,I,I,I,I,O,I,O,I,I,O,I,O,I,O,O,O,I,O,O,O,I,O,I]
 | c => [I,I,I,I,I,I,I,O,O,O,O,I,O,O,O,O,O,O,O,O,O,I,O,I,I,O,O,O,I,O,O,O,I,O,O,O,I,O,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I]
 | d => [O,O,I,O,O,O,I,O,I,O,I,O,I,O,O,O,O,O,O,O,I,O,O,O,I,O,I,O,I,O,O,I,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I,I,O,O,I,O,I,O,O,I,O,O,O,I,O]

def data : Stage → W
 | a => tr [1,1,1,1,2,0,2,2,2,0,1,0,0,2,2] e
 | b => tr [0,0,2,2,0,1,2,2,0,2,0,0,1,0,0,1,2] e
 | c => tr [0,0,1,1,0,1,0,2,0,0,1,1,0,0,1,0,0,0,0,2,1,1] e
 | d => e

def cost : Stage → Nat
 | a => 4
 | b => 8
 | c => 1
 | d => 0

def outcome : Stage → Word
 | a => [I,O,O,O,I,O,I,O,I,O,I,O,O,O,I,O,O,O,I,O,I,I,O,I,I,I,I,O,I,O,I,I,O,I,O,I,O,O,O,I,O,O,O,I,O,I]
 | b => [O,O,I,O,O,O,O,O,O,O,O,O,I,O,I,I,O,O,O,I,O,O,O,I,O,O,O,I,O,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I]
 | c => [I,O,O,O,I,O,I,O,I,O,I,O,O,O,O,O,O,O,I,O,O,O,I,O,I,O,I,O,O,I,O,O,O,I,O,I,O,O,I,O,O,O,I,O,I,I,O,O,I,O,I,O,O,I,O,O,O,I,O]
 | d => []

variable {x : W} {j : Stage}

theorem cost_eq (h : j ≠ d) :
    put I (cost j) (O :: O :: outcome j) = I :: head (advance j) ∧
    (head j).length + 4 = (outcome j).length + cost j := by
  cases j <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem lengths (j : Stage) (i : Bool) : (record j i).length = 114 := by
  cases j <;> cases i <;> rfl

theorem separate (j : Stage) : record j false ≠ record j true := by
  cases j <;> decide +kernel

theorem start (h : j ≠ d) :
    To (go (exit e),head j) (frame (data j),[]) := by
  cases j
  · exact calcTo 46 rfl
  · exact calcTo 122 rfl
  · exact calcTo 98 rfl
  · contradiction

theorem bottom (h : j ≠ d) :
    To (probe e (data j),[]) (callT e,outcome j) := by
  cases j
  · exact calcTo 278 rfl
  · exact calcTo 216 rfl
  · exact calcTo 165 rfl
  · contradiction

theorem write (h : j ≠ d) (i : Bool) :
    To (frame x,record j i) (frame (block j i x),[]) := by
  cases j
  · cases i <;> exact calcTo 178 rfl
  · cases i <;> exact calcTo 280 rfl
  · cases i <;> exact calcTo 266 rfl
  · contradiction

theorem scan (h : j ≠ d) (i : Bool) :
    To (probe e (block j i x),[]) (probe e x,record (advance j) i) := by
  cases j
  · cases i <;> exact calcTo 1514 rfl
  · cases i <;> exact calcTo 1488 rfl
  · cases i <;> exact calcTo 2083 rfl
  · contradiction

theorem reproduce :
    To (frame x,fuel 7 ++ reader) (probe e x,reader ++ logBits) :=
  calcTo 1134 rfl

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Register.Recycle
