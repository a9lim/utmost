import Utmost.Halting
import Utmost.Simulation

/-!
# Grill Tag

A cyclic tag system in which every appendant is a *grill*, `0`, `010`,
`01010`, …: a program is a list of run lengths, the word is a queue of bits,
and a step removes the first bit and, if it was a `1`, appends the grill of
the run the pointer is at. The pointer moves on by one run at every step,
whatever the bit, and wraps round. The system halts when the word is empty.

The language is ais523's (2019; proved to simulate tag systems in 2023,
<https://esolangs.org/wiki/Grill_Tag>). It is the intermediate system of the
two-state, fourteen-symbol machine of
<https://codegolf.stackexchange.com/a/265539>; `universality/2x14.md` has the
account.

This file is the model only, and the form a machine's simulation of it takes
(`GrillTagUTMWitness`).
-/

namespace Utmost

/-- The grill with `n` ones: `0 (1 0)^n`. -/
def grill : Nat → List Bool
  | 0 => [false]
  | n + 1 => false :: true :: grill n

theorem length_grill (n : Nat) : (grill n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [grill, ih]; omega

namespace GrillTag

/-- A word and the number of steps taken so far, which is the pointer into
    the program before it is reduced modulo the program's length. -/
structure Config where
  word : List Bool
  ptr : Nat
  deriving DecidableEq, Repr

/-- The run the pointer `p` is at. -/
def runAt (runs : List Nat) (p : Nat) : Nat := runs.getD (p % runs.length) 0

/-- One step: remove the first bit, and append the grill of the current run
    if the bit was a one. The empty word is left as it is. -/
def step (runs : List Nat) : Config → Config
  | ⟨[], p⟩ => ⟨[], p⟩
  | ⟨b :: w, p⟩ => ⟨if b then w ++ grill (runAt runs p) else w, p + 1⟩

/-- The start configuration on the word `w`. -/
def init (w : List Bool) : Config := ⟨w, 0⟩

/-- The program `runs` empties the word `w`. -/
def Halts (runs : List Nat) (w : List Bool) : Prop :=
  ∃ k, (iter (step runs) k (init w)).word = []

end GrillTag

/-- Computable witness that `U` simulates Grill Tag from one start state: on
    the finite tape `encodeTape runs w`, `U` halts exactly when the program
    `runs` empties the word `w`. -/
structure GrillTagUTMWitness {m n : Nat} [NeZero n] (U : TM m n) where
  startState : Fin m
  encodeTape : List Nat → List Bool → Tape n
  correct : ∀ (runs : List Nat) (w : List Bool), runs ≠ [] →
    (HaltsFrom U startState (encodeTape runs w) ↔ GrillTag.Halts runs w)

end Utmost
