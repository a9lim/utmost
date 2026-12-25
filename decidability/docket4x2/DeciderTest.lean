import Decidability.M4N2.Docket.CounterA
import Decidability.M4N2.Docket.CounterB

/-!
The deciders of `lean/Decidability/M4N2/Docket/` against a plain run, on
every tape of at most `maxLen` cells with the head on one of them, from
every state. Run from `lean/`, after `lake build` of the modules imported:

```bash
lake env lean ../decidability/docket4x2/DeciderTest.lean
```

Each line is (configurations, of which halt within the bound, longest halting
run, disagreements). A configuration is counted once for each way of writing
its tape with blanks at the ends.
-/

open Utmost

/-- The number of steps to a halt, if it comes within `k` steps. -/
def haltTime (M : TM 4 2) : Nat → Nat → Config 4 2 → Option Nat
  | 0, i, c => if c.isHalted then some i else none
  | k + 1, i, c => if c.isHalted then some i else haltTime M k (i + 1) (step M c)

def words : Nat → List (List (Fin 2))
  | 0 => [[]]
  | k + 1 => (words k).flatMap fun w => [0 :: w, 1 :: w]

def tapes (len : Nat) : List (Tape 2) :=
  (words len).flatMap fun w =>
    (List.range len).map fun p => ⟨(w.take p).reverse, w.getD p 0, w.drop (p + 1)⟩

def test (M : TM 4 2) (dec : Fin 4 → Tape 2 → Bool) (maxLen bound : Nat) :
    Nat × Nat × Nat × Nat := Id.run do
  let mut total := 0
  let mut halting := 0
  let mut longest := 0
  let mut bad := 0
  for len in [1:maxLen + 1] do
    for t in tapes len do
      for q in ([0, 1, 2, 3] : List (Fin 4)) do
        let d := dec q t
        let h := haltTime M bound 0 (.running q t)
        total := total + 1
        match h with
        | some i =>
          halting := halting + 1
          if i > longest then longest := i
          if !d then bad := bad + 1
        | none => if d then bad := bad + 1
  return (total, halting, longest, bad)

open Decidability.M4N2.Docket

#eval test CounterA.machine CounterA.decider 8 3000
#print axioms CounterA.decided
#print axioms CounterA.decider

#eval test CounterB.machine CounterB.decider 8 3000
#print axioms CounterB.decided
#print axioms CounterB.decider
