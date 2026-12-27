import Utmost.GeneraToCounter

open Utmost Utmost.GeneraToCounter Utmost.CounterQueue

#print axioms Utmost.GeneraToCounter.halts_iff
#print axioms Utmost.GeneraToCounter.simulates
#print axioms Utmost.GeneraToCounter.table
#print axioms Utmost.GeneraToCounter.packets
#print axioms Utmost.GeneraToCounter.Row.generation
#print axioms Utmost.GeneraToCounter.Row.stop
#print axioms Utmost.GeneraToCounter.halts_gstep_iff

#check @Utmost.GeneraToCounter.table
#check @Utmost.GeneraToCounter.packets
#check @Utmost.GeneraToCounter.halts_iff
#check @Utmost.GeneraToCounter.simulates
#check @Utmost.GeneraToCounter.Rel

/-- Three symbols, halt = 2. From [0]: [1,1] at pos true; then [0,0,0,2]. -/
def G1 : Genera 3 where
  odd := fun _ => true
  prod := fun x p =>
    if x.val = 0 then (1, 1)
    else if x.val = 1 then (if p then (0, 0) else (0, 2))
    else (2, 2)
  halt := 2

/-- Run until the queue is empty; the number of steps, or none out of fuel. -/
def runOut {α : Type} (T : Table α) : Nat → Nat → Cfg α → Option Nat
  | 0, _, _ => none
  | fuel + 1, n, c =>
    match T.tick c with
    | none => some n
    | some c' => runOut T fuel (n + 1) c'

#eval (iter G1.step 1 (Genera.init [0])).word
#eval (iter G1.step 2 (Genera.init [0])).word
#eval (table G1).letters.length
#eval runOut (table G1) 100000 0 ⟨0, packets [0]⟩

/-- No halt symbol reachable: 0 -> (0,1) / (1,0), 1 -> (1,1) / (0,0); widths mixed. -/
def G2 : Genera 3 where
  odd := fun x => x.val = 0
  prod := fun x p =>
    if x.val = 0 then (if p then (1, 0) else (0, 1))
    else (if p then (0, 0) else (1, 1))
  halt := 2

/-- The steps at which the queue, spacers dropped, is `packets` of a given word at the given counter. -/
def hits {k : Nat} (T : Table (Item k)) (target : List (Item k)) (q : Nat) :
    Nat → Nat → Cfg (Item k) → List Nat
  | 0, _, _ => []
  | fuel + 1, n, c =>
    let rest := match T.tick c with
      | none => []
      | some c' => hits T target q fuel (n + 1) c'
    if c.pos = q ∧ c.data.filter (· ≠ Item.space) = target then n :: rest else rest

def genN (G : Genera 3) (w : List (Fin 3)) (n : Nat) := iter G.step n (Genera.init w)

#eval (List.range 5).map fun n => ((genN G2 [0, 1, 0] n).word, (genN G2 [0, 1, 0] n).pos)
#eval (List.range 4).map fun n =>
  (hits (table G2) (packets (genN G2 [0, 1, 0] n).word) (phase (genN G2 [0, 1, 0] n).pos)
    40000 0 ⟨0, packets [0, 1, 0]⟩).take 3
#eval runOut (table G2) 40000 0 ⟨0, packets [0, 1, 0]⟩
