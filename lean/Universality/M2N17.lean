import Universality.M2N17.Machine

/-!
# A universal Turing machine with 2 states and 17 symbols

`witness : StandardUTMWitness machine` for the machine

`gLAgLA4RA1RA3LA7RA9RA5LA5RA8LA8LB2LBdRAeLAfRB---0RA_2LB0RB0RB4RB1LBaRA7RB6LB9RB6LB5RAdRBdRBcLBgRBgLAbLB`

defined in `M2N17/Program.lean`: Rogozhin's `(2,18)` machine (*Small universal
Turing machines*, TCS 168, 1996) without the symbol `b3`. It simulates 2-tag
systems through an intermediate model, family programs:

- `M2N17/Program.lean`: the machine, the model, the tape of a program, and the
  translation `compile` from 2-tag systems to programs;
- `M2N17/Transform.lean`: `transformSpec`, the program of a 2-tag system makes
  only legal steps and halts exactly when the system does;
- `M2N17/Machine.lean`: `machineSpec`, the machine halts on the tape of a
  program exactly when the program does, on legal runs.

The design, what it replaced, and the simulations that came before the proof
are in `universality/2x17.md`.
-/

namespace Utmost

namespace M2N17

open List (replicate)

/-- The machine simulates every 2-tag system in normal form, from one start
    state. -/
def tagWitness : UniformTwoTagUTMWitness machine fun _ S w => S.Normal w where
  startState := q1
  encodeTape S w := encodeTape (compile S) (encWord S w)
  correct S w h :=
    (machineSpec _ _ (transformSpec S w h).1).trans (transformSpec S w h).2

/-- A standard universal Turing machine with 2 states and 17 symbols. -/
def uniformWitness : UniformUTMWitness machine := tagWitness.toUniformOfNormal

/-- A standard universal Turing machine with 2 states and 17 symbols. -/
def witness : StandardUTMWitness machine := uniformWitness.toStandard

/-! ## A run of the model

Rogozhin's example, `a₀ → a₁ a₀ a₂`, `a₁ → a₀`, `a₂` halts, from `a₁ a₀ a₀`.
The literals are the ones `universality/scripts/nest217.py` computes. -/

namespace Example

def sys : TwoTag (Fin 3) where
  prod i := match i.val with
    | 0 => some [1, 0, 2]
    | 1 => some [0]
    | _ => none

example : compile sys =
    [[1], [34], [34, 4, 2], [21, 35, 27, 8, 35, 19, 38, 35, 38, 36, 35, 4, 2],
     [7, 35, 19, 36, 35, 4, 2], [35, 35, 4, 2], [34, 35]] := by decide

example : encWord sys [1, 0, 0] = [22, 35, 27, 8, 35, 19, 8, 35, 19] := by decide

/-- The program reads its halting address after 13 steps, all of them legal. -/
example : (compile sys).isHalted
    (iter (compile sys).step 13 ((compile sys).init (encWord sys [1, 0, 0]))) = true := by
  decide +kernel

example : (List.range 14).all (fun n => (compile sys).legalAt
    (iter (compile sys).step n ((compile sys).init (encWord sys [1, 0, 0])))) = true := by
  decide +kernel

/-- The machine itself on a program of two families: one cycle, whose count
    crosses a fresh terminator, then a halting address. The model takes one
    legal step and halts; the machine halts after exactly 566 steps. -/
example : Prog.legalAt [[2], [1, 1]] (Prog.init [[2], [1, 1]] [2, 0, 5, 5]) = true ∧
    Prog.step [[2], [1, 1]] (Prog.init [[2], [1, 1]] [2, 0, 5, 5]) = ⟨[5, 5, 2, 1], [false, true]⟩ ∧
    Prog.legalAt [[2], [1, 1]] ⟨[5, 5, 2, 1], [false, true]⟩ = true ∧
    Prog.isHalted [[2], [1, 1]] ⟨[5, 5, 2, 1], [false, true]⟩ = true := by
  decide

example : (run machine 565 (.running q1 (encodeTape [[2], [1, 1]] [2, 0, 5, 5]))).isHalted = false ∧
    (run machine 566 (.running q1 (encodeTape [[2], [1, 1]] [2, 0, 5, 5]))).isHalted = true := by
  decide +kernel

/-- One family, used once and so left stale, then the address inside its
    terminator: the machine still halts, after exactly 633 steps. -/
example : (run machine 632 (.running q1 (encodeTape [[1, 1]] [0, 1]))).isHalted = false ∧
    (run machine 633 (.running q1 (encodeTape [[1, 1]] [0, 1]))).isHalted = true := by
  decide +kernel

/-- End to end through the encoder: the system with one symbol, which halts.
    The machine halts on its tape after exactly 2249 steps. -/
def sys1 : TwoTag (Fin 1) where
  prod _ := none

example : compile sys1 = [[1], [12], [12, 4, 2], [13, 13, 4, 2], [12, 13]] ∧
    encWord sys1 [0, 0] = [16, 13, 16, 16, 13, 16] := by decide

example : (run machine 2248 (.running q1 (tagWitness.encodeTape sys1 [0, 0]))).isHalted = false ∧
    (run machine 2249 (.running q1 (tagWitness.encodeTape sys1 [0, 0]))).isHalted = true := by
  decide +kernel

end Example

end M2N17

end Utmost
