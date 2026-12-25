# Utmost — Lean 4 formalization

Standalone Lean 4 kernel foundation for `utmost` (no Mathlib, zero `sorry`).
Every theorem may depend at most on the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`; executable deciders (`DecidedBy`) and
UTM encoders (`StandardUTMWitness` / `UniformUTMWitness`) must be computable
(no `noncomputable`, no `Classical.choice` in the witness functions).

## Layout

- `Utmost/TM.lean` — Authoritative single-tape deterministic Turing machine
  model (`Dir`, `Action`, `TM m n`, finite-support zipper `Tape n`, `Config`,
  executable `step` and `run`).
- `Utmost/Halting.lean` — `Halts`, `HaltsFrom`, `HaltsBlank`, composition
  lemmas (`run_halted`, `run_add`), and `not_halts_of_no_halt_trans`.
- `Utmost/Decidability.lean` — `DecidedBy`, `MachineDecidedBy`, and the
  computable `hasHaltTransB` filter for machines with no halting transition.
- `Utmost/Symmetry.lean` — The symmetries `S_m × S_{n-1} × Z_2` of a class:
  state relabeling (`TM.permStates`), symbol relabeling that fixes the blank
  (`TM.permSymbols`), reflection (`TM.reflect`), and their bundle `Symmetry`.
  Each commutes with `step` and `run`, preserves `HaltsFrom`, and carries a
  decider to a decider; `decidedBy_of_representatives` reduces a class to
  orbit representatives.
- `Utmost/Closed.lean` — The two generic halves of a per-machine decision:
  `not_halts_of_invariant` (a step-closed set with no halted configuration)
  and `halts_of_measure` (a well-founded measure that every step lowers).
- `Utmost/Mitm.lean` — Closed regular set certificates: two side automata and
  a marked set of classes, the boolean `Mitm.check`, and its soundness
  `Mitm.not_halts_of_check`. `Mitm.ofTables` is the literal form
  `utmost closed … --lean` emits.
- `Utmost/Universality.lean` — `Type`-level computable universality witnesses
  (`UniformUTMWitness`, `StandardUTMWitness`) reducing arbitrary finite-tape
  binary Turing machine halting to `U`.
- `Decidability.lean` — Root import for proved decidable cells (`Decidability/M2N3.lean`, `M4N2.lean`, …).
- `Decidability/Samples.lean` — Four emitted non-halting certificates checked
  by `decide +kernel`. They exercise the format; no cell rests on them.
- `Universality.lean` — Root import for proved standard UTM cells (`Universality/M2N17.lean`, `M14N2.lean`, …).

## Building

```bash
cd lean && lake build
```
