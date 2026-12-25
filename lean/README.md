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
- `Utmost/Universality.lean` — `Type`-level computable universality witnesses
  (`UniformUTMWitness`, `StandardUTMWitness`) reducing arbitrary finite-tape
  binary Turing machine halting to `U`.
- `Decidability.lean` — Root import for proved decidable cells (`Decidability/M2N3.lean`, `M4N2.lean`, …).
- `Universality.lean` — Root import for proved standard UTM cells (`Universality/M2N17.lean`, `M14N2.lean`, …).

## Building

```bash
cd lean && lake build
```
