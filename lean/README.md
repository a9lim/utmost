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
- `Utmost/Rank.lean` — The halting half of a per-machine decision: a list of
  weighted automata over a `Mitm`'s side automata whose values fall
  lexicographically at every step outside the closed set (`Rank.check`), the
  decider that simulates until the machine halts or enters the set
  (`Rank.decide`), and `machineDecidedBy_of_rank`.
- `Utmost/Cell.lean` — From one machine to a class. Machines are numbered by
  their tables (`TM.code`, `TM.ofCode`); a row of a class table passes
  (`Cell.rowOK`) if the machine has no halting transition, or a symmetry
  lowers its code, or its certificate checks. `Cell.decide` is the decider of
  the class and `Cell.decidedBy_of_covered` its correctness, from kernel
  checks of the rows in chunks. This is what every decidable cell reuses.
- `Utmost/Universality.lean` — `Type`-level computable universality witnesses
  (`UniformUTMWitness`, `StandardUTMWitness`) reducing arbitrary finite-tape
  binary Turing machine halting to `U`.
- `Utmost/Simulation.lean` — Many-steps-to-one simulation between two step
  functions: `halts_iff_of_simulation` gives halting equivalence from a
  relation under which each source step is matched by at least one target
  step and halting is matched eventually. `run_eq_iter` and `halts_iff_iter`
  connect it to `run` and `Halts`.
- `Utmost/TwoTag.lean` — The intermediate model for universality proofs:
  2-tag systems `TwoTag α` (`prod : α → Option (List α)`, `none` for a halting
  symbol) with `step`, `run`, `isHalted`, `Halts`. Also the pass lemmas
  (`Steps.pass_even`, `Steps.pass_odd`) for reading a whole word,
  `TwoTag.relabel` for moving a system to `Fin k`, and the normal form
  `TwoTag.Normal` (last symbol the only halting symbol, no empty production,
  no word shorter than two on the run).
- `Utmost/CockeMinsky.lean` — The computable translation of a binary Turing
  machine `M : TM m 2`, start state `q` and tape `t` into
  `tagSystem M : TwoTag (Fin (2 + 44 m))` and `tagWord M q t`, with
  `halts_tagSystem_iff : (tagSystem M).Halts (tagWord M q t) ↔ HaltsFrom M q t`
  and `normal_tagSystem`.
- `Utmost/TagUniversality.lean` — The bridge a universality proof consumes:
  `TwoTagUTMWitness U C` (a computable encoder under which `U` halts exactly
  when a 2-tag system of the class `C` does) and
  `TwoTagUTMWitness.toStandardOfNormal`, which turns a witness for systems in
  normal form into `StandardUTMWitness U`. `UniformTwoTagUTMWitness` is the
  fixed-start-state version.
- `Decidability.lean` — Root import for proved decidable cells (`Decidability/M2N3.lean`, `M4N2.lean`, …).
- `Decidability/Samples.lean` — Four emitted non-halting certificates checked
  by `decide +kernel`. They exercise the format; no cell rests on them.
- `Decidability/M2N2.lean` — The class `(2, 2)`: `Decidability.M2N2.decide` and
  `Decidability.M2N2.decidedBy : DecidedBy decide`. Its table,
  `Decidability/M2N2/Table.lean` and the modules under `Decidability/M2N2/Table/`,
  is emitted by
  `utmost rank 2 2 --lean Decidability.M2N2.Table --lean-root lean --file-chunks 2`
  and is not edited by hand.
- `Universality.lean` — Root import for proved standard UTM cells (`Universality/M2N17.lean`, `M14N2.lean`, …).

## Building

```bash
cd lean && lake build
```
