# Decidability Frontier (Lower Staircase)

Goal: push the **decidable** boundary up-right by proving that the halting
problem over **all finite input tapes** is decidable for new `(m, n)` classes
of single-tape deterministic Turing machines.

## Formal target (`lean/Utmost/Decidability.lean`)

A class `(m, n)` is settled as `D★` when a Lean module under
`lean/Decidability/` provides:

1. A **computable** (total, executable, zero `Classical.choice` in the term)
   decision function `decide : TM m n → Fin m → Tape n → Bool`.
2. A zero-`sorry` Lean proof `DecidedBy decide`:
   `∀ M q t, decide M q t = true ↔ Halts M (.running q t)`.

Note that machines with zero `.halt` transitions trivially never halt on any
input (`Utmost.not_halts_of_no_halt_trans`), so any decider can immediately
return `false` on them and focus exclusively on machines with at least one
`.halt` transition (matching Pavlotskaya's convention).

## From machines to a class (`lean/Utmost/Cell.lean`)

A cell is proved from a table. `Utmost.Cell` numbers the machines of a class
by their transition tables and asks the kernel, for every number, that the
machine has no halting transition, or that a symmetry takes it to a smaller
number, or that its entry in the table, a closed set and a rank, passes both
checks. `Cell.decidedBy_of_covered` turns those checks into `DecidedBy` for
the decider `Cell.decide`. Only the least machine of each symmetry orbit with
a halting transition needs an entry, which is what `utmost rank M N` searches.

`utmost rank M N --lean <Module> --lean-root lean --file-chunks J` emits the
table and its checks as Lean modules; the cell's own module is then a
definition and one line of proof. `lean/Decidability/M2N2.lean` is the first.

## Strategy notes

- **Symmetry reduction first.** Before classifying `TM m n`, quotient by:
  - state permutation (`m!`),
  - non-blank symbol permutation (`(n-1)!`),
  - left/right tape reflection (`×2`),
  - dead/unreachable states and duplicate `.halt` transitions,
  - trivial early exits (no `.halt` transition, or `.halt` unreachable in the
    state-transition graph).
- **Automated decider ladder in Rust, certificate checking in Lean.** Just as
  `blam` separates untrusted certificate discovery (`src/`) from kernel
  verification (`lean/`), the cleanest path for `(2, 3)` and `(4, 2)` is to
  partition normalized machines into structural classes whose halting problem
  over arbitrary finite inputs is decided by a small number of reusable,
  kernel-verified decision procedures (e.g., bounded-reversal / crossing-sequence
  regularity, 1-counter / pushdown reductions, monotone tape-sweep invariants,
  bounded-space / linear-bounded automata reductions).
- **Stress-test every candidate lemma.** Before formalizing a structural
  decider for a machine family in Lean, fuzz it across thousands of random and
  adversarial finite input tapes using `utmost` in Rust.

## Measurements

- [`survey.md`](survey.md) — orbit counts for `(2, 2)`, `(3, 2)`, `(2, 3)`,
  `(4, 2)` and an arbitrary-input survey of each at small spans: nothing is
  left open in the first three, and 44 machines in `(4, 2)`.
- [`certificates.md`](certificates.md) — what a Lean proof for one machine is
  made of: the closed regular set half, which is built and kernel-checked, and
  the halting half, which is open.
- [`data/4x2_open_span8.tsv`](data/4x2_open_span8.tsv) — the 44 `(4, 2)`
  machines with a start configuration of span at most 8 still unresolved.

## Active targets

- [`targets/2x3.md`](targets/2x3.md) — Close Pavlotskaya's (1973) unpublished
  decidability claim for `(2, 3)`.
- [`targets/4x2.md`](targets/4x2.md) — Attack `(4, 2)`, the lone cell in the
  entire gap with no known Collatz-like machine.
