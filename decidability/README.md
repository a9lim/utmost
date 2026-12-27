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
by their transition tables and asks the kernel, for every number, one of five
things (`Cell.Row`):

- a symmetry takes the machine to a smaller number;
- the machine has no halting transition;
- a structural family accepts it: a `Utmost.Family`, which is a boolean test
  on the table with a decider that a theorem proves right for every machine
  passing the test;
- its entry in the table, a closed set and a rank, passes both checks;
- a decider is filed under its number with a theorem of its own
  (`Cell.Proved`), for a machine that needs an argument of another kind.

`Cell.decidedBy_of_covered` turns those checks into `DecidedBy` for the
decider `Cell.decide`. Only the least machine of each symmetry orbit with a
halting transition that no family accepts needs an entry or a theorem, and
those are what `utmost rank M N --families …` searches.

The kernel does not visit the numbers one by one. It walks the tree of
tables digit by digit (`Cell.sweep`) and leaves a subtree as soon as the
digits read so far show that one symmetry lowers every machine below
(`Cell.prunable`), so the cost of a table is close to the cost of its
certificates.

`utmost rank M N --lean <Module> --lean-root lean --file-chunks J` emits the
table and its checks as Lean modules; the cell's own module is then a
definition and one line of proof. `lean/Decidability/M2N2.lean` is the first.
`--families` names the families (`src/family.rs` mirrors each Lean test),
`--certs` reads certificates from files in place of searching, and `--proved`
reads the machines that have theorems of their own.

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

## Class theorems

- [`one-state.md`](one-state.md) — every class `(m, 1)` and every class
  `(1, n)` is decidable, proved in Lean (`lean/Decidability/OneSymbol.lean`,
  `lean/Decidability/OneState.lean`). Both lie outside the frontier table. The
  one-state decider also settles any state of a larger machine that no
  transition leaves (`OneState.decide_restrict`).
- [`targets/2x3-structure.md`](targets/2x3-structure.md) — the `(2, 3)` class
  split by the shape of the transition table, one argument per case. Two of
  the cases are theorems for every class at once: machines that never move
  the same way twice in a row (`lean/Utmost/Frontier.lean`), and two-state
  machines in which one state cannot reach the other
  (`lean/Decidability/NeverLeft.lean`). `lean/Utmost/Family.lean` is the form
  in which such a theorem can stand in a class table. The counts come from
  [`structure/`](structure/).

## Literature check for `(2, 3)` (2026-12-25)

A web search run through Gemini on 2026-12-25 found no published or posted
proof that halting is decidable for every `(2, 3)` machine on every finite
input, and no machine-checked proof of that for `(2, 2)` or `(3, 2)` either.
What it found for these classes is restricted to the blank tape (the busy
beaver values, in Coq and Lean) or to reversible machines (T. Yokoyama,
arXiv:2611.00153, with a Lean 4 development: halting on finite inputs is
decidable for reversible machines with at most two states). It reported
that Kudlek (1996) covers `(2, 2)` and not `(2, 3)` or `(3, 2)`, and warned
that Kudlek writes `DTM(symbols, states)`, so that the `DTM(2, 3)` of a
review of that paper is `(3, 2)` here. A negative search cannot rule out
work that is not indexed, and Pavlotskaya's Russian papers were not
reached.

Two of its sources were opened here. Woods and Neary's survey (2009) says
Pavlotskaya "claimed [...], without publishing a proof" the two-state
three-symbol case, and P. Michel's survey of small machines lists the
decidability of `TM(2, 3)` as Pavlotskaya's, "(unpublished)". The rest of
its report was not checked here.

## Measurements

- [`survey.md`](survey.md) — orbit counts for `(2, 2)`, `(3, 2)`, `(2, 3)`,
  `(4, 2)` and an arbitrary-input survey of each at small spans: nothing is
  left open in the first three, and 44 machines in `(4, 2)`.
- [`certificates.md`](certificates.md) — what a Lean proof for one machine is
  made of: a closed regular set and a lexicographic rank outside it, both
  built and kernel-checked, and the six slow `(2, 3)` machines decided that
  way. Its last part is the exempt set, a third part for machines with no
  such rank, and the three `(4, 2)` machines decided with it.
- [`halters/`](halters/README.md) — a hand analysis of those six machines:
  how each computes, which configurations halt, and why four of the halting
  sets are not regular.
- [`data/`](data/) — the `(4, 2)` machines with unresolved runs at span 8 (44,
  all since settled) and at span 10 (153), with the results of the
  side-automaton search on them.

## `3x+1` machines

- [`collatz-7x2.md`](collatz-7x2.md) — not a decidability result: a machine
  with seven states and two symbols that halts on `1^n` exactly when the
  `3x+1` orbit of `n` reaches 1 (posted by Madison, 2026-12-17; proved here
  on 2026-12-26, `lean/Decidability/Collatz/M7N2.lean`). It is why the
  binary column of the table carries `C!` from `(7, 2)` up.
- [`collatz-unary.md`](collatz-unary.md) — Madison's machines at `(4, 3)`,
  `(3, 4)` and `(2, 7)`, sent with no encoding: how each runs, worked out
  here. All three are unary, from the start of her `(7, 2)`, and all three
  are proved (`lean/Decidability/Collatz/M4N3.lean`, `M3N4.lean`,
  `M2N7.lean`). With the `(7, 2)` they are the lowest cells with a halting
  `3x+1` machine.
- [`collatz-small.md`](collatz-small.md) — four halting `3x+1` machines
  found here the same day, at `(5, 3)`, `(4, 4)`, `(3, 7)` and `(2, 8)`,
  all proved (`lean/Decidability/Collatz/`): they hold `n - 1` in binary or
  ternary, so that reaching 1 is the number running out of digits. Also
  the cells where no machine was found, and why. `collatz/` has the test
  scripts and the notes of the two proof lanes.

## Active targets

- [`targets/2x3.md`](targets/2x3.md) — Pavlotskaya's (1973) unpublished
  decidability claim for `(2, 3)`. Done on 2026-12-25:
  `Decidability.M2N3.decidedBy`, and `Decidability.M3N2.decidedBy` for
  `(3, 2)`; `../lean/README.md` has the commands, and
  [`targets/2x3-docket.md`](targets/2x3-docket.md) the machines that took a
  proof of their own.
- [`targets/4x2.md`](targets/4x2.md) — Attack `(4, 2)`, the lone cell in the
  entire gap with no known Collatz-like machine.
