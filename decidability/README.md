# Decidability Frontier (Lower Staircase)

Work aimed at pushing the **decidable** boundary up-right: proving that the
halting problem over **all start states and all finite-support initial tapes**
is decidable for `(m, n)` classes of single-tape deterministic Turing
machines—plus mapping the `3x+1` machines inside the open gap.

## What a decidability proof looks like (`lean/Utmost/Decidability.lean`)

A class `(m, n)` has a decidability proof when a Lean module under
`lean/Decidability/` provides:

1. A computable total decision function
   `decide : TM m n → Fin m → Tape n → Bool` (no `noncomputable`, no
   `Classical.choice` in the executable term).
2. A zero-`sorry` proof `DecidedBy decide`:
   `∀ M q t, decide M q t = true ↔ Halts M (.running q t)`.

Machines with zero `.halt` transitions trivially never halt
(`Utmost.not_halts_of_no_halt_trans`), so class proofs filter them out up
front and focus on symmetry-orbit representatives with at least one `.halt`
transition (under `S_m × S_{n-1} × Z_2`: state permutation, non-blank symbol
permutation, and left/right reflection).

## How classes are assembled

Two assembly mechanisms exist in `lean/Utmost/`:

- **Digit-tree class tables (`Utmost/Cell.lean`):** Used for `(2, 2)`,
  `(2, 3)`, and `(3, 2)`. Machines are numbered in base `2mn + 1`, and
  `Cell.sweep` walks the digit tree top-down, pruning subtrees as soon as
  fixed digits guarantee a symmetry lowers every completion (`Cell.prunable`).
  Every surviving orbit representative passes by one of: no halt transition,
  a structural family (`Utmost.Family`), a checked closed regular set +
  lexicographic weighted-automaton rank (`Utmost.Mitm` + `Utmost.Rank`), or an
  individually proved decider (`Cell.Proved`). `utmost rank M N --lean …`
  emits these tables and chunked kernel checks.
- **Irreducible-core enumeration (`Utmost/Reduce.lean`, `Utmost/Enumerate.lean`):**
  Built for `(4, 2)` (55,958,553 halting orbits—too large for a flat table)
  and validated on `(3, 2)` (`Decidability.M3N2.ByCore`, 23 CPU-min vs. 2
  CPU-h for the flat table). `Reduce` lowers reducible machines to `(m - 1, n)`,
  and `Enumerate` walks least normal forms of strongly connected machines with
  per-table route/certificate hints.

A key structural fact from `(2, 3)` ([`halters/README.md`](halters/README.md)):
four of its six exponential-time machines have **non-regular halting sets**
(halting compares two unbounded counts on opposite sides of the head). Rather
than requiring a regular set `N` to equal the exact non-halting set, `Utmost`
treats `N` as a closed, halt-free regular **attractor** paired with a
lexicographic weighted-automaton rank over `ℕ` outside `N` (with optional
exempt sets in `Utmost/Exempt.lean` and finite-state descent in
`Utmost/Descent.lean`). The decider simply simulates until halt or entry into
`N`.

## Proved classes

- **`(1, n)` and `(m, 1)` (`D`):** Proved for all `n` and `m` in
  `lean/Decidability/OneState.lean` (half-tape response calculus,
  [`one-state.md`](one-state.md)) and `OneSymbol.lean`. `OneState.decide_restrict`
  also decides any state of a larger machine that is never left.
- **`(2, 2)` (`D`):** `Decidability.M2N2.decidedBy` (default build; 625
  orbit certificates).
- **`(2, 3)` (`D★`):** `Decidability.M2N3.decidedBy` (dedicated target
  `lake build M2N3`, 11.5 CPU-h, 71 MB emitted from
  `data/2x3-certs.txt.gz`). Settles Pavlotskaya's (1973) unpublished claim
  across all 230,599 halting orbits: 139,471 by `Frontier` + `NeverLeft`,
  91,117 by closed set + rank, and 11 by individual Lean theorems
  ([`targets/2x3.md`](targets/2x3.md), [`targets/2x3-docket.md`](targets/2x3-docket.md)).
- **`(3, 2)` (`D`):** `Decidability.M3N2.decidedBy` (`lake build M3N2`, 2
  CPU-h, 5.6 MB emitted from `data/3x2-certs.txt.gz`; re-proves Pavlotskaya
  1978 across 153,929 orbits: 145,667 by 6 families, 8,262 by closed set +
  rank), plus the core-route re-proof `M3N2.ByCore` (`lake build M3N2Core`).

## Active target: `(4, 2)`

`(4, 2)` is the one open cell in the gap with no known Collatz-like machine.
`Decidability.M4N2.ByCore.decidedBy_of_holes` decides it in Lean except on
282 listed tables. Kernel-checked batches have closed 231 of those since,
and the open list now has 51 (`data/4x2-holes-left.tsv`). The current state of each kind
of hole is in [`docs/STATUS.md`](../docs/STATUS.md).

The notes in [`targets/`](targets/), in the order the work went:

- **The class:**
  - [`4x2.md`](targets/4x2.md), [`4x2-structure.md`](targets/4x2-structure.md)
    and [`4x2-docket.md`](targets/4x2-docket.md): the reduction to a core.
  - [`4x2-enumeration.md`](targets/4x2-enumeration.md): the class theorem,
    its build and fold-in recipe (§7–8).
  - [`4x2-choice.md`](targets/4x2-choice.md): removing `Classical.choice`.
- **Core families:**
  - [`4x2-trail.md`](targets/4x2-trail.md);
  - [`4x2-walk.md`](targets/4x2-walk.md), [`4x2-walk-precision.md`](targets/4x2-walk-precision.md)
    and `4x2-zigzag*.md`;
  - [`4x2-extent.md`](targets/4x2-extent.md);
  - [`4x2-blocks.md`](targets/4x2-blocks.md).
- **Holes, by method:**
  - [`4x2-refine.md`](targets/4x2-refine.md),
    [`4x2-sweeps.md`](targets/4x2-sweeps.md),
    [`4x2-rounds.md`](targets/4x2-rounds.md),
    [`4x2-bounds.md`](targets/4x2-bounds.md),
    [`4x2-neither.md`](targets/4x2-neither.md),
    [`4x2-macro.md`](targets/4x2-macro.md) and
    [`4x2-toprun.md`](targets/4x2-toprun.md);
  - [`4x2-precision.md`](targets/4x2-precision.md),
    [`4x2-everywhere.md`](targets/4x2-everywhere.md),
    [`4x2-bouncers.md`](targets/4x2-bouncers.md),
    [`4x2-counters.md`](targets/4x2-counters.md),
    [`4x2-tails.md`](targets/4x2-tails.md),
    [`4x2-span.md`](targets/4x2-span.md),
    [`4x2-catd.md`](targets/4x2-catd.md) and
    [`4x2-defects.md`](targets/4x2-defects.md);
  - [`4x2-walks.md`](targets/4x2-walks.md),
    [`4x2-guess.md`](targets/4x2-guess.md),
    [`4x2-growth-induction.md`](targets/4x2-growth-induction.md),
    [`4x2-repeat.md`](targets/4x2-repeat.md),
    [`4x2-halters.md`](targets/4x2-halters.md),
    [`4x2-movers.md`](targets/4x2-movers.md) and
    [`4x2-aside2.md`](targets/4x2-aside2.md);
  - [`4x2-content.md`](targets/4x2-content.md),
    [`4x2-halter-rounds.md`](targets/4x2-halter-rounds.md),
    [`4x2-bounce.md`](targets/4x2-bounce.md),
    [`4x2-twoseg.md`](targets/4x2-twoseg.md),
    [`4x2-h4.md`](targets/4x2-h4.md),
    [`4x2-nested.md`](targets/4x2-nested.md),
    [`4x2-flat.md`](targets/4x2-flat.md),
    [`4x2-value.md`](targets/4x2-value.md),
    [`4x2-frontier.md`](targets/4x2-frontier.md),
    [`4x2-noclosed.md`](targets/4x2-noclosed.md),
    [`4x2-h1.md`](targets/4x2-h1.md),
    [`4x2-h2.md`](targets/4x2-h2.md),
    [`4x2-tcounters.md`](targets/4x2-tcounters.md),
    [`4x2-scounters.md`](targets/4x2-scounters.md),
    [`4x2-counters2.md`](targets/4x2-counters2.md),
    [`4x2-extend.md`](targets/4x2-extend.md),
    [`4x2-movers2.md`](targets/4x2-movers2.md),
    [`4x2-garbage.md`](targets/4x2-garbage.md),
    [`4x2-gliders.md`](targets/4x2-gliders.md),
    [`4x2-h6.md`](targets/4x2-h6.md),
    [`4x2-growth.md`](targets/4x2-growth.md),
    [`4x2-bincounter.md`](targets/4x2-bincounter.md),
    [`4x2-triage.md`](targets/4x2-triage.md),
    [`4x2-seas.md`](targets/4x2-seas.md),
    [`4x2-m4.md`](targets/4x2-m4.md),
    [`4x2-h6s.md`](targets/4x2-h6s.md),
    [`4x2-seas2.md`](targets/4x2-seas2.md),
    [`4x2-crawlers.md`](targets/4x2-crawlers.md),
    [`4x2-narrow.md`](targets/4x2-narrow.md),
    [`4x2-bouncers2.md`](targets/4x2-bouncers2.md),
    [`4x2-inert.md`](targets/4x2-inert.md),
    [`4x2-counters3.md`](targets/4x2-counters3.md),
    [`4x2-easy.md`](targets/4x2-easy.md),
    [`4x2-t18.md`](targets/4x2-t18.md),
    [`4x2-seas3.md`](targets/4x2-seas3.md),
    [`4x2-nested-counter.md`](targets/4x2-nested-counter.md),
    [`4x2-few.md`](targets/4x2-few.md),
    [`4x2-bouncers3.md`](targets/4x2-bouncers3.md),
    [`4x2-crawlers2.md`](targets/4x2-crawlers2.md),
    [`4x2-counters4.md`](targets/4x2-counters4.md),
    [`4x2-few2.md`](targets/4x2-few2.md),
    [`4x2-family2.md`](targets/4x2-family2.md),
    [`4x2-bouncers4.md`](targets/4x2-bouncers4.md),
    [`4x2-growing.md`](targets/4x2-growing.md),
    [`4x2-zigzags.md`](targets/4x2-zigzags.md),
    [`4x2-gliders2.md`](targets/4x2-gliders2.md),
    [`4x2-few6.md`](targets/4x2-few6.md) and
    [`4x2-block-bouncers.md`](targets/4x2-block-bouncers.md).

## `3x+1` machines in the gap (`lean/Decidability/Collatz/`)

Each module proves
`halts_iff_collatz : 1 ≤ n → (HaltsFrom machine qA (startTape n) ↔ ∃ k, iter collatz k n = 1)`
in the default `lake build`:

- **Active minimal halting `3x+1` antichain (`C✓`):** Madison's (`@madis_sins`)
  four unary machines: `(7, 2)` ([`collatz-7x2.md`](collatz-7x2.md),
  `M7N2.lean`), `(4, 3)` (`M4N3.lean`), `(3, 4)` (`M3N4.lean`), and `(2, 7)`
  (`M2N7.lean`, [`collatz-unary.md`](collatz-unary.md)).
- **Dominated halting `3x+1` machines:** Four binary/ternary machines proved
  at `(5, 3)`, `(4, 4)`, `(3, 7)`, and `(2, 8)` (`M5N3.lean`, `M4N4.lean`,
  `M3N7.lean`, `M2N8.lean`, sharing `Ternary.lean`;
  [`collatz-small.md`](collatz-small.md)).

## Index of notes and data

- [`one-state.md`](one-state.md) — Half-tape response calculus for `(1, n)`.
- [`survey.md`](survey.md) — Small-span surveys and orbit counts for `(2, 2)`,
  `(3, 2)`, `(2, 3)`, and `(4, 2)`.
- [`certificates.md`](certificates.md) — Closed regular sets, weighted-automaton
  ranks, and exempt sets.
- [`halters/README.md`](halters/README.md) — Hand analysis of the six
  exponential-time `(2, 3)` machines and proof that four halting sets are
  non-regular.
- [`targets/2x3-structure.md`](targets/2x3-structure.md) — Structural case
  split of `(2, 3)` and family counts (from [`structure/`](structure/)).
- [`data/`](data/) — Compressed certificate stores (`2x3-certs.txt.gz`,
  `3x2-certs.txt.gz`, `4x2-certs-docket.txt.gz`), proved-docket TSVs, and
  uncertified `(4, 2)` lists.

## Literature note on `(2, 3)`

Both Woods & Neary's 2009 survey and Michel's 2015 survey list `TM(2, 3)` as
claimed by Pavlotskaya (1973) without a published proof; no published or
machine-checked arbitrary-input decidability proof for `(2, 3)` was found in
the literature. Note that Kudlek (1996) uses `DTM(symbols, states)` order, so
`DTM(2, 3)` there refers to `(3, 2)`.
