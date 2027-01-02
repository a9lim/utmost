# Current state and open docket

What is proved, what is open, and where each open line stands. The public
table is in [`README.md`](../README.md). How each result was reached, and the
routes that failed, are in the notes under
[`decidability/`](../decidability/README.md) and
[`universality/`](../universality/README.md), linked below.

Last updated: 2027-01-02.

## At a glance (`[2, 14]²`)

- **Open: 24 cells.**
  - `?` (no Collatz-like machine known): `(4, 2)` alone.
  - `c`: the Collatz-like antichain `(5, 2)`, `(3, 3)`, `(2, 4)` (Michel
    1993/2004/2014), with `(6, 2)`, `(2, 5)` and `(2, 6)` above it.
  - `C✓`: Madison's halting `3x+1` machines at `(7, 2)`, `(4, 3)`,
    `(3, 4)` and `(2, 7)`, proved in Lean here, with 13 `C` cells above
    them.
- **Decidable antichain:** `(1, n)` for every `n`, `(2, 3)` (`D★`),
  `(3, 2)`, and `(m, 1)` for every `m`, with `(2, 2)` below them. All are
  Lean-verified.
- **Standard universal antichain:** `(11, 2)` `U★`, `(7, 3)` `U★`, `(5, 4)`
  `U★`, `(4, 5)` `U✓`, `(3, 7)` `U★`, `(2, 13)` `U✓`. All 142 universal
  cells of the square are Lean-verified or implied by one.
- **Builds:**
  - `cd lean && lake build`: 216 jobs, no Mathlib, no `sorry`.
  - `cd lean-upstream && lake exe cache get && lake build`: 2,781 jobs with
    Mathlib. This checks `(13, 2)` by its author's proof, joins `(5, 4)`
    to that proof and compiles binary machines for `(11, 2)`, `(12, 2)`,
    `(7, 3)` and `(3, 7)`.

## Decidable antichain (every start state, every finite tape)

| Cell | Mark | Prior work | Lean theorem & module | Axioms (decider / proof) | Build / notes |
|---|---|---|---|---|---|
| `(1, n)` | `D` | Hermann (1968) | `Utmost.OneState.decidedBy` (`Decidability/OneState.lean`) | none / `+choice` | Default build; half-tape response calculus ([`one-state.md`](../decidability/one-state.md)). |
| `(m, 1)` | `D` | Trivial | `Utmost.OneSymbol.decidedBy` (`Decidability/OneSymbol.lean`) | none / none | Default build. |
| `(2, 2)` | `D` | Pavlotskaya (1973), Kudlek (1996) | `Decidability.M2N2.decidedBy` (`Decidability/M2N2.lean`) | `propext, Quot.sound` / same | Default build; 625 orbit certificates. |
| `(2, 3)` | `D★` | Claimed unpublished by Pavlotskaya (1973) | `Decidability.M2N3.decidedBy` (`Decidability/M2N3.lean`) | `propext, Quot.sound` / `+choice` | `lake build M2N3` (2,667 jobs, 11.5 CPU-h, 71 MB emitted from `decidability/data/2x3-certs.txt.gz`). 230,599 halting orbits: 139,471 by `Frontier` + `NeverLeft`, 91,117 by closed set + rank, 11 by individual theorems. |
| `(3, 2)` | `D` | Pavlotskaya (1978) | `Decidability.M3N2.decidedBy` (`Decidability/M3N2.lean`) | `propext, Quot.sound` / `+choice` | `lake build M3N2` (471 jobs, 2 CPU-h, 5.6 MB emitted from `decidability/data/3x2-certs.txt.gz`). 153,929 halting orbits: 145,667 by 6 families, 8,262 by closed set + rank. Also by the core route (`lake build M3N2Core`). |

## Standard universal antichain (finite tape, explicit halt)

The witnesses in `lean/` have computable encoders and rest on `propext` and
`Quot.sound` (default build). `(13, 2)`'s witness comes from its author's
Mathlib proof in `lean-upstream/` and is `noncomputable`: upstream chooses
the simulated machine's layout from an existence proof. `words_complete`
carries the computability claim there, as RE-completeness under primitive
recursive reductions. `(5, 4)` is proved in `lean/` to simulate the same
queue and joined to that proof, with the same split. The `(7, 3)` proof
also uses the upstream controller. Its compiler numbers a list of symbols
explicitly, so the uniform witness is executable. Its proofs use the usual
Mathlib axioms. The `(3, 7)` machine uses the same compiler. The
`(11, 2)` and `(12, 2)` machines share the packet layout and stack
simulation and use a separate sampling theorem in `Upstream.Paired.Trace`.

- **`(11, 2)`, `U★` (here)**
  `1RC1RB_0RF0RA_1RE1RD_1RB1RC_---0RG_0LJ0LJ_0RH1RG_0RI1RH_0RD1RG_0LK1LJ_0RA1LJ`
  (21 moves and a halt, start in A on the leading 0).
  - Deletes keep advancing on an empty queue. The next sample detects
    exhaustion. The compiler proves that such a sample exists. The
    tokens are `0111` and `011111`, each with a single zero.
  - `Utmost.M11N2.lift` verifies the physical implementation.
    `Upstream.M11N2.uniformWitness` is executable, and
    `Upstream.M11N2.fixed_prefix_complete` gives RE-completeness
    with a fixed prefix and binary suffix.
  - [Proof and examples](../universality/11x2.md). The same 40-bit
    input as for `(12, 2)` exercises all 22 entries in 1,729 steps.

- **`(12, 2)`, `U★` (here)**
  `1RC1RB_0RF0RA_1RE1RD_1RB1RC_0LK0RH_0RG0LK_---1LE_0RI1RH_0RJ1RI_0RL1RH_0LL1LK_0RA1LK`
  (23 moves and a halt, start in A on the leading 0).
  - The program grows one cell at each end. Every command consumes a bit
    of data. Sampling only between two ones keeps the return walk clear.
    The appendants are `0111111` and `011111111`.
  - `Utmost.M12N2.lift` transfers a guarded queue simulation to the table.
    `Upstream.M12N2.uniformWitness` is executable and
    `Upstream.M12N2.fixed_prefix_complete` gives RE-completeness with
    a literal fixed prefix and variable binary suffix.
  - [Proof and examples](../universality/12x2-utm.md). A 40-bit input
    exercises the whole table in 1,623 steps.

- **`(13, 2)`, `U✓` (`haskallcurry/UTMs`):**
  `0RB1RA_0RE1RB_1RF1RC_0RJ0LC_1RH1RA_0RI0LG_0LH1LG_1LD1LG_---1LG_0RA1RK_0RJ1RL_0RC1RM_1RL0RJ`
  (25 instructions + halt, start state `G`).
  - It runs a parity bit queue: a push appends `1 0 1` or `0 1 0 1` by the
    parity of zeros in the queue, and a pop of the empty queue halts.
  - `lean-upstream/` builds upstream at commit `07f5d3c` and joins it entry
    for entry to `Utmost.TM 13 2` (`Upstream.M13N2.uniformWitness`,
    `Upstream.M13N2.words_complete`).
  - Notes: [`13x2.md`](../universality/13x2.md).
- **`(7, 3)`, `U★`**
  `1RC1RA1RB_2RD2RB2RA_1LF0RB0RB_1RC0LG0LG_---1LE2LF_0LG2LE1LF_0RA1LG2LG`
  (20 instructions + halt, start in `A` on the first digit).
  - Every command consumes a bit. A sample appends `10` for odd parity
    of the remaining queue and `110` for even. The register and data
    share the outward scan. The return scan detects an empty queue.
  - `Utmost.M7N3.halts_iff` in the default build proves the simulation
    for every power-of-two command period. `Upstream.M7N3.uniformWitness`
    in `lean-upstream/` supplies an executable encoder. The register can
    even be fixed for RE-complete halting (`fixed_program_complete`).
  - [Machine, compiler and a 194-step example](../universality/7x3.md).
- **`(5, 4)`, `U★` (PQ54):**
  `1LD1LA2LB3LA_1LA2LB1LA3LE_0LA1RC2RD3RC_1RD2RC1RD3RC_---3RC3RC3LE`
  (19 instructions + halt, start state `C` on the blank right of the
  register).
  - It runs haskallcurry's parity queue with each append fused to the delete
    after it, on an integrate-then-difference register. Going left, `A` and
    `B` write running parities; coming back, `C` and `D` difference them,
    which restores the register shifted one place.
  - So each round trip rotates the program, and the register's parity is
    the current command. Any cyclic program with an even number of deletes
    can be stored.
  - In Lean:
    - `Utmost.M5N4.halts_iff` (`Universality/M5N4.lean`, default build):
      from a turn of the program, the machine halts exactly when the program
      deletes from an empty queue.
    - `Upstream.M5N4.uniformWitness` and `Upstream.M5N4.words_complete`
      (`lean-upstream/Upstream/M5N4.lean`) join it to upstream's `(13, 2)`
      run, group for group, with an explicit layout.
    - `fixed_program_complete`: one fixed register suffices, with only the
      queue varying.
  - Checked end to end against upstream's own `(13, 2)` on 550 random
    program/queue pairs (`universality/scripts/lab54arch/e2e.py`).
  - It dominates Neary & Woods's `(6, 4)` (2009).
  - Notes: [`5x4-architectures.md`](../universality/5x4-architectures.md).
- **`(4, 5)`, `U✓` (`haskallcurry/UTMs`, re-proved here without Mathlib):**
  `0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA`
  (19 instructions + halt, tied with `(5, 4)` for fewest entries on the antichain).
  - It runs a gated bit queue over a prefix-XOR register.
  - `Utmost.M4N5.uniformWitness` (`Universality/M4N5.lean`).
  - Notes: [`4x5-machine.md`](../universality/4x5-machine.md).
- **`(3, 7)`, `U★`**
  `4RB3RA4RB2LB1LA6RC5LA_2LC4RB3RA1LB2LA6RB5LA_---5LA5LA---1LA6RC---`
  (18 move instructions and three halts, start in `A` on a blank).
  - It runs the same parity queue as `(7, 3)`. The left turn also writes
    part of the long token at the other end of the tape.
  - `Utmost.M3N7.halts_iff` proves the physical simulation. The compiler
    transfers via `Upstream.M3N7.transfer` to an executable `uniformWitness`.
    `fixed_prefix_complete` gives RE-completeness with just a final word
    over digits 1 and 2 varying.
  - [Machine, encoding and two short runs](../universality/3x7.md).
- **`(2, 13)`, `U✓` (`haskallcurry/UTMs`, re-proved here without Mathlib):**
  `cRBaLB3LA2RA6RA7RA8LA9LA7RA6RA1LAcLAbLA_1LA7RB2LA2RB2LB2RA4LB5LB7RB6RB---0RAbRB`
  (25 instructions + halt).
  - It runs Grill Tag, with blank as a register symbol.
  - `Utmost.M2N13.uniformWitness` (`Universality/M2N13.lean`).
  - Notes: [`2x13.md`](../universality/2x13.md).

### Dominated machines also verified in `lean/`

| Cell | Mark | Origin | Model | Lean module | Notes |
|---|---|---|---|---|---|
| `(3, 8)` | `U★` | Found here | Spaced Grill Tag | `Universality/M3N8.lean` | [`3x8.md`](../universality/3x8.md) |
| `(8, 3)` | `U★` | Found here | Reversed-register Grill Tag | `Universality/M8N3.lean` | [`8x3.md`](../universality/8x3.md) |
| `(14, 2)` | `U✓` | haskallcurry (2026) | Bit queue | `Universality/M14N2.lean` | [`14x2.md`](../universality/14x2.md) |
| `(5, 5)` | `U` | Neary & Woods (2009) | Bi-tag | `Universality/M5N5.lean` | Dominated by `(4, 5)` |
| `(3, 9)` | `U` | Kudlek & Rogozhin (2002) | 2-tag | `Universality/M3N9.lean` | Dominated by `(3, 7)` |
| `(2, 14)` | `U✓` | ais523 (2023) | Grill Tag | `Universality/M2N14.lean` | [`2x14.md`](../universality/2x14.md) |
| `(2, 17)` | outside `[2,14]²` | Found here | 2-tag | `Universality/M2N17.lean` | [`2x17.md`](../universality/2x17.md) |

## `3x+1` machines in the gap

Each module in `lean/Decidability/Collatz/` proves
`halts_iff_collatz : 1 ≤ n → (HaltsFrom machine qA (startTape n) ↔ ∃ k, iter collatz k n = 1)`
(default build, `propext`, `Quot.sound`).

- **Halting `3x+1` antichain (`C✓`).** These are Madison's (`@madis_sins`)
  four unary machines:
  - `(7, 2)`: `1LE0RB_1RF1RC_1LD0RC_0LE0RA_1LA1LB_0RZ1RG_1LC0RG` ([`collatz-7x2.md`](../decidability/collatz-7x2.md)).
  - `(4, 3)`: `1LD0RB0RZ_2RC1RC0RB_2LA0RC1LC_1LA1LB1RB`.
  - `(3, 4)`: `0RA0RB1LB1RC_3RC2RC1LA---_1LC2RC0LA0RZ`.
  - `(2, 7)`: `5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB`.
  - Notes for the last three: [`collatz-unary.md`](../decidability/collatz-unary.md).
- **Dominated machines:** binary and ternary machines at `(5, 3)`, `(4, 4)`,
  `(3, 7)` and `(2, 8)` ([`collatz-small.md`](../decidability/collatz-small.md)).
  A ternary `(4, 4)` of the same kind was posted earlier, by u/WeCanDoItGuys
  on r/Collatz (2025-08-04), with a binary `(6, 3)`.
- **Below the `C` frontier, none yet.** No halting `3x+1` machine is known at
  `(6, 2)`, `(5, 2)`, `(2, 6)`, `(2, 5)`, `(3, 3)` or `(2, 4)`.
  - At `(6, 2)`, a search over unary encodings finds fifteen exact
    simulators that never halt. Each reads all twelve entries, so a halt
    would need a thirteenth: the same one-entry shortfall as the
    universality designs ([`collatz-below.md`](../decidability/collatz-below.md)).
  - At `(2, 5)`, `4RB2RB0RA0LB---_1LA3RB0RA1LB1RB` is an exact simulator in
    nine entries that never halts ([`collatz-symbols.md`](../decidability/collatz-symbols.md)).
  - Positional encodings price one notch outside Madison's unary machines
    at every cell ([`collatz-positional.md`](../decidability/collatz-positional.md)).
    A pass from the high end can only divide and one from the low end
    multiplies, so each round needs a way back, and the way back is what
    positional designs pay for. Binary from the low end needs `(5, 3)`;
    ternary from the high end needs `(2, 8)`. A seeded `(2, 6)` search over
    27 framings finds nothing.
  - Still open: a full `(2, 5)` search, six-state cores of 11 entries at
    `(5, 2)`, and mixed unary and positional designs.

## Open: `(4, 2)`

It has 55,958,553 orbits with a halting transition, 82.1% of them reducible
to `(3, 2)`. The notes on how the class came apart are indexed in
[`decidability/README.md`](../decidability/README.md).

### The class theorem

`Decidability.M4N2.ByCore.decidedBy_of_holes`
(`lean/Decidability/M4N2/Holes.lean`) takes any decider that is right on the
23 tables of `Generated.M4N2Core.holes` (`data/4x2-holes.tsv`). From it, it
builds a decider right on every `(4, 2)` machine, from every state and every
finite tape. It rests on `propext` and `Quot.sound`.

- **How it is built.**
  - `decidedBy_of_core` (`M4N2/Core.lean`) reduces the class to `(3, 2)` and
    to at most 85,809 strongly connected core orbits, by 18 Lean-proved
    routes.
  - `Enum.decided_of_covered` (`Utmost/Enumerate.lean`) walks all 9,991,252
    irreducible tables. Each row carries a witness: a family certificate, a
    closed set and rank, a theorem by code, or a certificate for another
    machine of its orbit.
  - `gapFree` and `holes_eq` show that the listed holes are all that is
    left.
- **Families the rows use**, all in `lean/Utmost/`:
  - Trail and Grow;
  - Walk and WalkW;
  - Extent, with ExtentLex, ExtentEsc and ExtentRep;
  - Span;
  - closed sets with ranks from `utmost rank` (with `--refine`, `--sweep`,
    `--closed` and side automata), with exempt sets (`Exempt.lean`);
  - hand proofs.
- **Build and fold-in.**
  - `lake build M4N2Core M4N2Holes` is 15,225 jobs, about 101 CPU-hours on
    jobe.
  - Its 75 GB of chunk oleans exist only there.
  - Folding in new witnesses rebuilds only the chunks they touch (§7–8 of
    [`4x2-enumeration.md`](../decidability/targets/4x2-enumeration.md)).
  - The third fold-in (2027-01-01, `classrun/stageF.sh`) took the batches'
    theorems below as rows, 282 holes to 23: 225 chunk files written,
    16,406 jobs, under a 35 GB cap beside other work on jobe.
  - `M4N2Class` states the class theorem outright once no hole is left.

### The batches of the third fold-in: 259 holes

These closed the 259 holes that the fold-in of 2027-01-01 took out of the
list. Each batch is checked by `lake build <Batch>`. Some proofs are stored as
Lean files and others are emitted into the gitignored `lean/Generated/`
from checked-in certificates. The decider theorems use `propext` and
`Quot.sound`. The machines are listed in `data/4x2-<name>-proved.tsv`.

| Batch | Holes | What it takes | Notes |
|---|---:|---|---|
| `RefineBatch` | 37 | Restored rank search; refined closed sets; closed sets from runs | [`4x2-neither.md`](../decidability/targets/4x2-neither.md) |
| `ExtentMacBatch` | 21 | Runs counted mod 2–6, times exact tails | [`4x2-macro.md`](../decidability/targets/4x2-macro.md) |
| `ExtentTailBatch`, `ExtentGrowBatch` | 13, 4 | The tail language as classes | [`4x2-toprun.md`](../decidability/targets/4x2-toprun.md) |
| `ExtentEscBatch` | 17 | Keys with no outcomes: visits that never come back | [`4x2-precision.md`](../decidability/targets/4x2-precision.md) |
| `EverywhereBatch` | 26 | Side automata that see the nearest cells; closed sets from translated cyclers | [`4x2-everywhere.md`](../decidability/targets/4x2-everywhere.md) |
| `SweepBatch` | 49 | One- to three-cell windows beside the head, `--sweep` | [`4x2-bouncers.md`](../decidability/targets/4x2-bouncers.md) |
| `CounterBatch` | 2 | Patterns that spell a binary counter's digits | [`4x2-counters.md`](../decidability/targets/4x2-counters.md) |
| `ExtentTailCBatch` | 3 | Exact tail languages of 42 classes | [`4x2-tails.md`](../decidability/targets/4x2-tails.md) |
| `SpanBatch` | 2 | A potential that bounds the tape (`Span.lean`) | [`4x2-span.md`](../decidability/targets/4x2-span.md) |
| `DefectBatch` | 20 | Frame alignment mod 2 or 3 in the side automata | [`4x2-defects.md`](../decidability/targets/4x2-defects.md) |
| `WalkABatch` | 4 | Run residues mod 6 | [`4x2-walks.md`](../decidability/targets/4x2-walks.md) |
| `ExtentRepBatch` | 2 | Calls that only do not raise the measure, stopped at a nested repeat | [`4x2-repeat.md`](../decidability/targets/4x2-repeat.md) |
| `HaltersBatch` | 5 | H3 by a rank with an exempt frontier; H1, H2, H4 and H6 halt from everywhere, by hand | [`4x2-halters.md`](../decidability/targets/4x2-halters.md), [`4x2-h1.md`](../decidability/targets/4x2-h1.md), [`4x2-h2.md`](../decidability/targets/4x2-h2.md), [`4x2-h4.md`](../decidability/targets/4x2-h4.md), [`4x2-h6.md`](../decidability/targets/4x2-h6.md) |
| `BounceBatch` | 4 | Side automata that read alternating stretches | [`4x2-bounce.md`](../decidability/targets/4x2-bounce.md) |
| `ExtentSegBatch` | 1 | Run classes that see the near run's parity | [`4x2-twoseg.md`](../decidability/targets/4x2-twoseg.md) |
| `MoversBatch` | 3 | The three period-2 defect movers, by ordinary ranks over side automata that remember the last few tokens of each half-tape (runs and gaps by length class, older ones by parity) | [`4x2-movers2.md`](../decidability/targets/4x2-movers2.md) |
| `FrontierBatch` | 1 | H5: a rank one of whose levels is the binary counter the machine runs, read by side automata that parse its digits | [`4x2-frontier.md`](../decidability/targets/4x2-frontier.md) |
| `NarrowBatch` | 3 | Two by ordinary ranks over side automata that parse run lengths by class; one by hand in three rounds | [`4x2-easy.md`](../decidability/targets/4x2-easy.md) |
| `NestedBatch` | 3 | Nested binary counters: an exempt rank, then the frontier visits as a shift rule or a word recursion that terminates (AT2 by sound abstractions of word endings checked in the kernel) | [`4x2-nested-counter.md`](../decidability/targets/4x2-nested-counter.md) |
| `CrawlersBatch` | 5 | T18 by a span bound on halting runs, T1 by removing prefixes, T5 by a weighted automaton and a height on returns, T27 by two return languages, T8 by three leftward scans | [T18](../decidability/targets/4x2-t18.md), [T1, T5 and T27](../decidability/targets/4x2-crawlers2.md#t1-by-pairs-of-passes) |
| `Counters4Batch` | 1 | T15, a binary counter, by an ordinary 22-level rank over a hand closed set with nothing exempt; a three-cell left window and LP counter features | [`4x2-counters4.md`](../decidability/targets/4x2-counters4.md) |
| `Counters3Batch` | 2 | T21 by an ordinary rank over a hand closed set and run-length sides. T10 by a carry through all low digits and a three-bit tie break | [`4x2-counters4.md`](../decidability/targets/4x2-counters4.md) |
| `Few6Batch` | 2 | #17 by a nine-state cost and left-end parity, #20 by a two-state cost on the left word. #19 reduced to two letters | [`4x2-few6.md`](../decidability/targets/4x2-few6.md) |
| `Few2Batch` | 2 | #16 by counting even gaps and bounding nested scans, #15 by counting retries and tracing successive returns | [`4x2-few2.md`](../decidability/targets/4x2-few2.md) |
| `GlidersBatch` | 4 | T2 by a nine-state weight on paired jumps, T9 by an 89-state weight and a 41-step cycle, T11 and T12 by a shared return transducer. T20, T19 and #14 reduced to a word recursion (`Scan.Remaining`), also T20 and T19 to macro steps. T24 reduced to returns on digits 0 and 10, M3 to normal words without 111 | [`4x2-gliders2.md`](../decidability/targets/4x2-gliders2.md) |
| `BlocksBatch` | 4 | T26, T25, T16 and T3, by exact bounce maps on gaps and measures that fall per bounce (T3 by nested structural inductions over its run model) | [`4x2-block-bouncers.md`](../decidability/targets/4x2-block-bouncers.md) |
| `GrowingBatch` | 2 | #39 of the growing tier, over a 12-level exempt rank, by its visit map in closed form and `2·len + bonus(first token)`; #24 by an ordinary 12-level rank over a closed set found from a mid-run start (`utmost rank --closed-search`) | [`4x2-growing-tier.md`](../decidability/targets/4x2-growing-tier.md) |
| `ZigzagsBatch` | 4 | T23, T22 and T13, over a stopping set given as a predicate, by a falling measure per stage of each phase (T13 by a lexicographic `(Φ, σ)` per cycle of its wall model), and T14 by stripping 1000 blocks | [`4x2-zigzags.md`](../decidability/targets/4x2-zigzags.md) |
| `HeavyBatch` | 7 | #44, #40 and #18 by wall lemmas and `Utmost/HeavyReturn.lean`, #7 by a weighted scan over three letters, #29 by counting adjacent 11s and bounding restarts, #62 by two repeated blocks, #63 by a stack of pending passes over three letters | [`4x2-steppot.md`](../decidability/targets/4x2-steppot.md), [`4x2-heavy-counter.md`](../decidability/targets/4x2-heavy-counter.md) |
| `Bouncers2Batch` | 1 | The sibling: a bounce as a two-outcome recursion, and a measure from two lemmas on it | [`4x2-bouncers4.md`](../decidability/targets/4x2-bouncers4.md) |
| `FewBatch` | 3 | #9 by a binary potential, #4 by clearing one 1 per visit, #1 by counting zeros and leading ones in left scans | [`4x2-few.md`](../decidability/targets/4x2-few.md) |
| `Narrow2Batch` | 18 | #37 by base-3 arithmetic, #34, #28 and #23 by nested scans and descents on words, #30 by the first even gap, #26 by binary descent and a bound on restarts, #65 by stripping blocks and recognizing gliders, #31 by a 12-state cost on `Utmost.Calls`, #27 by counting odd runs, #54 by removing repeated 10000 blocks, #56 by twelve pass contexts, #55 by a weight on arbitrary contexts, #57 by a fixed point at 84 passes, #48 and #49 by stripping a growing gap, #50 by reading 011 as a block, #53 by a 564-prefix cover, #36 by a six-state scan weight. #43 reduced to jumps on digits and #38 to paired returns on three digits | [`4x2-growing.md`](../decidability/targets/4x2-growing.md) |
| `BouncersBatch` | 5 | Bouncers that eat garbage: an exempt rank, then by hand the bounce map in zero counts and a measure with the inert units stripped | [`4x2-bouncers2.md`](../decidability/targets/4x2-bouncers2.md), [`4x2-bouncers3.md`](../decidability/targets/4x2-bouncers3.md) |
| `H6sBatch` | 1 | H6's sibling: an exempt rank, then by hand an inert prefix and a finite table of callee classes | [`4x2-h6s.md`](../decidability/targets/4x2-h6s.md) |
| `SeasBatch` | 4 | S1, S2, S3 and S4, marks in a sea of one symbol: a rank with a frontier exempt, and by hand the bounce map with an induction (on the marks left for S1, on the length to the last 1 for S4, on junk and defects for S2, on the wall word for S3) | [`4x2-seas.md`](../decidability/targets/4x2-seas.md) |
| `BinCounterBatch` | 1 | The N binary counter: a rank with blanks exempt, then by hand a glider cycle and an abstract machine on five parts whose lex measure falls each step | [`4x2-bincounter.md`](../decidability/targets/4x2-bincounter.md) |

The 286 batch rows cover 259 distinct holes. These include the three
ranks originally found on jobe, now reproduced in `RefineBatch`. All 259
are rows of the chunks since the third fold-in; a batch that closes one of
the 23 goes into `data/4x2-<name>-proved.tsv` the same way, for the next.

### Since the third fold-in

- `Narrow2Batch` now also closes #22, `1LA0LB_0LC---_1LA0RD_0RD1RC`,
  by pairing returns and bounding the indices of successive probes
  ([proof](../decidability/targets/4x2-growing.md#37-22-by-paired-returns-and-probes-lean-decided)).
  Both `N22.decider` and `N22.decided` use only `propext` and `Quot.sound`.
- `CrawlersBatch` also closes T17, `1LA0LB_0LC---_0RA1RD_1LD0RC`.
  A four-state weighted automaton bounds all nested scans and decreases
  at every continuing visit to the right end
  ([proof](../decidability/targets/4x2-t18.md#19-t17-by-the-parity-of-frame-runs-lean-decided)).
  Both `T17.decider` and `T17.decided` use only `propext` and `Quot.sound`.

### The 21 left (`data/4x2-holes-left.tsv`)

By group (`4x2-holes-groups.tsv`) they are N 1, AT 20, A 0 and T 0.

- **Only the frontier** ([`4x2-aside2.md`](../decidability/targets/4x2-aside2.md),
  [`4x2-flat.md`](../decidability/targets/4x2-flat.md)).
  - On 15 holes, a rank goes through over a closed set once the
    configurations at one or both ends of the tape are exempt
    (`machineDecidedBy_of_rank_exempt`). These are all AT holes. The one N
    hole still needs a different argument. Per machine: `4x2-aside-exempt.tsv`,
    `4x2-nt-exempt.tsv` and
    `4x2-noclosed-exempt.tsv`, with four changes from the triage, glider and
    nested lanes: M3 joins with its `00` walls exempt, M6 and M7 leave (their
    sets lack their gliders), AT2 `1LA0LB_1LC0RD_0LA---_0RB1RD` moves to `evtc`
    plus the learnt closure of its translated cycler, and T12 `0LB---_0LC0RC_0RD1LA_1RB0RD` joins over
    `evtc` plus its 381-step glider (73 levels, audited to span 10).
    T12 has since been decided directly with T11.
  - What is missing there is the hypothesis `hE` alone: the frontier is
    visited only finitely often.
  - Narrowed ([`4x2-narrow.md`](../decidability/targets/4x2-narrow.md),
    `4x2-narrow-exempt.tsv`, ranked easiest first): all 15
    rank with a narrower exemption, 14 under a single state's
    pattern. No `hE` is a finite case split: each reads arbitrarily deep
    and needs a pass lemma. By probes, 9 make few visits, 4 make a
    growing number, and 1 has runs past 5,000 steps from 16 cells.
    The wall of M3 is counted separately.
  - Three of the easiest are closed in `NarrowBatch`
    ([`4x2-easy.md`](../decidability/targets/4x2-easy.md)).
    `1LB---_1RC0LD_1LD0RD_1LA0RC` by hand, in three rounds with no measure.
    `1LA0LB_0LC---_0RA1RD_0RD0RC` and `---1LB_0RC1RD_1RB1RC_1LA0LD` by
    ordinary ranks, with nothing exempt, over side automata that parse run
    lengths by class (`docket4x2/runsides.py`; 0-runs on one side, 1-runs on
    the other). #6's returns to the frontier grow without bound, yet the
    rank goes through in 3 s. A first survey of the two winning side pairs
    over the other 85 holes at 5 s a try ranked none (153 of 156 tries ran
    out of time, `4x2-runsides-survey.tsv`); the full grid, 25 pairs at
    30 s, is written for jobe (`4x2-easy.md` §6).
  - The next six by rank (#1, #4, #5, #9, #11, #12) are read by hand and
    three are closed ([`4x2-few.md`](../decidability/targets/4x2-few.md));
    653 run-length side tries rank none, the nearest leaving 18. #9
    `---1LB_1LC0RD_0LC1LA_0RB1RD` has a 4-level exempt rank, and three
    invariants checked to 15 cells make the cells left of the start a
    falling number; it is now closed in `FewBatch` by that potential
    (`4·val − κ(q)·2^k`, lower by at least `2^k` at every move, with the
    head `k` cells left of the start), the left word's length fixed until
    the run settles, and one parity invariant on the counter to the right.
    #5
    `1LA0LB_1RC0LA_0RD1RA_1RB---` has a pass map on gap lists and a
    count of 1s that falls at 4,654 of 4,656 visits; read with its far end
    most significant, the highest changed cell goes 1 → 0 at all 9,012
    visit pairs tested, and each return is exactly one cell further left.
    No step potential exists for it (its visits are unbounded: 6 at 28
    cells). A pass is an exact two-stack system (11 rules), and a
    "virtual tape" (cells up to the next particle set by its gap mod 3)
    falls lexicographically from the far end at every macro step, which
    proves the far-end descent; what's missing is well-foundedness, since
    the active zone could drift left over cells the run wrote itself (at
    most one 1 left of the start at every visit would bound it, and holds
    to 28 cells). #12's chains are at
    most three passes, but its first pass reads arbitrarily deep.
    #4 `1LB---_1LC0LA_1LB0RD_0RB1RC` is closed in `FewBatch`: read in
    pairs from the frontier, each visit clears one 1 from the odd cells
    up to its turn and comes back two cells right, so the induction is on
    that count, over the rank tool's 11-level exempt rank. #11 has a step
    potential (`8·Σ f(i)·2^i + κ(q)·2^p`) that reduces it to every pass
    reaching a fixed cell; that holds on all words to 22 free cells, and
    the pass is a cascade of launches leftward whose chain bound has no
    paper proof yet. Since only finitely many passes reach a fixed cell,
    #11 follows from one claim: at most `K` returning passes that don't
    set a new rightmost reach come in a row (observed `K = 2` on every
    word to 18 free cells and 200,000 random ones); each such pass is one
    of about a dozen clean rewrites of the prefix up to the first odd gap.
    A separate Lean reduction in `FewBatch` scans from the other end.
    With X = 11, Y = 011 and p any string of XXX and XYX blocks,
    `F11.code_decided_of_tail` needs only totality of a recursion on
    p Y Xⁿ Y w. The cases p and p Y Xⁿ are proved for all p and n
    ([left scans](../decidability/targets/4x2-few.md#11-from-the-left-lean-reduction-open)).
    On #12 the rightmost 1 never decreases after the first step (by hand),
    so every visit word starts `(1, k ≥ 1, …)`, and `X 1 0^(2j) 1 0 1`
    becomes `X 0 (1 0)^j 0 1 0 1` in `15 + 4j` steps without reading `X`,
    so even `k` reaches the glider next visit. Both chain bounds, like
    T20's streak and T22's nested rounds, need a description of what the
    previous pass leaves behind. For #12 that description is now found
    and the rest is proved by hand
    ([`4x2-few.md`](../decidability/targets/4x2-few.md), few8 lane): each
    pass erases one 1 at its lowest cell and changes nothing to its left,
    and leaves no `11` between that cell and the new frontier. So #12
    follows from one *wall lemma* (from B right of `… 0 T`, with `T`
    free of `11` and ending `0 1`, the run reaches the 0 left of `T`,
    enters the closed set or halts), which holds on every such `T` to 18–20
    cells and 8,000 random ones to 400. The first of those facts needs
    only a condition on the table (every state entered by a left move
    moves left or halts on 0, and writes 0 if it moves right on 1, or the
    mirror image); it holds on 30 of the 69 holes then open, #11, #12 and
    T20 among them, and on each the tape read from its far end falls
    lexicographically at every visit, so a chain of visits is finite once
    passes keep returning below a fixed cell. That general part is now in
    Lean, in the default build (`lean/Utmost/LowCell.lean`: `lowest`,
    `isolated`, `window_falls`, `descent` and their mirrors, all
    `[propext, Quot.sound]`); `descent` takes a visit predicate and a
    settling predicate and gives that every visit settles once each
    either settles or makes a pass whose lowest cell is below a fixed `z`.
    For #12 the lowcell lane (`4x2-few.md`) found an exact potential
    `Ψ = Σ f(i) 2^-i − κ(q) 2^-p` that falls at every step, so a run that
    never halts or reaches `z` drifts right for good and leaves a blank-left
    configuration in `D:[1]1.*`. So #12 reduces to *Claim N*: every such
    configuration halts or enters evtc's 26 patterns (true on all 262,144
    to span 20, slowest 418 steps; the right part's length never rises
    between left-end configurations). Claim N would decide #12 by
    `machineDecidedBy_of_reaches` with no rank at all. The claimN lane
    (same file) then removed the drift step: Claim N with any left part
    decides the machine by an induction on the head's distance from the
    left end, with no reasoning about infinite runs. Claim N itself is an
    exact recursion on words: the run from `D` on `1 1 v` is `G(v)`, with
    `G(0v)` a state map, `G(10u) = (B, 1101u)` and `G(11u)` combining
    `G(u)` or relaunching on its output (matching the machine on all
    262,143 tapes to 18 cells and 3,000 random ones to 82); the region
    left of the head is its call stack. Claim N is that `G` always
    finishes, and it reduces to two lemmas about finished calls (a call
    that returns in `C` after growing the frontier once doesn't grow it
    on relaunch, and its relaunch's first inner call doesn't either,
    except at the glider), both true on every input to 16 cells. Both
    are false (claimN2 lane): `G(111100110000110000111)` (21 cells)
    returns in `B` having grown the frontier twice, and a 58-cell word
    grows it three times (2,967 steps), so no constant growth bound is in
    sight and exhaustive checks to ~24 cells aren't evidence here. `G` is
    a stack machine (frames `0` and `10`; a particle and a three-state
    wave, both parity scanners), and an order on stacks read from the
    bottom falls at every step, so *any* bound on total growth in terms
    of the input proves Claim N. The proposed floor lemma fails on
    44 commands, where the minimum stack height rises from 0 to 3
    between growths (`F12.not_floor`).
    A [Lean reduction of #12](../decidability/targets/4x2-few.md#12-on-isolated-commands-lean-reduction-open)
    now gives one exact iteration on the isolated part of the left
    tape, written in T = 0 and R = 10. The scan always terminates.
    Each growth adds one cell and two consecutive growths are
    verified on a 36-command prefix. `F12.code_decided_of_shortest`
    needs termination only on the outputs of shortest growth
    prefixes with the inert final T removed.
    #1 `---0LB_1RC1LC_0RD0LD_1LA1RD` is closed in `FewBatch`.
    Scanning left from the right frontier gives a recursion measured by
    the count of zeros (with a minimum of one) then the leading ones.
    The same measure handles repeated scans. The exceptional words
    have at most one zero and at most four leading ones. Long pure
    runs stop by induction, leaving a small kernel-checked table.
  - Of #8, #13–#16, two are closed in `Few2Batch`
    ([`4x2-few2.md`](../decidability/targets/4x2-few2.md) §§16–18).
    #8 `---1LB_1LC0RD_1LA0LC_1RD1RB` has Lean reductions from
    both ends. For the left scan it suffices to prove termination
    when adding a final 1 turns a halt into a restart. The output
    ends in an inert 010. A 65-cell example still has eight more
    restarts after dropping those three cells (§20).
    #15 `---0LB_0LC1LC_1RD0LA_1RC0RD` uses run-length sides with only
    `C:[0]100.*` exempt. Charge two cells per retry of a left scan.
    If the resulting cost exceeds the input length, the output lies
    in a language handled by a trace of successive returns. This proves
    `FrontierSettles` without bounding the number of frontier visits.
    #16 `0LA0LB_1RB0RC_0RD---_1LA1RA` is decided by proving both
    hypotheses of `decided_of_frontiers`. At a fixed count of even
    gaps a right scan grows by at most two cells. A scan that grows
    leaves a suffix that rules out growth of the second nested scan.
    #13 `---1LB_1LC1RD_1LD0LB_1LA0RB` remains open. Its reduction
    leaves one termination problem on two blocks. Only scans preserving
    the number of adjacent ones need to be considered. In Lean, finite
    restart chains correspond exactly to stacks of seven kinds of
    request. A 70-cell payload admits seven restarts followed by a B
    return on every suffix ([`4x2-few2.md`](../decidability/targets/4x2-few2.md) §19).
  - #17 `0LB---_1LC0RD_1RD0LD_1LA0RB` is closed in `Few6Batch`
    ([`4x2-few6.md`](../decidability/targets/4x2-few6.md) §1).
    A nine-state weighted automaton measures the cost of the right
    word. The decrease on return pays for a second scan. At the left
    end parity limits the number of retries to one. Since 2026-12-31 the
    scan is data: a grammar checked against the machine and ranked by
    the generic `Utmost.Calls` ([`4x2-calls.md`](../decidability/targets/4x2-calls.md)).
    Its inference closes a scan grammar on all 23 holes at the third fold-in, but no
    window or counter automaton ranks the restarts of #21 or #38.
    [`4x2-unify.md`](../decidability/targets/4x2-unify.md) maps how much
    of the 79k lines of hand proofs general theorems would carry (about a
    third, by estimate) and what clean-up needs no new theory.
  - Of the growing tier, #37 `---0LB_1RB0RC_1LD1RC_0LB0LA` is closed in
    `Narrow2Batch` ([`4x2-growing.md`](../decidability/targets/4x2-growing.md)).
    Its step between visits on the list of 1-runs is closed-form (by the
    last run mod 3, checked on all words to 14 cells); with the two-run
    words exempt, run-length sides give a 21-level rank, and by hand
    those visits are base-3 arithmetic on the second run that ends when a
    digit sticks. #34 `---1LB_1LC1RD_1RD0LD_1LA0RB` and #28
    `---1LB_1LC1RD_1RA0LD_1LA0RB` are now closed there too
    ([`4x2-growing.md`](../decidability/targets/4x2-growing.md) §19).
    #34 has a 12-level rank with only `B:[0]110.*` exempt. Each nested
    scan terminates by counting adjacent zero pairs, then cells. The
    visits themselves preserve any leading blocks `1111110` after the
    `110`. Past them the same pair count, then twice the length plus
    a credit for short initial runs, give a second descent. #28 follows
    from #34 by a three-step simulation at C on 0.
    #23 `---0LB_1LC1RD_1RD1LD_1LA0RB` is also closed in `Narrow2Batch`
    (§20). A trace bounds successive nested calls even when the word
    grows. At the left end the number of adjacent zero pairs, then a
    weight on blocks of the form `1^k 01`, decrease lexicographically.
    #30 `0LA0LB_1RB0RC_0RD---_1LA0RB` is closed there too (§21). It
    shares #16's scan setup. Right scans preserve or lower the number
    of even gaps. At fixed positive count a cost through the first
    even gap controls nested calls. At zero count a separate
    induction reduces the problem to gaps of one and three.
    #26 `0LA0LB_1LA0RC_1RD---_1RB0RD` is closed in §22. A left scan
    decreases a binary value. At the right end, stripping leading
    copies of `10` preserves the descent except on one kind of restart,
    which can repeat only once before a forced stop or glider.
    #31 `0LA0RB_1RA0LC_1LD---_1LB0LD` is closed in §24. Right scans
    terminate by length and first bit. At the left end a 12-state
    weighted automaton gives a descent after at most two visits.
    Since 2026-12-31 its scans and left continuation are data on
    `Utmost.Calls` ([`4x2-calls.md`](../decidability/targets/4x2-calls.md) §9).
    #27 `0LB---_1LC1RD_1LA0RD_1RB0RC` is closed in §25. A left
    scan uses length for nested calls. At most five right-frontier
    returns in a row preserve the number of odd-length runs after
    the leading zeros. The bound is attained.
  - From the long tier, #65 `0LA0LB_1LA0RC_1RD---_1RB0RB` is closed
    in the same batch ([`4x2-growing.md`](../decidability/targets/4x2-growing.md)
    §23). It changes D on 1 in #26. The new gliders have arbitrarily
    many `0100` blocks. Stripping the blocks gives a descent on the
    remaining length, with a second induction on the block count.
    #54 `0LB---_0LC1LA_1RD0LA_0RC0RD` is closed in §26. Returns at
    the left end commute with prepending `10000`. Removing those
    blocks reveals a shorter word or a family that reaches a
    growing glider or settles within a bounded number of returns.
    #56 `---0LB_1RB0RC_0RA0LD_1LC1LD` is closed in §27. Two
    iterations of the same rightward pass with different prefixes
    terminate by a joint induction with twelve cases per input.
    #55 `1LA0LB_0LC0RD_0RA---_0RB1RD` is closed in §28. A weight
    on finite compositions of two passes suffices to remove the
    next input block even when the number of pending passes grows.
    #57 `0LB---_1LC1RB_0RD0LD_1LA0RB` is closed in §29. A word
    that completes 84 passes at B admits infinitely many. A DFA
    shared by the inverse images certifies the cutoff and a
    25-bit word witnesses that 83 does not suffice.
    #49 `0LB---_0RC1LC_1RD1LD_1LA0RD` is closed in §30. Every
    two returns increase a gap by one and run a single pass on
    a suffix whose sequence of passes is already known to end.
    #50 `0LB---_1RC1LC_1RD0LD_1LA0RD` is closed in §31. Reading
    011 as one block saves two units in a stack of calls. This
    controls the double recursive pass on the remaining word.
    #48 `0LA1RB_1LC1RC_1RD0LC_0RA---` is closed in §32. It
    realizes the same word rules as #49 in the opposite direction.
    #53 `0LB---_0RC0LC_1LA0RD_1LB1RD` is closed in §33. A
    564-prefix cover forces any continuing sequence of passes to
    reach a 49-bit prefix that repeats after 16 passes.
    #36 `---0LB_1RC1LD_1LA0RD_1RC1RA` is closed in §34. A six-state
    weight proves termination of a nested scan and, with a final
    bonus, descent across pairs of C returns at the right end.
    #43 `---1LB_0LA1RC_1RD0LC_0RC1LA` is reduced to iteration on
    digits in §35. Every jump replaces a prefix p1 by q00 and adds
    exactly one unit of weight. A 95-digit word admits 25 jumps.
    Termination of this iteration remains open.
    #38 `---1LB_1RC0LD_0RB0LD_1LA0LB` is reduced to paired returns
    on three digits in §36. A 23-bit word makes 24 returns and
    halts in 1,505 steps. The general iteration is still open.
  - Token side automata, which closed the three defect movers, rank no
    other open hole (176 tries over all of them, `4x2-tokens-survey.tsv`).
    The nearest misses are H6 before its hand proof (15–17 left) and
    `0LA1LB_1RC0LC_0LA0RD_1RB---` (18–24); there the sweep runs out of
    level shapes.
  - The cheap routes to `hE` fail on all of them:
    - exempting only frontier cases that halt soon, as for H3;
    - a Descent count over closed set × end windows;
    - ordinary ranks over run-length sides: a grid of 25 side pairs on all
      73 holes then open, 30 s each (`data/4x2-runsides-grid.tsv`), ranks
      none; the nearest leave 6–9 transitions.
  - The exact number of frontier visits left is not a regular function
    either: its table's rows keep growing on every machine tabulated. So a
    certificate would have to overestimate it, which needs an invariant
    found by hand.
  - Kind 2, `---0LB_1LB0LC_1LA0RD_1RD1RC`, extends the tape at most 3 times
    in every test ([`4x2-extend.md`](../decidability/targets/4x2-extend.md)).
    - Every step is a jump of C, so each half-tape read outward from C is a
      stack. Between extensions the run maps the left word's top to a new
      top over the unread rest: 287 tops after one extension, 39 after two,
      and none extends again.
    - In Lean (`ExtendBatch`), with only `C:.*[0]` exempt, kind 2 is
      decided given `FrontierSettles`. The third extension's case is proved
      for tops starting `110111` (`glide_110111`).
    - Open: `FrontierSettles`. When an epoch reads past its top it runs like
      a fresh epoch over a buffer, and the buffers are not finitely many.
- **No `evtc` closed set**
  ([`4x2-noclosed.md`](../decidability/targets/4x2-noclosed.md)).
  - On 11 N holes (all now closed), `evtc` collects only the translated cyclers, and the
    exempt audit meets a bouncer outside them. All 11 are bouncers plus
    cyclers.
  - With `utmost rank`'s learnt closed set, or two built by hand or from
    runs, 10 rank once a frontier is exempt.
  - Their frontier visits grow with the input, one per bounce, as a bouncer
    eats garbage. So `hE` there needs a garbage measure that falls each
    bounce ([`4x2-garbage.md`](../decidability/targets/4x2-garbage.md)).
    - Read off traces, five have periodic processed regions (`100`, `101`,
      period 5), two have a second `(01)` regime that a measure must cover
      too, and four are a sea of one symbol with a lone mark moving a cell
      per bounce, closer to counters.
    - Three of the periodic ones are closed in `BouncersBatch`
      ([`4x2-bouncers2.md`](../decidability/targets/4x2-bouncers2.md)):
      `0LA1LB_1RC0LC_0LA0RD_1RB---`, `0LB---_1LC0RD_1RB0LD_1RB0RA` and
      `0LB---_1LC0RD_1RB0LD_1RB1LA`. On the last, the tape is written as zero
      counts, one bounce is `D ↦ 2 :: bnc D` with a seven-line `bnc`, and
      the units `1 0 1 0 0` ride through every bounce unchanged. With them
      stripped, `6·cells + a₀ + a₁` falls by at least 4 a bounce.
    - Two more are closed in `BouncersBatch`
      ([`4x2-bouncers3.md`](../decidability/targets/4x2-bouncers3.md)).
      `0LB---_1LC0RD_1LD0LD_1RB1LA` has B5's rule plus one line, and a
      fixed garbage `3 :: {(2,1), 3}*` that sits in the closed set.
      `---0LB_1RC1LD_1LA0RB_1RC0LC` adds a block `1 0 1` every two
      bounces; past the blocks, `2·cells` plus one bit falls at each step.
    - The sibling `0LA1LB_1RC0LA_0LA0RD_1RB---` is closed in
      `Bouncers2Batch` ([`4x2-bouncers4.md`](../decidability/targets/4x2-bouncers4.md)):
      one bounce is a recursion with two outcomes, checked against the
      machine first, and the measure follows from two lemmas on it. With
      that, every hole of this group is closed.
    - Of the four sea machines
      ([`4x2-seas.md`](../decidability/targets/4x2-seas.md)), S1
      `---0LB_1LC0LC_1RD0LA_1RB0RB` is closed in `SeasBatch`: the left
      frontier's map, checked on 5,000 words, moves one mark a cell per
      bounce, and two marks that meet annihilate, so an induction on the 1s
      left proves `hE`. A 21-pattern hand closed set keeps the rank small
      (8.7 KB, 2.8 s; the learnt set's 338 KB rank ran out of heartbeats).
    - S4 `0LB---_1LC1LB_1RD1LA_1RB0RD` is closed in `SeasBatch` too
      ([`4x2-seas2.md`](../decidability/targets/4x2-seas2.md)). With only
      `B:.*01[0]` exempt, one bounce parses the word into units `000` and
      `1^a 010` up to a terminal `1^(b+1) 00`. A bounce that ends inside
      the word shortens it by a cell; one that runs past the end lengthens
      it, but lands in a small language whose first bounces are forced and
      reach a word two cells shorter or settle.
    - S2 `1LB---_0RC0LD_1RB1RA_0LB0LC` is closed in `SeasBatch` as well
      ([`4x2-seas3.md`](../decidability/targets/4x2-seas3.md)), over an
      8-pattern hand closed set. A launch is a stack of defects `1 (1 0)^j`
      on junk the machine never touches, parity invariants stand in for
      head positions, and a strong induction on (|junk|, defects + strays,
      strays) ends it.
    - S3 `---1LB_1RC1LC_0LA1RD_1RB0RB` is closed in `SeasBatch` too
      ([`4x2-bouncers4.md`](../decidability/targets/4x2-bouncers4.md) §6),
      over stretch sides with `B:.*10111[0]` exempt. Its left pass is an
      inductive relation with six constructors, one a rescan; a return
      writes at most one cell past the far end (net of a credit for words
      ending `0 1`), the body `(110)^k` is transparent to it, and behind
      the body each bounce lowers a measure on the wall word. The LP
      potential wasn't needed.
    - Trying a narrower `--exempt` before proving anything takes seconds
      and can shrink `hE` to a single frontier map, as on S4.
    - A processed-versus-garbage count read from the far ends cannot be
      monotone: when a defect crosses the head, a whole stretch changes
      class on one side only. Counts of local windows avoid that. The
      closest machine, `0LA1LB_1RC0LC_0LA0RD_1RB---`, leaves 4 frontier
      transitions on cycles.
  - `1LB---_1LC0RC_0RD0LA_0RC1RB` has no rank in any mode (36 transitions
    left at best).
- **Counters in strange numerations**
  ([`4x2-content.md`](../decidability/targets/4x2-content.md),
  [`4x2-nested.md`](../decidability/targets/4x2-nested.md)).
  - The seven T-side counters count in binary with no `00`, and one counts
    in two-cell digits. Their other visits compose the successor with
    themselves, so no digit pattern ranks them, and their outcomes are not
    regular.
  - On M1, `---1LB_1RC0LB_0RB0LD_1LA0LD`, the recursion nests in the shape of
    McCarthy's 91 (`F[a,s] = inc₁ F inc₁ F[a−2,s]`); a visit ends iff its
    tree is finite.
  - M2 (#20), `---1LB_0RC1RD_1RB0LC_1LA0LD`, is decided in `Few6Batch`
    ([`4x2-few6.md`](../decidability/targets/4x2-few6.md) §3).
    Scan left in D. The parity of the first run of ones determines
    the weights of prepended 1 and 01 blocks. The scan has three modes
    for the bits pending on the right. At the blank right end, an extra
    three for even parity makes the same cost fall on every restart.
    The earlier rightward approach
    ([`4x2-tcounters.md`](../decidability/targets/4x2-tcounters.md))
    led to separate growth questions.
    - Its tape falls lexicographically at every bounce, so a visit ends iff
      its growth is bounded.
    - The nesting is one chain, along which growth adds.
    - The visit closes up as one recursion `F(x) = β(00x)` whose only nested
      case is `F(00x) = (D, 00 F(u))` when `F(x) = (A, 10u)`.
    - `F` terminates on every word to 32 cells (every visit to 34 cells
      ends, on jobe). The pair condition that strong induction on length
      needed is false: a 142-cell word grows by 2 in one chain step.
    - Two sufficient conditions were proposed. Under C1 a visit never writes
      past its far end by more than 1 + its number of 1-runs (exhaustive to
      34 cells). C2: depth is at most half the length (to 18 cells, and a
      search to 160). Every linear measure in counts of width ≤ 3 is ruled
      out by exact certificates.
    - The far region is a particle system
      ([`4x2-growth.md`](../decidability/targets/4x2-growth.md)): a sea
      `1 00 1 00 1` with odd gaps as defects. A parse stops at the first
      defect and pushes it one step, and the nearest defect shields the
      rest, which is why growth saturates. A hill-climb over words to 120
      cells never beat C1 by 2.
    - A third target, C3, asks whether every nest call starts at or
      left of the input's last 1 (every word to 17 cells, 20,000 random
      words to about 190). It needs the near part of the tape: an adversary
      that may call from any left context reaches harmful nests by round 4.
  - M1 and M3 to M7 ([`4x2-scounters.md`](../decidability/targets/4x2-scounters.md)):
    - On all six, each round falls lexicographically: every transition that
      turns the head back deeper writes 1→0. The right side uses up one
      original 1 per left visit, so each machine is decided once every left
      visit ends, which is the `hE` of its left-frontier exempt rank.
    - On M3, M4, M6 and M7 some left visits never end: each has a glider,
      at 2 cells per 50 steps (M3), 1 per 11 (M4), 2 per 158–182 (M6) and 1
      per 133–157 (M7) ([`4x2-gliders.md`](../decidability/targets/4x2-gliders.md)).
      - M3's and M4's gliders are already in their `evtc` sets. M4 ranks
        with the left frontier exempt, and M3 now ranks with the cells next
        to a `00` exempt, since on M3 a `00` wears down like the frontier.
      - For M3, [§23](../decidability/targets/4x2-gliders2.md#23-m3-right-scans-and-triples)
        gives a separate Lean reduction to iteration on words beginning
        with an even number of zeros followed by 110 and containing no
        111. This cuts the 50-step glider and proves each scan total.
      - M6's and M7's `evtc` sets hold only right sweepers, so their exempt
        ranks rest on an `hE` that is false: each glider visits the left
        frontier once per period. M7's gliders are one regular family
        (`C:[0]000 1111 0 111 0 1^j 0 1 0`, j odd); M6's are a
        two-parameter family whose period is quadratic in its size. Over
        the larger sets the exempt rank search fails.
      - [§24](../decidability/targets/4x2-gliders2.md#24-m6-and-m7-by-powers-of-one-operation)
        proves both families for arbitrary suffixes in Lean and recognizes
        entry into them at the left edge. A shared right scan of M6, M7
        and #33 gives new reductions independent of the exempt ranks.
        For M6 and M7 it remains to prove termination of a word iteration
        outside the recognized sets. For M7,
        [§25](../decidability/targets/4x2-gliders2.md#25-two-odd-runs-on-m7)
        proves that two runs of ones must be odd, bounds consecutive
        returns in a four-parameter family by seven and reduces the
        question to two remaining forms.
      - For M7 the [joint reduction with T19](../decidability/docket4x2/t19m7/README.md)
        identifies halting with reaching an odd value under a total
        integer map B. Bounded gaps 2n − B(n) on each positive even
        orbit would suffice. This remains open.
      - On M4 ([`4x2-m4.md`](../decidability/targets/4x2-m4.md);
        `M4Batch` holds the emitted exempt rank, with `hE` open), a call is
        a march of frames that only move deeper, and every returning call
        leaves `1^k 0 0 1 R`. Growth happens only in a far frame that sees
        `1 1 0^a 1` at the last 1: `a = 0` gives 2, odd `a` gives 1, even
        `a ≥ 2` is the glider. Every word to 33 cells grows by at most 6,
        and every visit seen has one train of at most three far frames.
        That train bound would give `hE`. A separate Lean reduction in
        `M4Batch` (§8) uses right scans and needs only termination of two
        iterations on a word and a counter in {0,1}. Both are open.
      - None of M4, M2 and M1 is finite-state with an inert part stripped,
        as H6's sibling was ([`4x2-inert.md`](../decidability/targets/4x2-inert.md)).
        They build each result from the far end, so every re-read starts on
        the newest output. M4's prefix classes grow about 1.6× a cell; its
        pending calls form a stack word that is never re-read, and the frame
        that sends the next far-end event can sit anywhere above it. M2 has
        a large inert part (its type is syntactic), but which parses run off
        the far end stays infinite-state, which is C3 again.
    - M1 and M5: no visit that fails to end turned up, on random words to
      400 cells. M5's chain inequality is false (running growth +3 at 27
      cells), so M2's route doesn't carry over. As a map on Zeckendorf
      ranks its recursion is a constant shift outside a thin set, where all
      the nesting sits.
- **Counters found among the frontier holes**
  ([`4x2-counters2.md`](../decidability/targets/4x2-counters2.md)).
  - `---0LB_1RC1LC_1RD1LA_1LB0RD` (N), a clean binary counter, is closed in
    `BinCounterBatch`. A glider walks left, passes runs of length `3m`,
    halts on `3m+1` and bounces on `3j+2`. On a five-part abstract state
    (blanks, tokens, an optional lone `2`, the top and prefix runs, blanks),
    each of three transitions is one theorem, and a lex measure falls at
    every step.
  - The four holes `1LA0LB_?LC0RD_?LA---_0RB1RD` run nested counters
    ([`4x2-bincounter.md`](../decidability/targets/4x2-bincounter.md) §6).
    Their closed set is `A` walking left on blanks. On the A member, each
    `D` visit adds `001` to a far-right tail while the original block of
    `1`s wears down: `1^10` gives 341 visits, about `2^10/3`. That member,
    `1LA0LB_1LC0RD_1LA---_0RB1RD`, is closed in `NestedBatch`
    ([`4x2-nested-counter.md`](../decidability/targets/4x2-nested-counter.md)):
    the rank with the right frontier exempt reduces it to `D` visits, which
    follow a shift rule on run-length lists, and the rule terminates by a
    nested recursion on a lexicographic measure (`NestedShift.terminates`;
    neon's hand proof, checked on about 1.2M lists before formalizing).
    AT1 `1LA0LB_0LC0RD_1LA---_0RB1RD` is closed there too, by the same kind
    of exempt rank and a second proof of neon's, formalized as a nested
    recursion on frontier words with a bounded potential and a padded
    value that falls at each step.
    AT2 `1LA0LB_1LC0RD_0LA---_0RB1RD` leaves the `hE` group: from `D` on
    the blank right of `11111100000001000100111`, 976 steps rebuild that
    word 20 cells further right after `000 1^17`, without reading left of
    it, a translated cycler missing from its closed set (checked here on
    four prefixes). Two right-tail commutators explain its `6^(n/6)` visit
    counts. With the learnt closure of that configuration added to the
    closed set (`utmost rank --closed-start`, which covers its `00100` and
    `00111111100` tails too), AT2 ranks with the right frontier exempt in
    4 levels, so it is back to an `hE` over the larger set. `NestedAT2`
    (in `NestedBatch`) now reduces it in Lean to one machine-free
    statement, `∀ w, Stops w`: the frontier map is two short mutual
    recursions on words (`F(W0) = G(W)00`, `F(Y001) = F(F(Y))1`, …), run
    on the machine with the right half-tape abstract. Every word to 22
    cells stops (the slowest after 8,723 visits), and neon has a paper
    proof, checked by scripts and in part by hand here: words ending in 0
    by a mod-6 collapse, a height bound and a lexicographic descent; words
    ending in 1 by sound abstractions of word endings and a finite chain
    of certificates (within 68 visits). It is now closed in
    `NestedBatch` (`NestedAT2Decided`, about 190 CPU-seconds of kernel):
    `F` and `G` made total, neon's abstraction of word endings proved
    sound with a closure checker run in the kernel (closure patterns cut
    to 23 cells, which made it affordable and let most identities close
    directly), and the 0-ending half by layers of abstract states with
    the induction on `|U|`, needing no lexicographic tie-break once every
    excursion is required to end strictly shorter.
- **Step potentials** ([`4x2-steppot.md`](../decidability/targets/4x2-steppot.md)).
  A tape read as a base-`b` number plus a state term `κ(q)·b^pos` that
  falls at every step, found by hand on #12 and #24, is a 4-unknown LP per
  machine (`docket4x2/steppot/survey.py`, 55 s for all;
  `4x2-steppot-survey.tsv`). 48 of the 64 open holes have one at base 2
  and 58 at base 2 or 3; T4, #16, #31, T11, T12 and T13 have none at any
  base (each has a free cycle toward the heavy end, by Farkas). The
  low-cell condition `Cond` implies one outright (base 4, weight 20 on
  non-blanks, `κ = −8` on states left moves enter and 28 elsewhere), so
  all 30 low-cell holes have one, and 28 more holes have one without it.
  `lean/Utmost/StepPotential.lean` (default build, `[propext,
  Quot.sound]`) turns a `decide`-checked integer certificate into an
  explicit bound on the steps a run confined right of `z` spends in any
  window, with no reasoning about infinite runs; `steppot/emit.py` writes
  the 58 certificates. A potential only says an unsettled run drifts to
  the light end: 37 of the 47 holes with an exempt frontier have it
  heavy on the side opposite their frontier, #9's shape, where `hE`
  follows once passes keep returning to a window at the heavy end.
  `lean/Utmost/HeavyReturn.lean` (default build) is that route: a run
  that keeps returning to `≤ P` settles (`stops_of_count`,
  `reaches_left`/`_right`, `_walk` variants that need only "walkers off
  the heavy end settle" plus a positions-only return hypothesis). In
  `HeavyBatch`, the first proof route for #63 assumes one wall
  lemma (an excursion past the tape's right end from a word of `(1|011)*`
  comes back with such a word, true on all 3,744 cases to 18 cells).
  The completed proof `H63.decided` uses the opposite scan direction.
  A stack of pending passes proves termination of the two-mode
  transduction on all finite words over three letters
  ([`4x2-steppot.md`](../decidability/targets/4x2-steppot.md) §§14–15).
  On 20 holes a regular invariant
  by forbidden 3-cell patterns is closed under frontier-side excursions
  for every word to 16 cells (`4x2-heavy-region.tsv`, `4x2-steppot.md`
  §7), so each is one wall lemma from closing with no rank.
  `Heavy/Wall.lean` is the bridge: `hret_of_exc` turns one lemma per
  excursion (from every state a right move enters, on any tape, the run
  halts or comes back left of its start) into `Utmost.HeavyReturn`'s
  `hret`. #44 is
  closed that way (`Heavy/H44.lean`, no rank, closed set `A` on blank
  with a blank left half): its `C` excursion reads tokens (`01` halts,
  `000` → `001`, `001` recurses), a run of `k` ones runs the word behind
  it 2^⌊k/2⌋ times, so a word is a mixed-radix counter and excursions
  return by induction on length. Overshoot grows on all 20, so no
  constant depth bound or finite abstraction proves the others; ten of
  them (#7, #8, #10, #11, #13, #14, #15, #22, #25, #26) have runaway
  gliders inside excursions on some words. #40 is nearest #44's shape;
  #18, #19, #33 count in Fibonacci numeration over words with no `00`.
  #18 is closed (`Heavy/H18.lean`): its excursions are a recursion on
  lists, and two claims proved together by strong induction on length
  finish it. A returning `E_D` on a word starting with 1 is at most 2
  cells longer and has one of a few shapes; `E_D(10111011110 ++ S)` halts
  for every `S`, by a measure on `S` read as blocks of `110111110`. The
  Lean found a case the hand proof missed (a remainder `1^{2q-1} 011`)
  and forced a stronger clause. #18's argument doesn't carry to #19 (a
  nested recursion whose outer argument grows) or #33 (growth +9 at 43
  cells, a period-2 pump inside the chain), `4x2-heavy-fib.md` §3.
  #19 now reduces in Lean to totality of a recursion on `X = 1` and
  `Y = 01`. A block `YXYY` swaps two operations on the suffix.
  This transports the known five-cell growth to arbitrarily long
  inputs, with a recursive call three cells larger than its parent
  ([`4x2-few6.md`](../decidability/targets/4x2-few6.md) §2).
  #40 is closed the same way (`Heavy/H40.lean`): `A` reads the word in
  blocks `0001`, `001`, `011`, `010`, `1` (halts) and `0000` (→ `0001`),
  each using at most three excursions of its tail, so the block lemmas go
  through by induction on `N` with budget `3N`, then on length.
  #62 is closed (`Heavy/H62/Decided.lean`). A language of 346 word
  families contains the blank and is stable under both B and D.
  The two unbounded blocks are `01111` and `0111`. Stability survives
  prepending an arbitrary bit, so both excursions return on every word
  ([`4x2-heavy-counter.md`](../decidability/targets/4x2-heavy-counter.md) §2.2).
  #63 is closed by left scans (above). The older approach via the
  blank orbit (`4x2-heavy-nest.md`) gives a block lemma with two tail
  calls per visit but leaves the closure of the blank unresolved.
  #42's
  excursions are four mutually recursive functions of the same nested
  shape.
  #29 is closed (`Heavy/H29/Decided.lean`). A right scan preserves
  length and never increases the number of adjacent 11s. There can
  be at most seven consecutive restarts with that count unchanged
  ([`4x2-steppot.md`](../decidability/targets/4x2-steppot.md) §13).
  #21 has total right scans. The remaining problem is termination of
  a two-digit map on words after a leading Y, with one or two B
  returns per round (`Heavy/H21/Rounds.lean`, [§16](../decidability/targets/4x2-steppot.md#16-21-on-two-digits-lean-reduction-open)).
  Five consecutive B returns occur on a 30-cell input.
  An older reduction to a depth bound per start was removed on
  2026-12-31: no constant bound holds (4 fails at 21 cells,
  `111101110111011110101` in D reaches L+5). #21's excursions are
  a short recursion (exact on 24,573 excursions) with no measure yet
  ([`4x2-heavy-depth.md`](../decidability/targets/4x2-heavy-depth.md)).
  #7 is closed (`Heavy/H7/Decided.lean`). A 23-state cost on words of
  `1`, `01` and `001` decreases under two kinds of C return. The remaining
  B restarts finish by a prefix lemma (`4x2-steppot.md` §11). An earlier
  reduction to `Wall000` (an excursion from a word with no `000` comes
  back with such a word or settles, through a bridge
  `Utmost/WallReturn.lean` with no rank) was removed on 2026-12-31 with
  that module. With #7's reflected potential it came down to a depth
  bound at the tail.
  That bound is not constant: on no-`000` words it is 1 to 9 cells, 2
  to 27, and 3 from 28 (`0011110011011011110011011111` entered in D
  reaches 3 past the last 1, then halts), so it needs one that grows
  with the word. heavy5's other depths (#10 4, #25 7, #22 8, #15 3, to
  22 cells) rest on the same kind of evidence. The
  languages can't shrink: from blank, excursions reach every no-`000`
  word on #7, #10 and #22 (tribonacci counts).
- **Tooling toward `hE`**
  ([`4x2-termination.md`](../decidability/targets/4x2-termination.md),
  [`4x2-macro.md`](../decidability/targets/4x2-macro.md)). Hand proofs
  keep the same two layers, a macro step between visits and a measure
  that falls at each, so two lanes are automating them. `utmost ltg`
  searches lexicographic linear rankings of a linear transition graph
  (nodes with counts, edges with affine updates) by LP and emits a
  `decide +kernel` certificate; `Utmost.Ltg` proves the check sound
  (`wf_of_check`) and bridges it to `hE` (`reaches_of_abs`: if every
  abstracted configuration halts or follows an edge, all reach stop). On
  T26's visit graph (8 nodes, 36 edges) it finds `gaps + 3·cells +
  bonus(first gap)` in 1 ms, checked in 0.31 s (`lean/Term/T26Visit.lean`);
  T26's `hE` now comes from that certificate (`Ltg.ind`, with one
  `ltg_edge` line per edge in its abstraction lemma), replacing the hand
  measure at about the same size and kernel cost; what the certificate
  saves is finding the measure. On open holes the expensive part is the
  visit map itself: its rewrite shapes keep multiplying with word length
  (#8: 8 at 10 cells, 23 at 12), so a graph waits until the map is
  written as a recursion. `utmost srs` searches matrix interpretations
  of string rewriting systems. On the macro side, `Utmost.Macro` checks
  symbolic rules (cells and runs `(u)^e` with affine exponents, tails
  arbitrary or blank) by one `decide +kernel` under one soundness theorem,
  and `Utmost.MacroGraph` checks a whole node graph (rules, coverage of
  the exempt set, each node's case split and exits) and yields exactly
  `reaches_of_abs`'s step hypothesis, with the edges computed in Lean;
  `Graph.hE` then gives `hE` from well-foundedness of those edges.
  `utmost macro-graph` builds closed graphs for all 66 narrowed rows (2–25
  nodes, at most 25 s each; T26's checks in 3.6 s, #34's in 1.0 s), so
  inferring macro steps is not the bottleneck. Run-length nodes
  (`--fold`, `--keep-closed`) don't make them rank (0 of the first 25
  rows): what a pass writes is a mix of tokens, not a run, and once it
  joins a tail as bare counts the next pass can read it in any order.
  Star segments (`--stars`, any concatenation of given tokens, with
  counts) keep that order, as the hand T26 graph does, but the builder
  doesn't settle yet: the cells between head and star grow, and nodes
  are placed far finer than the hand graph's 8. Fitted on sampled visits (hypotheses, not
  proofs), one linear level ranks every sampled pair on 26 of the 65
  narrowed holes (15 of 21 in the few tier). Checked exhaustively to 16
  cells, the fit held on one of three growing-tier holes tried: #39
  `1LB---_0LC0LB_0RD1RA_1RC1RD`, now closed in `GrowingBatch` by a
  measure of the same shape, while #22 and #24 fail from 12–13-cell words
  with long blank runs, which 600 random runs missed, and no level of
  that feature family exists for them from 15–16 cells on. #24
  `1LB---_0RC0LD_1RB0LA_0LC0RC` has since been reduced by hand
  ([`4x2-growing-tier.md`](../decidability/targets/4x2-growing-tier.md)
  §6): every run is a walk of state `C` over the set of 1s, a step
  potential `Σ 2^p + κ(q)·2^pos` falls at every step (so a walk confined
  right of a fixed cell ends), and a visit with `d ≥ 1` shortens the
  remaining word by at least 3. So `hE` follows from one claim (I'):
  after a `d = 0` visit the next stretch stays at or right of the new
  block end minus 5. It held on 45,000 random chains to 100 cells, but
  sparseness of what that visit leaves isn't enough to prove it. (I')
  turned out false (a stretch dips to `t − 9`) and unneeded: #24 is
  closed in `GrowingBatch` by an ordinary 12-level rank over evtc's set
  joined with a non-halting closed set found from a start two steps
  after a `d = 0` visit. That set holds every blank-left configuration
  except A on a 1, so visits never halt (`utmost rank --closed-search
  CONFIG:K`, new). The same move, tried from mid-run and exempt-pattern
  starts on all 63 holes then open, ranked only #24. Abstractions that turn the
  cells pushed onto a tail into plain counts have pumping cycles, so no
  measure of any shape exists on them; the macro lane is keeping that
  context.
- **The 7 outside that group, by family**
  ([`4x2-triage.md`](../decidability/targets/4x2-triage.md), read by hand,
  most promising first). Every one is a translated cycler, glider, bouncer
  or binary counter as far as the traces reach.
  1. Long gliders missing from the closed sets of M6 and M7.
     The siblings T11 and T12 (#67) are now closed in
     `GlidersBatch`. The two right scans lead to a transducer on
     blocks 0 and 010. At the right frontier either there are at
     most 14 returns or they continue forever. A single DFA with
     1,783 states distinguishes the cases for both machines
     ([proof](../decidability/targets/4x2-gliders2.md#20-t11-and-t12-by-counting-returns-lean-decided)).
  2. Translated cyclers behind short transients: T2, T9, T19, T20, T24
     ([`4x2-family2.md`](../decidability/targets/4x2-family2.md)).
     T2 is decided in `GlidersBatch`. A nested scan handles the
     counter by length. A nine-state weight then falls on pairs
     of jumps outside a single repeating prefix
     ([proof](../decidability/targets/4x2-gliders2.md#22-t2-by-a-nine-state-weight-on-the-return-lean-decided)).
     The rank's learnt sets don't hold the cyclers once junk lies beyond what
     a cycler reads (on T9, T19, T20, T24, exempt starts of 12–14 cells
     come back hundreds of times outside them), so their exempt ranks
     leave an `hE` that is false; `evtc`'s patterns start with `.*` and
     do hold them. Over `evtc`, T20 ranks with the moment a glider meets
     the rightmost 1 exempt (9 levels) and T19 likewise (18 levels).
     `GlidersBatch` proves both down to lemmas about bit lists with no
     machine in them (T20 `MacroE0`, `MacroE1`; T19 `MacroE`): the run
     between turns is a word rewrite, matched on 630,000 macro steps, and
     the rules run as a loop end on every word to 18 cells. Wall visits
     grow with the input (5 at 24 cells), every macro step lowers the tape
     lexicographically, and the unread input is eaten at least every other
     visit (50,000 starts); proving that last fact bounds the visits and
     closes both, given an invariant for the visited region. Rewritten on
     two stacks of gaps (nearest first on each side of the turn), each
     rule is a short arithmetic step, and every run ends from every input
     to 28 cells (at most 7 wall moves and 96 turns for T20, 6 and 148 for
     T19). For T20, if at most two excursions after one that returns stay
     inside what it left behind (true over every read prefix to 27
     cells), a run from `n` entries has at most `3(n + 1)` excursions,
     which proves `MacroE0` and `MacroE1`; what excursions leave behind
     grows about 1.5× per cell, so that claim needs a description of it.
     That claim is false (gliders4 lane): constructive search found T20
     streaks of 4 and 5 (68 and 55 cells) and a T19 streak of 4 (54
     cells), so no constant streak bound exists. Every call inside one
     excursion ends, so both lemmas reduce to finiteness of the
     top-level loop; bottom-first lex order falls there but isn't well
     founded, and an ordinal on the call tree is the remaining idea.
     T24 reduces to accessibility of individual tagged digit words.
     The left scans terminate by length, and counting unpaired ones
     lets the proof restrict to blocks 0 and 10. Eight returns are
     possible even there
     ([reduction](../decidability/targets/4x2-gliders2.md#21-t24-by-removing-unpaired-ones-lean-reduction-open)).
     A second reduction in `GlidersBatch` covers T20, T19 and #14
     ([`4x2-gliders2.md`](../decidability/targets/4x2-gliders2.md) §18).
     A scan of one word returns in A or D or enters a certified cycle.
     The only nested call is on a shorter word or in a family generated
     by visits to the blank end. In that family only odd initial runs
     followed by a positive gap and another 1 need a proof. #14 also
     has a verified second cycle, moving two cells right in 438 steps.
     For T19 an [opt-in Lean target](../decidability/docket4x2/t19m7/README.md)
     gives two-way reductions to arithmetic and a ternary interpreter.
     [Bounded depth](../decidability/docket4x2/t19m7/notes/TriDepth.md)
     on each infinite interpreter orbit would suffice. This remains open.
     T9 `0LA1LB_0LC---_1LA0RD_1RC0RC` is closed in §19. A right
     scan detects the 41-step translated cycle on one exact word.
     An 89-state weighted automaton proves every other recursive call
     decreases the measure.
     T2's transient is a
     regular counter (record gaps in equal pairs that quadruple), nearer
     the counters.
  3. The drifting bouncer T14 `0LB---_0RC0LC_1LA0RD_0RB1RD` is closed
     in `ZigzagsBatch` ([`4x2-zigzags.md`](../decidability/targets/4x2-zigzags.md)
     §19). After stripping 1000 blocks, a visit shortens the word
     or leads to a halt, a left escape or a repeating 01111 marker.
  4. Binary counters ([`4x2-counters3.md`](../decidability/targets/4x2-counters3.md),
     [`4x2-counters4.md`](../decidability/targets/4x2-counters4.md)).
     T21 `1LB---_0RC0LD_0RD1RC_1LA0LB` is closed in `Counters3Batch` by an
     ordinary rank with nothing exempt (16 levels, 2.9 s), over an
     eight-pattern hand closed set and run-length sides. T15
     `0LB---_1RC0LC_0RD0LA_1LA0RC` is closed in `Counters4Batch` the same
     way (22 levels): 19 from the sweep and two from an LP over hand
     counter features (per parity, the complement of the digits since the
     last break and of the segments beyond it; on the right `2^m − 1` by
     run kind), over sides with a three-cell left window, without which
     one 18-step halting run shares classes with a counter. T10
     `0LA1LB_0RC1RB_1LA0RD_0RB---` is decided in `Counters3Batch`
     by a scan with one zero on the left. A carry through any
     positive number of low digits reduces the problem to the
     remaining right word. Its length and first three bits give
     a descent outside two infinite counter families
     ([proof](../decidability/targets/4x2-counters4.md#t10-by-a-carry-through-the-low-digits-lean-decided)).
     The three-crossing start from counters8 §4 reaches a moving
     isolated 1 after 5,724 steps.
  5. Seven crawlers whose leftovers sit at one right-end word (T1, T4, T5,
     T8, T17, T18, T27) ([`4x2-crawlers.md`](../decidability/targets/4x2-crawlers.md)).
     All are bouncers whose passes crawl, rewriting the tape between a
     sparse and a dense form, with the sparse form left of the zigzag and
     the dense form right of it in both passes, so the tape doesn't show
     which pass runs. Readers by block phase, run residue, stretches or
     tokens all leave more, and the search proves no further level over
     them. T18 is closest (8 left, its zigzag's two inner turns).
     Each of the seven has a half-tape word that moves strictly one way in
     lexicographic order between consecutive uses of some transition (T18
     and T5, T8, T27 on the left; T1, T4, T27 on the right; T17 falls on
     the left), so inside a fixed window every run ends; what's left is
     bounding growth at one end ([`4x2-t18.md`](../decidability/targets/4x2-t18.md)).
     On T18 the right end grows at most 4 cells and the left end grows
     without a fixed bound in epochs, across which a sparse-form count
     never rises; on T17 the right end grows at most 6 cells, with at most
     two growth events per run on words to 20 cells. Neither bound is
     proved. Counting halting runs only, which is all
     `Crossing.machineDecidedBy_on` needs, T17 and T18 never grow on the
     left (by hand for T17, by a 3-state left closed set for T18) and grow
     at most 6 and 3 cells on the right by hill-climbing
     ([`4x2-crawlers2.md`](../decidability/targets/4x2-crawlers2.md)).
     Between two growths the head goes deep into the word, so window and
     far-end readers leave every growth step unpaid. T18's right-end bound
     is now proved on paper ([`4x2-t18.md`](../decidability/targets/4x2-t18.md)
     §9): its C pass reads runs of 1s by length mod 3, which leaves
     exactly three ways for the right end to grow; after the first growth
     the region right of the turn has no `00` but its leading `11100`;
     the final run's length moves by ±2 between growths; and the cases
     chain so that at most G2 then G1 follow the first growth. A halting
     run therefore stays within 4 cells of where it started on the right
     and never steps left of its word, so it halts within about
     `4·W·2^W` steps. T18 `1LA0LB_0LC---_0RD0RA_1RC0RC` is now closed in
     `CrawlersBatch` on that route (§12). A generic lemma,
     `Utmost/SpanBound.lean`, decides any machine whose halting runs from
     `(q, t)` stay within `W q t` cells by running `Span.fuel` steps; for
     T18, `W = len t + 3`, proved by the run-length pass rules and one
     potential (`lenC` plus 2 for an odd last run, 1 for a last run of 2)
     that never rises over a round, in place of the paper's growth chain,
     with two cases the potential can't absorb proved non-halting
     directly. T17 maps onto the same structure (§13): its right pass
     pairs `1 1 → 1 0`, its left pass has T18's tokens with the patterns
     swapped, and only a last run of length 2 can halt, growing by 2
     cells. No constant bound `W = len + c` holds, though (§14–17): a
     40-cell left part buys three growths and a halt at step 1,388, six
     cells past the start, and the shortest left parts for 1, 2 and 3
     growths are 0, 16 and 35 cells, which random starts miss. In run
     lengths a round is a counter (the 2s are digits, 1s carried in from
     the left part are carries), suggesting `len + O(log len)`. Between
     canonical configurations the tape falls lexicographically (by hand),
     so a bound follows once a stretch of rounds that never reads the
     initial word grows at most once; that lemma is open. The crawlers6
     lane (§18) replaced it with (P): after the first visit right of the
     start's last 1 `R0`, every canonical point of a halting run lies at
     or left of `R0 − 4`, which makes the word on `[lo, R0]` fall each
     round, so `W = len + 2^(len+1) + 2`. (P) held on 33.8M lazy halting
     leaves and 4.3M random starts, with a margin that widens per growth,
     but depends on run parities far to the left, so a proof needs a
     whole-tape invariant (regular stack and tail) or the counter theory,
     in which defects merge binary-style. T17 is now closed by a
     different argument (§19). At D with a 1 on the left, a stack of 0
     and 01 frames supports seven scans. A four-state weighted automaton
     tracks the parity of runs of 0 frames. Its cost falls by at least
     two at every continuing restart at the right end. Adversarial
     probes of T4, T5, T8 and T27 (`4x2-crawlers.md` §4) show each side's
     overshoot growing with the other side's length, so the `SpanBound`
     route for them also needs a `W` that grows with the start. In the
     original survey, 45 other holes never grew on one side in a halting run.
     T1 is now closed in `CrawlersBatch`. At a right-end visit, two
     passes advance the suffix through either of the blocks 010101
     and 0111101. Any word starting with 0 halts or reduces to a shorter
     word after removing a block. A 1 behind any stack of these blocks
     runs forever ([proof](../decidability/targets/4x2-crawlers2.md#t1-by-pairs-of-passes)).
     T5 is closed too. A 49-state weighted automaton proves termination
     of four rightward scans and bounds the number of returns to the
     left end by a height on the same states
     ([proof](../decidability/targets/4x2-crawlers2.md#t5-by-four-rightward-scans)).
     T27 is closed by induction on the unread word. The two return
     languages allow an unbounded number of 11000 blocks, with two
     removed at each repeated right-end visit
     ([proof](../decidability/targets/4x2-crawlers2.md#t27-by-two-return-languages)).
     T8 is closed by three leftward scans and a weighted automaton
     on the next three bits. Each return consumes another right cell
     or enters a drift
     ([proof](../decidability/targets/4x2-crawlers2.md#t8-by-three-leftward-scans)).
  6. Garbage-eating bouncers (T13, T22, T23)
     ([`4x2-zigzags.md`](../decidability/targets/4x2-zigzags.md)). On T23
     `1LB---_1LC0RC_0RD0LA_0RC1RB` and T22 the configurations with no `11`
     left of the head form a closed set that never halts, and read from
     the nearest `11` the tape rises lexicographically at every cycle
     (12,675 and 8,071 of them). T23 is closed in `ZigzagsBatch`: one
     cycle is two token stacks, and a phase (until the left sweeps eat the
     nearest `11`) has three stages with a falling measure each, a
     lexicographic rise below the starting extent, what is left behind the
     blocks, and the distance to the barrier; between phases the induction
     is on the tape beyond the barrier, which a phase never reads. T22
     `1LB---_1LC0RC_0RD0LA_0RB1RB` is closed there too, needing no length
     bound: its right sweep has three more tokens, and after the first
     growth a round never reads past its own first turn, so the induction
     is on the cells not yet read. T13 `0LB---_0LC0RD_1LD1LB_1RB1LA`
     is closed there too (`Zigzags/T13.lean`, §18), over its stopping set,
     the exact clean bouncer (six rows). Both its sweeps pass through garbage, so T22's
     locality doesn't carry, and the proof takes the whole cycle as one
     step ([`4x2-zigzags.md`](../decidability/targets/4x2-zigzags.md)
     §15–16). With walls (adjacent equal cells, typed `00` or `11`) one
     cycle reduces exactly to six left-sweep events and two right-sweep
     events (agreeing with the machine on 60,000 random cycles), and
     walls only move left. A lexicographic measure `(Φ, σ)` falls at
     every cycle: `Φ` sums `2n` plus a flag per block of adjacent walls,
     with a correction on the last block, and `σ = Σ 2^(p − L)` over
     interior walls. It holds on all 7.0 million cycles from states up
     to span 20 and on 300,000 random ones to span 60, and every term is
     needed. The Lean proof splits the one-cycle claim per event of the
     wall model, with `Φ` on left-sweep states and a second measure `Ψ`
     on right-sweep states, sweeps by induction on the block lists, and
     a lexicographic induction on `(Φ, σ)` over cycles; a start-up
     argument brings any configuration to a cycle start.
  7. Block bouncers (T3, T16, T25, T26)
     ([`4x2-block-bouncers.md`](../decidability/targets/4x2-block-bouncers.md)).
     Exempting any one non-halting transition gives a rank on all four, so
     the bounce cycle is all that `hE` has to cover. T26
     `1LB---_1RC0RB_1LD1LC_1RB0LA` is closed in `BlocksBatch`: one bounce
     is an exact map on the gaps between 1s, and `2·cells + bonus(first
     gap)` falls at every bounce except two fixed points the closed set
     holds. T25 `1LB---_1RC0LB_1LD0RB_1LA0LC` is closed there too: the
     left pass is one indexed relation (total by induction on the 1s, at
     most two more per pass), and `3·A(strip01 L) + bonus` falls at every
     bounce until the tape is the clean bouncer `(01)^k`. T16
     `0LB---_1RC0LC_0RD0RA_1LA1RB` is closed there as well: over a 4-level
     rank with `D:.*0[0].*` exempt, the left sweep mirrors the blocks, the
     right pass reads four tokens, junk beyond the turn shrinks by
     induction, and cells plus 3 (when the word starts with 0) falls at
     every bounce. T3 `---0LB_1RC0LC_1RD1LD_1LA0RB` closes the family
     (§19): both passes are in closed form over a run model, and no single
     statistic falls every bounce, so `settles` is nested structural
     inductions instead (the merge on the gap stream, the descent by
     strong induction on runs left of the turn, the first pass on runs).
     All-even words come first; for the rest the far side from the first
     odd run is replaced by a stand-in run of 2, which bounces exactly
     alike until a pass consumes the odd run, so induction on the count of
     odd runs finishes it. Count-based graphs can't express this bounce:
     where a pass turns is a pattern of the word, and `utmost ltg`'s
     coarse graph pumps `Fr(l) → Fr(7l+1)`.
- **The clean bouncer** `0LB---_0LC0RD_1LD1LB_1RB1LA` reads as domains of
  `1010…`. A walls measure has to tolerate the two walls that each left-end
  turn makes ([`4x2-bounce.md`](../decidability/targets/4x2-bounce.md),
  [`4x2-guess.md`](../decidability/targets/4x2-guess.md)).
- **The six halters are closed**, all by hand: H1, H2, H3, H4 and H6 in
  `HaltersBatch`, H5 in `FrontierBatch`, and H6's sibling in `H6sBatch`
  ([`4x2-halters.md`](../decidability/targets/4x2-halters.md)).
  - H1 ([`4x2-h1.md`](../decidability/targets/4x2-h1.md)): each pass is a
    substitution on tokens. The measure, `00` pairs plus odd runs of 1s and
    then the unread rest, falls every pass, a finite-state fact that Lean
    checks by `decide`.
  - H2, the docket's `CounterC`
    ([`4x2-h2.md`](../decidability/targets/4x2-h2.md)): after the first
    frontier visit, a blank wall has a binary counter to its right in
    doubled digits. Every visit to `C` halts or moves the wall by −2, 0 or
    +2, and a binary potential of the cells left of the wall falls.
  - H5: a side automaton written by hand parses its binary counter's
    digits, and the LP finds a level that counts the counter's value.
  - H6 ([`4x2-h6.md`](../decidability/targets/4x2-h6.md)), a lossy run
    counter: stored as block lengths, a turn is a recursive call in which
    each block `k` turns `(2k + 2)/3` times, and a leftover of 0 is a wall
    that halts. The measure is twice the total turns, or with a wall,
    twice the turns up to the nearest wall less 1. It falls on every inner
    call because a block of residue 1 turns an odd number of times and so
    leaves a wall behind.
  - H6's sibling `---1LB_1LB0LC_1LA0RD_1RC1RD`, closed in `H6sBatch`
    ([`4x2-h6s.md`](../decidability/targets/4x2-h6s.md)), needs no measure.
    Every prefix in `(0 | 1 1)*` (letters are units `1 0^m 1 0`) is inert: it
    rides through every derivation and comes out inert. With it stripped, a
    state is one of 12 classes or the family `2 0^k`, and a finite table of
    callee results settles every class. The LPs had failed because an inert
    block carries any number of units.
- **Unbounded growth (category d).** On these T and AT sides, a later
  sub-visit follows unbounded growth, or the table's bound pumps around a
  cycle. No bound stored per key carries the link from one sub-visit to the
  next ([`4x2-catd.md`](../decidability/targets/4x2-catd.md),
  [`4x2-growth-induction.md`](../decidability/targets/4x2-growth-induction.md),
  [`4x2-twoseg.md`](../decidability/targets/4x2-twoseg.md)).
  - Measures by value or by cell weights fail on all 18 target sides
    ([`4x2-value.md`](../decidability/targets/4x2-value.md)).
  - Value cannot come first in a measure: it compares extent first.
  - An integer program over ExtentLex's whole check finds no weights at
    K ≤ 5, even with a free constant per abstract word. The tables add worst
    cases of two sub-visits that never happen together.
  - What is missing is a joint bound on consecutive sub-visits.
- **Nothing Collatz-like has appeared.** No counter branches on residues.
  The two holes four entries from the BBB(4) Collatz champion are ranked, in
  `DefectBatch`.

## Open: universality below the antichain

The targets are `(10, 2)`, `(6, 3)`, `(4, 4)`, `(3, 6)` and `(2, 12)`.

### Queue machines

- **`(6, 3)`**. The [seven-state machine](../universality/7x3.md) uses all
  21 entries, including the halt. Its two rightward parity states scan both
  register and data. A pair of leftward states restores the data, and a
  separate state returns across the register.

- **`(10, 2)`**. The [binary machine](../universality/11x2.md)
  uses all 22 entries. Four states read the register, two consume a
  queue bit and detect the empty queue, three count zeros and two return.

- **Earlier `(12, 2)` approaches** ([`12x2.md`](../universality/12x2.md),
  [`12x2-2x12-ideas.md`](../universality/12x2-2x12-ideas.md),
  [`12x2-2x12-design.md`](../universality/12x2-2x12-design.md),
  [`cheap-queue.md`](../universality/cheap-queue.md)).
  - `(13, 2)` uses all 26 entries. Twelve states run its parity queue in 22
    halt-free tables of 24 instructions.
  - Every halt that fits makes halting decidable: equal-length tokens are
    affine over GF(2), and a pop that keeps the front `1` is one counter.
  - By job the family costs 25 entries and a halt, so a table at `(12, 2)`
    has to break one of those lines. The new machine grows the register
    into the vacated space and samples only at selected positions.
  - `T12a`, with 12 states and 23 instructions + halt, runs a new queue CQ.
    CQ's read integrates and it pushes like a fair coin, so it is very
    probably not universal.
  - A reader that exits without `0 0` frees `F` only if the marker's
    double zero goes too, and that cost an entry on the layouts below. So
    the reader would need eight entries. None of four states exists under
    the bare walk (all right-moving tables, and one or two left moves,
    searched to the end); the cheapest clean reader has nine, which brings
    twelve states to 25 entries before the marker
    ([`12x2-reader.md`](../universality/12x2-reader.md)).
- **`(2, 12)`** ([`grill/recut-2x12.md`](../universality/grill/recut-2x12.md),
  [`2x12-parity.md`](../universality/2x12-parity.md)).
  - Grill Tag recuts come up one symbol short.
  - The parity queue costs more at two states: 13 symbols and 25 entries
    before a token is written.
  - Any far end with one kind of arrival is a one-counter machine.
- **`(3, 6)`**. The [three-state machine](../universality/3x7.md)
  uses four digit symbols, two separator symbols and a blank. A reduction
  by one symbol must also save at least one move instruction.
- **Earlier `(3, 7)` and `(7, 3)` approaches**
  ([`after-14x2.md`](../universality/after-14x2.md),
  [`7x3-variants.md`](../universality/7x3-variants.md),
  [`v37b-medium.md`](../universality/v37b-medium.md),
  [`t12a-trick.md`](../universality/t12a-trick.md)).
  - Grill Tag, the bit queue and the original parity queue fit in 21 entries with
    no halt.
  - Tables with 20 instructions + halt exist for modified systems: `N1`,
    `M1`, `N0`, `M0` and `FOLD` at `(7, 3)`, and `G37` and `V37b` at
    `(3, 7)`.
  - Many of those programs are decidable:
    - Proved in Lean: `Utmost.BitRuns` (below mean 2/3, 1/2 or 1, every run
      halts or empties) and `Utmost.V37b.cmd_halt_or_empty`.
    - By hand: at `(7, 3)` every program of the four systems whose period is
      a power of two is a D0L system on at most `2P²` states, so it is
      decidable. So is every `V37b` program with a power-of-two period and a
      mean other than 2.
  - `V37b` at mean 2, where a construction would have looked like a signal
    machine, is retired as a route
    ([`v37b-mean2.md`](../universality/v37b-mean2.md)).
    - The stream is one region's orbit under a fixed bijection of the
      lattice. At mean 2 that bijection is a shear on every lift, and a run
      that never ends needs a single growth rate `c ≥ 0` (hand; all 15,599
      runs with unequal rates ended).
    - With one rate, `H = (u + β)² − 2cx + ε` is invariant (checked in
      exact rationals at 15,000 points). The region is `{H > 0}` up to
      finitely many whole orbits.
    - Signals exist (moving dipoles), but each keeps its `H` level forever,
      so two that meet pass or halt the run. Nothing annihilates, reflects
      or gates.
    - A sketch says mean 2 decides itself by running to an explicit point;
      the written proof is open.
  - What stays open is programs whose period is not a power of two, with
    irrational growth.
- **`(4, 4)`** ([`4x4-design.md`](../universality/4x4-design.md),
  [`4x4-3x5.md`](../universality/4x4-3x5.md),
  [`ipq44-core.md`](../universality/ipq44-core.md),
  [`register-transfer.md`](../universality/register-transfer.md)).
  - Every register-driven queue table here runs IPQ44's system
    (`1LB1LA2LB3LA_2RC2LB1LA3LD_0LA1RC2RC3RC_---3RC3RC3LD`, 15 instructions
    + halt).
  - That system is a self-describing tag system with a Collatz-shaped length
    map, and its windows behave like coin flips. Its universality is open
    and looks very unlikely; Gemini puts it at 85/15 against.

### Rule 110 on finite rows

([`rule110-engine.md`](../universality/rule110-engine.md),
[`rule110-detectors.md`](../universality/rule110-detectors.md),
[`rule110-ends.md`](../universality/rule110-ends.md),
[`rule110-eventd.md`](../universality/rule110-eventd.md),
[`rule110-cook.md`](../universality/rule110-cook.md),
[`rule110-program.md`](../universality/rule110-program.md),
[`rule110-supply.md`](../universality/rule110-supply.md),
[`rule110-literature.md`](../universality/rule110-literature.md),
[`rule110-plug.md`](../universality/rule110-plug.md),
[`rule110-map.md`](../universality/rule110-map.md),
[`rule110-dress.md`](../universality/rule110-dress.md))

`Universality/R110.lean` proves that `R110F`, a `(4, 3)` table, runs Rule
110 exactly on finite rows.

**Where it stands (2026-12-29).** Every route tried today closed, and the
closures share one reason, stated as conjecture Q in
[`rule110-map.md`](../universality/rule110-map.md) §4 (now current-only).
Q says every finite row becomes a feed-forward chain of periodic engines
with only their own streams between them; if it holds, `eventD` is
decidable on `R110F` rows and `Universal eventD` can't come this way. Of
its four pieces, free gliders settling is proved for the 33-type clean
model, objects in streams settle over the clean model, no known engine
can be steered from outside (a far-field lemma: a signal crossing a
stream reaches the engine in one of finitely many states, whatever the
distance), and no breeders were found. Q is firm for known objects and an
even bet at best for Rule 110 as a whole, since searches for new objects
stop at widths 27–31 and periods 36–41. The strongest route left is a
slow or stationary gun emitting left-movers, which would reopen Cook's
layout; it is the least-searched object.

Q1 (free gliders settle) now also holds for T2, T1 plus the compounds
`A_w12n21` and `A_w4n12` (35 types, 1,000 rules): an exact order-2
potential bounds a clean T2 row at about `147 n²` events
([`rule110-finite.md`](../universality/rule110-finite.md), "Q1 beyond
T1"). Past T2 a count of events can't work. A phase-exact model, run
symbolically over every placement, shows that 55 of the 59 type-level
loops have no placement for even one turn, and the core that was thought
to carry all loops fires at most once. What survives is the `C3`
cavity, a ping-pong between a `C3` and an `F`/`Ebar` mirror, born from
free gliders. At width parameter `z < 0` one turn takes `z` to `2z/3`, so
it bounces `6 + v₃(z)` times and then ends; its one perpetual placement,
`z = 0`, is acausal. So the cavity doesn't refute Q, but events per row
are unbounded in `n` in any model holding its six types, and any
finite-letter abstraction of the compound model is non-terminating. A
certificate past T2 has to read distances (perhaps in base 3). Every
three-glider seed of the compound model (15,838) gives a finite tree
except along the cavity's chain, with 26 left at the node cap.

Q3 fails as stated ([`rule110-finite.md`](../universality/rule110-finite.md),
"Q1 past T2"; map §2.5, A11). An arrival state at an engine is a
collision class plus a phase residue (12 per crossing class at `E3`, 84
at `(5)`, 102 at `F4`), and of `E3`'s 29 `Ebar` arrival states, 2 switch
the lit front's converter from `E3` to the `(5)` emitter (persistent to
120,000 steps in every run), while all 30 sampled `Ebar` arrivals at
`(5)` switch it back. So the converter is a two-state register that far
`Ebar`s write both ways, and `Ebar` is what a left-fed reflector sends
back, which reopens A11. Q is not refuted, since finitely many signals
still settle, but its feed-forward step needs a weaker Q3; open is
whether some gadget returns `Ebar`s at the two writing residues, and
whether a loop through the switch can be other than eventually periodic.
`P4` is a one-time burst from a transient, not an engine. On Q1, one
turn of any two-mirror ping-pong maps the width `w − w* → λ(w − w*)` with
`λ` fixed by the four speeds, so only an integer `λ > 1` could run for
ever; the catalogue's 17 cavities have `λ` in {3, 2, 1, 3/2, 2/3, 5/8,
1/2, 1/3, 1/4, 2/9, 1/7}, and the one with `λ = 3` (`G1`) dies after a
turn. Marking the cavity's objects by origin reduces Q1 for T2 plus
`Bbar_w10n19` exactly (an LP certificate) to 15 rules that make or
destroy `Bbar_w10n19` outside a cavity firing finitely often; no
order-blind potential bounds them.

The switch is writable from inside a finite row, but only finitely often
([`rule110-finite.md`](../universality/rule110-finite.md), "The switch").
A crossing `Ebar` keeps its phase residue, so an object the stream turns
into an `Ebar` gives it a residue set by its own placement (moving it by
`m·A` moves the residue by `m`). In `E3`'s stream every catalogued product
lands in absorbing classes except `G1 + A → Ebar + C1`, which writes at 2
of 12 placements: a `G1` at cell 2,646 of a finite row switches the front
to `(5)` by 15,000 steps, and its `C1` becomes an eater that brings `E3`
back by 70,000. So a row of `G1`s is a finite program the front plays
back, and a program that never ends needs left-movers supplied forever.
Both streams absorb what enters them, and the eaters they make have
cavity ratio `λ < 1` (`91/96` and `13/16`), so writes are bounded by the
objects that enter. Q3 is restated in the map (§4.1): finitely many
arrival states per engine; an arrival kills, leaves, or swaps the engine
from a finite list, sending only right-moving debris; every object in its
stream reaches it, vanishes, leaves right or settles into an engine that
sends no left-mover. With Q1 and Q2 that gives finitely many port events
per row, and Q stands. Since then ("Q, evening" in `rule110-finite.md`):
`F4` dies in all 111 of its arrival states and is never rebuilt, so the
last clause holds there, but in 10 of them the debris builds a converter
that catches the next engine upstream, so the second clause becomes
"leaves right for good or arrives upstream", a cascade that still ends
at the front. A persistent left-sender at bounded distance from its
converter is one engine with internal feedback (A2), which Q survives;
only one moving away while signals still pass would refute Q, and no
catalogued object can be either, since in a uniform stream a glider's
state is finite and every orbit falls into the two approaching eaters.
That leaves an uncatalogued stream-fed object as a search target. 25 of
the 26 capped three-glider seeds finish under a memoised search (`H
Ebar Bhat` is open), and the 15 B rules resist four more certificate
forms; what blocks is an `F` between an `A` and a `C2`, which pair terms
can't see.

- **The halting event.** The event is `eventD`: a `D` glider reaching the
  ether's period-7 wall, seen as a row ending `0 1 1` whose next row's
  final run of `1`s has `0 0` in front. `A` gliders never make it.
- **Detectors that halt exactly on `eventD`.** Each is proved in Lean
  (`propext`, `Quot.sound`) with a `halts_iff` and a
  `witness : Universal eventD → UniformUTMWitness`:
  - `R110D63` at `(6, 3)`:
    `0LD1RA2RB_2RA2RA2RC_2LE2RA1RC_0RA1LD2LD_---1RE2RF_1LD0LE2LF`.
  - `R110D36` at `(3, 6)`:
    `0RA3RA4RB1LA2LA0LB_2LA4RA4RC5LB4RC---_4LC4RA3RC3RA5RA3RB`.
  - `R110D122` at `(12, 2)`:
    `1LK1RB_0RA1RE_1RA1RG_1RA0RF_1RA1RC_1RA1RD_1RH1RD_1LI1LJ_0LH1LI_---1LK_0LL1LK_0RB1LK`.
    Each cell is written as a marker `1` and its value.
  - The same hypothesis `R110.Universal eventD` would settle `(6, 3)` and
    `(3, 6)` and give another proof at `(12, 2)`.
- **Whether `Universal eventD` holds is open**
  ([`rule110-eventd.md`](../universality/rule110-eventd.md)).
  - The halt half works in isolation. A dark wall with a parked `C1` fires
    only after a halt. A lit wall fed single `A`s at a pluggable spacing
    fires on a `C2` followed by a `D` (1,440 of 1,440).
  - Every layout breaks at supply. Cook's layout needs a stationary program
    source, and the one gun known walks at −20/77. A trailing gun lights the
    wall in a pattern no `C` plugs.
  - The cheapest open piece is a single-`A` source, or a converter to one
    ([`rule110-source.md`](../universality/rule110-source.md)).
    - A parked `C2` plugs a train of `A`s exactly when the train is in
      class 0 or 4 of six (`2dt − 3dx mod 84`), and a periodic stream plugs
      exactly when every cyclic pair of its gaps lies in a fixed table.
    - A converter eating `n` five-`A` objects and emitting `m` single `A`s
      per period has `n ≡ 3m (mod 7)`. So one `A` per period is never
      pluggable. The pluggable necklaces sit at `n` = 2, 6, 9, 13 and 23.
    - Every converter found (15,000 random junk seeds) emits a stream in the
      wrong class. The closest is T3 at `n = 23`, which has the target's
      counts but the wrong order. Plugs by junk leak once their stages
      separate.
    - A SAT encoding of exact converters finds `E3` in 1.2 s. At `n = 2` it
      rules out `a ≤ 10`; `11 ≤ a ≤ 31` is unresolved at its budget.
  - **A cheaper lit-wall halt, and what a pluggable source must satisfy**
    ([`rule110-plug.md`](../universality/rule110-plug.md)).
    - One `D` dropped into a plugged `k = 4` stream at gap `n ≡ 5 (mod
      7)` halts: the next `A` makes it a new plug, the old plug starves in
      its `D1` state, and that `D1` reaches the wall in the dark (20 of 20
      at each spacing tried). The halt emits nothing stationary, but it
      has to know its count mod 7, and turns through `C3` (a third of the
      gap pairs, by a table that predicts the halt) don't pass `D1`.
    - The pair table's necklace condition holds in simulation (1,960 of
      1,960 necklaces to length 5 at spacing 100), and pluggable words
      grow as `2.893^m`. Below about 60 cells, words with a class-0 gap can
      disagree.
    - A source's even-class gap count per period has fixed parity: 0 for
      anything built from the front's stream, the gun-frame period mod 2
      for anything on a gun. Thinning a uniform stream by `q` needs `q =
      7j + 1`, so odd classes never thin to a pluggable one, and the gun's
      would need a divide-by-15 or -29. Merging streams is closed (the
      gun's `B`s annihilate an `A` train behind it).
    - The cheapest open slots: from the front's stream `005` at two
      objects eaten per period, `44` at six, four words at five; from a gun,
      any transparent payload of period 3 to 6.
    - A `C1 + E → C2 D` source works only inside a stream that is already
      pluggable (8–12% of arrival times fire), so it adds nothing yet.
    - No converter of the front's stream into a pluggable one
      ([`rule110-conv.md`](../universality/rule110-conv.md)). The cheapest
      stage that reaches a pluggable word is always a modulator, never a
      divider (`E3`'s `(1)` to `(4,4)` by shifting every other `A` by
      `phi = 42`), and clean collisions can't make one: `A`s cross only
      `Ebar` and `G1`, odd-class trains have no reclassing, the shift
      `E3` needs only happens on `k = 0` input, and crossed `Ebar`s run
      back into the thinner. Composing clean stages on every front-made
      word reaches only `(1)`, `(5)`, `(3)`, `(1,3)`, and about 9,000
      seeded runs find only the known gadgets. SAT rules out every cheap
      slot at width 20–22 and the `E3` modulator at 20–24; `T3` is 94 cells
      wide, so wide bound states stay open (sized for jobe in the notes).
  - **Cook's gun can carry a finite program for ever, but only as a
    period-2 stream**
    ([`rule110-program.md`](../universality/rule110-program.md)).
    - An `Ebar` behind the gun locks into its frame at one of a discrete set
      of distances (about five per 139 cells) and holds there for 200,000
      steps, as do several, 50 or more cells apart.
    - Junk in the gun's stream turns into `Ebar`s that lock.
    - But gun plus payload settles to period 2 in the gun's frame (154
      steps) for every payload tried, 1,200 random composites included. So
      escorts are stateless filters.
    - Stored `C`s are pushed toward the wall by every crossing, and moving
      programs die at the front or the wall.
    - What is missing is a programmable periodic source: a payload of
      period above 2, a glider that delays one emission without killing the
      gun, or a cavity between two guns with an output port. The cavity
      turns out to be a frozen counter: a hole moves the streams' meeting
      point once and nothing circulates, and each gun is shielded by its
      own streams, so no port exists in the clean model; junk ahead of a
      gun moves it once (11 of 20,000)
      ([`rule110-cavity.md`](../universality/rule110-cavity.md)). A Gemini
      literature search found no construction and no impossibility result.
    - Why the gun's stream holds none of the known objects
      ([`rule110-supply.md`](../universality/rule110-supply.md)). When every
      `A` meets one settled glider at a time, the escort's class map has a
      single live cycle, so it has period 2 by arithmetic. Of 38 (glider,
      class) starts, 32 become escorts and 6 vanish. Right of a live gun
      the stream is pristine or escorted, and neither is pluggable.
    - The barrier is making period 3. A clean divide-by-15 turns some
      period-3 words into a pluggable stream, and three of them are
      compatible with the gun. But SAT finds no gun-frame object of exact
      period 3 or 4 within 31 cells, or 5 to 8 within 27, and no mover with
      speed in (−20/77, 0) within 24. Random bound states (8,000) and seeds
      near the gun (4,000) give period 1 or 2.
    - The published literature doesn't get past it
      ([`rule110-literature.md`](../universality/rule110-literature.md)).
      Cook's gun and its `Ebar`-escorted forms are the only guns, and the
      escorted ones are period 2 (11,000 docked runs). In the complete
      binary atlas an `A` crosses only `G` and four phases of `Ebar`; the
      missing published gliders `H` and `Bhat` let no `A` through. A de
      Bruijn search finds no structure of any width at the slow-window
      periods below 29. Complete de Bruijn searches here
      ([`rule110-debruijn.md`](../universality/rule110-debruijn.md)) add
      none at (29, −4), (32, −2), (33, −6), (37, −8) or (41, −10), and no
      stationary gun emitting `A`- or `B`-family streams for period ≤ 36
      (141 stream rings); at period 7 no gun can sit beside ether at all,
      and from period 14 ether borders an unbounded family of stationary
      `C` trains, so that method stops closing. The (32, −2) search
      turned up a 122-cell periodic background `X` with an ether–`X`
      boundary (simulated), perhaps new. Any glider slower than the gun
      has period (36, −4) (partly searched; it holds Cook's `F`),
      (39, −2), (40, −6) or later. The next searches cost from 30 minutes
      to a week each.
- **The gun can't be modulated except through a payload**
  ([`rule110-dress.md`](../universality/rule110-dress.md)). In about
  42,000 hits on the core (16 glider types behind, 19 ahead, 12,000 close
  pairs, 6,000 junk patches) the gun is never shifted or copied, and
  every hit kills it except two: a `B` from behind deletes exactly the
  `A` being formed (491 of 491), and an `A` from ahead can delete a `B`.
  Both are invisible on the gun's far side. So while the gun lives its
  `A` stream depends only on what lies behind it, and a modulated gun is
  exactly a payload of gun-frame period 3 or more: the divider route.
  Ahead of it only `B`- and `G`-family objects persist, and a second
  object beyond the `G^n` stack either kills the gun or leaves both
  streams pristine; two-object payloads behind stay period 1 or 2 (4,320
  runs).
- **One map of the construction**
  ([`rule110-map.md`](../universality/rule110-map.md)). Every open entry
  is supply, down to two objects: an `E`-family source on the right that
  nothing from the left feeds, and an `A`-family source on the left the
  program can shape.
  - Three facts are behind it. Nothing right-moving crosses a `C`, and
    `A`s cross no `E`-speed glider but `Ebar`. Whatever an `A`-fed
    structure sends back gets past the `A`s only as `Ebar`s. A lit front
    kills Cook's gun (12 of 12 per lit state), and with a null front the
    only engines are guns.
  - In the clean model no single glider (1,074,336 runs) or far-apart
    pair (652,992) is a powered reflector on any periodic `A` word of up
    to 4 increments (pairs 2). Escorts carry zero bits per period: the 32
    are basins of one cycle.
  - A tag system hard-wired into the swap layout's read reactions, fed by
    uniform leaders and uniform blanks, is dead in the clean model
    ([`rule110-tag.md`](../universality/rule110-tag.md)). Crossing is a
    two-state transducer, and only the X world (classes 10, 80) keeps
    tapes in shape; measured from the writer, `F` blanks write one lasting
    symbol there, so the tag system is unary, and no other blank or datum
    writes a second. `E4` tapes are crossed but close up and break. And
    no read from the left deletes a character: the receiver loop is closed
    under every `A`-family packet, so every read leaves a remnant. What's
    left is spacing: X crossings keep it exactly and `F` writes record
    timing in it, but reading it needs composite chemistry.
  - Spacing can be read, and reads can leave nothing behind
    ([`rule110-spacing.md`](../universality/rule110-spacing.md)); this
    corrects the remnant claim above and the map's. An `A` can't see a
    gap, but a slow remnant meeting the next character can: three
    leaders at gap `≡ 18 (mod 84)` turn a character into a `D1`, and the
    `D1` against the next character reads their separation mod 10. In four
    of the ten classes both characters vanish with nothing left, emitting
    0 or 2 data that cross the rest of the tape, and the next pair opens
    in the same state (exact CA matches the clean model on random words of
    up to 12 pairs). The obstruction is now growth: every working read
    emits at most as many data as it consumes characters, so the queue
    never grows. Ways past it: a read route with three or more data, a
    write of two characters per datum, a write of the tight 35-pair (an
    `X` datum on it triples), or the untested leader gap `≡ 4`. All four
    are closed ([`rule110-grow.md`](../universality/rule110-grow.md)):
    every within-pair separation to 560 at both opening classes gives at
    most 2 data (the leader's class moves only in multiples of 42, so a
    third crossing never lines up); the two-character write leaves gaps
    of 77 or 7 that kill later data; the tight pair, once fired, wrecks
    the tape to its left; and gap `≡ 4` leaves a ghost. A whole
    read-and-write cycle runs exactly, with the writer recording the read
    separation contracted by −1/5, and with evenly spaced blanks every
    written separation has one parity, so a fixed reader sees only one
    symbol. Left open: leader streams of period 2 or more (no source
    known) and the `B` multiplier `Ebar + B → B~w10 Ebar A~w12`, the one
    place data appear without a character eaten.
  - The multiplier doesn't make a ROM
    ([`rule110-rom.md`](../universality/rule110-rom.md)). Against `Ebar`
    the `B` family keeps the character only along one chain, `B → Bw10 →
    (B Bbar) → Bw10 …`, which emits a compact `A³` every second
    character, and `A³` crosses an `Ebar` in no class, so a clean pass
    reads at most two characters from a lone `B` (four over all 301
    packets tried). Every pass moves the characters it reads, so no tape
    is restored (a two-character tape closes up by at least 14 units a
    pass). And `A^m + B^n` cancels unit for unit in every class, so data
    spent on the `B` stream never get past its source. By-products: a
    `B → A` reflector (pair `(245, 49)`, one character left in place) and
    a catalyst that passes `Bw10` unchanged while emitting 7 `A` units.
  - The swap layout's right end has no blank source in the clean model
    ([`rule110-blank.md`](../universality/rule110-blank.md)). In the gun's
    frame an `F` drifts toward the gun and kills it, and no `X + B`
    outcome makes one. An `E`-family blank source fed by `B`s that doesn't
    back into the gun must eat at least about 30 `B`s per blank, the
    `B`-side mirror of the period-3 barrier, and the catalog's absorbers
    all close on the gun.
  - No full impossibility: the clean glider model is a signal machine, and
    those are universal from finite configurations. Conditional: if clean
    gliders on ether with a null front and no gun collide only finitely
    often, `eventD` is decidable on such rows, so universality needs a
    non-clean object or a lit front. The finiteness lemma is proved for
    one finite model ([`rule110-finite.md`](../universality/rule110-finite.md)):
    on 33 glider types and their 791 catalogued two-body rules, a
    pairwise potential with exactly checked rational weights falls at
    every event, so such a row of `n` objects has at most about `65 n²`
    events and `eventD` is decidable there; a reduction proving
    `Universal eventD` has to leave that model (a three-body event, a
    compound product, or a type such as `G3`, `G5`, `E17+`). Beyond it the
    lemma is open: 45% of catalogued collisions produce compounds, so the
    type set has no end, and type-level cycles that pump right-movers
    (an "A pump" of nine rules) are beyond any potential; the shortest one
    tried doesn't occur in Rule 110 at any phase. The catalog is a string
    rewriting system whose termination would settle each model.
- **`ends101` is false.** The older hypothesis `Universal ends101`, for the
  `R110H6` and `R110H4` tables, fails: a period-3 wall cannot stay period-3
  for ever ([`rule110-engine.md`](../universality/rule110-engine.md) §1).
- **Where no detector fits.**
  - `(2, 12)`, by a forcing argument made by hand. Rule 110 alone fits at
    `(2, 8)` in 16 entries, but then no flag can cross the new row's
    trailing run, and `eventD`'s read needs one to.
  - With `R110F`'s pass fixed, nothing fits at `(4, 3)`, `(5, 3)` or
    `(3, 5)`, nor at `(4, 4)` with the extra symbol a `0` cell.
  - Nor at `(4, 4)` with the extra symbol a `1` cell: `D1` is `0LD` or
    `1LD` by hand, and both searches are empty (the `0LD` one, 21.2G nodes,
    on jobe; [`rule110-detectors.md`](../universality/rule110-detectors.md)
    §2). So `(4, 4)` has no `eventD` detector with `R110F`'s pass.

### Routes tried and retired

None of these fits an open cell; each note says why.

- Binary tag ([`binary-tag.md`](../universality/binary-tag.md)).
- Reversible packet constructions ([`reversible.md`](../universality/reversible.md)).
- One- and two-entry edits of the near misses ([`near-miss.md`](../universality/near-miss.md)).
- Collatz, FRACTRAN and counter machines ([`collatz-route.md`](../universality/collatz-route.md)).
- Other universal systems: lag systems, CPMs, Korec, Wang, the Waterfall
  model, Schroeder's `U20` ([`untried.md`](../universality/untried.md)).
- Machines that do not shuttle ([`no-shuttle.md`](../universality/no-shuttle.md)).
- Free halts ([`free-halt.md`](../universality/free-halt.md)).
- PQ54's register below `(5, 4)` ([`register-transfer.md`](../universality/register-transfer.md)).
- Prior art through December 2026 holds no standard UTM at or below the
  antichain ([`prior-art-2026.md`](../universality/prior-art-2026.md)).

## Writeup and crate

- **Writeup:** `writeups/frontier.tex`, live at
  <https://a9l.im/blog/small-turing-machine-frontier>. It covers `(3, 8)`,
  `(8, 3)`, `(2, 14)` and `(2, 3)` in full, and points here for later moves.
- **Crate:** `utmost` 0.1.1 on crates.io, with zero dependencies; Rust CI
  passes on `main`.

## Verification boundaries

- **The kernel.** Every theorem in `lean/` and `lean-upstream/` is checked by
  the Lean 4 kernel with zero `sorry`.
- **End-to-end simulation.** A compiled Grill Tag or word-queue machine is
  too large to run end to end: a one-state halting TM compiles to about 91k
  Grill Tag runs on a register of `2²⁷`–`2²⁸` cells. So the Lean proof is
  the only end-to-end check there, and each table and stage is fuzz-tested
  separately.
- **Prior art.** Searches of esolangs.org, Code Golf and CSTheory Stack
  Exchange, bbchallenge, GitHub, X, arXiv and Zenodo found no standard UTM at
  or below the antichain, and no published decidability proof for
  `TM(2, 3)`. Watanabe's reported 21-rule `(7, 3)` has no spare halt entry. Negative
  searches cannot rule out unindexed work.
