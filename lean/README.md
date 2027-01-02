# `utmost` — Lean 4 formalization

Standalone Lean 4 (`v4.32.2`, see `lean-toolchain`) formalization with no
Mathlib dependency and zero `sorry`. Executable deciders (`DecidedBy`) and
UTM encoders (`UniformUTMWitness`, `StandardUTMWitness`) are computable
(`propext` and `Quot.sound` only); some decidability proofs also use
`Classical.choice`.

## Building

```bash
cd lean && lake build
```

The default targets `Utmost`, `Decidability` and `Universality` take
216 jobs.

The separate package [`../lean-upstream`](../lean-upstream/README.md)
builds the author's proof of `(13, 2)` with Mathlib. For `(5, 4)`,
`(7, 3)`, `(3, 7)`, `(11, 2)` and `(12, 2)`, this package proves the physical queue simulations and
`lean-upstream` completes the universality proofs. It compiles the shared
sources under its own toolchain and leaves this build alone.

Large emitted class tables (`M2N3`, `M3N2`, `M3N2Core`) and the walk
family's batch (`WalkBatch`) live under `lean/Generated/` (gitignored) and
have dedicated Lake targets documented below. Auxiliary compiled executables (`routes`, `cores`, `enum`) are also
non-default targets in `lakefile.toml`.

The [T19 and M7 reductions](../decidability/docket4x2/t19m7/README.md)
have an opt-in module. From `lean/`, run
`lake --wfail build Decidability.M4N2.Gliders.T19M7` to check the
arithmetic and word reductions, program encodings and conditional
deciders. Neither open machine contributes a row to a batch.

## Module map

### Core model (`Utmost/`)

- `TM.lean`, `Halting.lean`, `Decidability.lean` — Canonical `TM m n`,
  finite-support zipper `Tape n`, `step`/`run`, `Halts`/`HaltsFrom`/`HaltsBlank`,
  `DecidedBy`, `MachineDecidedBy`, and the no-halt filter `hasHaltTransB`.
- `Symmetry.lean` — `S_m × S_{n-1} × Z_2` symmetry group preserving halting;
  `decidedBy_of_representatives`.
- `Sweep.lean`, `Blanks.lean`, `Position.lean`, `Pigeonhole.lean`, `Simulation.lean` —
  Zipper sweep lemmas (`Tape.atR`/`atL`, `Reaches`), blank-padding invariance
  (`haltsFrom_congr`), integer-position configurations (`PConf`) for spatial
  arguments, pigeonhole, and many-to-one simulation (`halts_iff_of_simulation`).

### Decidability certificates, families, and assembly (`Utmost/`)

- `Closed.lean`, `Mitm.lean`, `Rank.lean`, `Exempt.lean`, `Descent.lean`, `Local.lean` —
  Closed regular attractors (`Mitm.check`, packed/piecewise forms `ofPacked`,
  `check_of_pieces`), lexicographic weighted-automaton ranks (`Rank.check`,
  `machineDecidedBy_of_rank`), exempt sets (`machineDecidedBy_of_rank_exempt`),
  finite-state descent, and general local stop predicates.
- `Steps.lean`, `ExemptGlue.lean`, `Orbit.lean` — the kit the hand proofs share.
  `Steps`: one step back for `Rank.Reaches` and `Halts` (`stepL`/`stepR`, whose
  transition entry `rfl` reads off the table) and `Rank.Reaches.same` for tapes
  with the same cells. `ExemptGlue`: an exempt set at a frontier (the head on a
  blank, the far side blank, and optionally a fixed prefix next to the head)
  reduced to its frontier configurations, with every shape fact one
  `decide +kernel` over the automaton (`Rank.exempt_frontierR`/`L`, `_at`).
  `Orbit`: a family of configurations the run keeps returning to never halts
  (`not_halted_of_orbit`, `not_halted_of_period`, `not_halts_of_orbit'`).
- `Family.lean`, `Route.lean`, `Cell.lean`, `CellRoute.lean`, `Reduce.lean`, `Enumerate.lean` —
  Structural families, proof-free routes (keeping decider axioms clean of
  family-proof `Classical.choice`), digit-tree symmetry-pruned class tables
  (`Cell.sweep`, `Cell.decidedBy_of_covered`), reduction of reducible machines
  to `(m - 1, n)`, and irreducible normal-form enumeration
  (`Enum.decided_of_covered`).
- **Proved structural families:** `Frontier.lean`, `Crossing.lean`,
  `Window.lean`, `FirstVisit.lean`, `Absorb.lean`, `OneSided.lean`,
  `Sustained.lean`, `Fenced.lean`, `Margin.lean`, `Typed.lean`,
  `Pushdown.lean`, `OneInk.lean`, `DeadHalt.lean`, `OneTurn.lean`,
  `TurnLoop.lean`, `Carry.lean`, `Sweeper.lean`, plus building blocks
  `Paste.lean` and `Threshold.lean`.
- `Trail.lean` — the trail family: a walk over the cells on one side of the
  head with a typing of the trail it leaves, the blank half a `Typed` table
  and the wall half proved by induction on length; certificates come from
  `decidability/docket4x2/trailcert.py` and are checked per machine
  (`Trail.decided`, samples in `Decidability/TrailSamples.lean`).
- `Walk.lean` — the walk family, zigzag 6's argument for any machine: visits
  to one side end by induction on length over a finite set of tails, the
  run walks to the other side, and over blanks a prefix abstraction of the
  visits meets a halt, an escape or a glider. Certificates come from
  `decidability/docket4x2/walkcert.py` (`Walk.decided`, samples in
  `Decidability/WalkSamples.lean`, all 969 machines of
  `decidability/data/4x2-walk-pass.tsv` in the target `WalkBatch`).
- `ExtentRep.lean` — `Extent` with calls that need only not raise the
  measure (`≤` for `<`, with `0 < B`), stopped at a nested repeat: the
  induction carries the (state, word) pairs of the open visits above at the
  same measure, and a visit either ends as the table says or meets one of
  them, which never returns. The decider is `Extent`'s stop test plus a
  nested-repeat check over as many steps as there are cells on the head's
  right (a repeat found in k steps goes one cell deeper every k). Every
  `Extent` certificate passes it. Imports only `Utmost.Extent`, outside the
  `Utmost` root; certificates from `decidability/docket4x2/repcert.py`, in
  the target `ExtentRepBatch`.
- `Span.lean` — the span family, a bound on space in place of a bound on
  time: side automata read each half-tape from its far end, every cell
  weighs at least 1 (a blank with nothing beyond it 0), each class adds a
  number, and no step raises the sum, so the tape's length stays below the
  start value and `Span.decide` runs the machine for
  `m·n·(n+1)^(2E)` steps (`Span.machineDecidedBy`). Not in the `Utmost`
  root import, so adding it rebuilds nothing; certificates come from
  `decidability/docket4x2/spancert.py` (an LP over class transitions), in
  the target `SpanBatch`.
- `LowCell.lean` — the lowest cell of a stretch, on `PConf`: under a
  decidable table condition (`Cond`: a state some left move leads to moves
  right only on a non-blank and writes the blank there), a stretch that
  starts and ends right of its lowest cell erased a non-blank there, visited
  it once and left everything further left alone (`lowest`); with `IsoCond`
  every non-blank it passed over is followed by a blank (`isolated`); and a
  chain of such stretches below a fixed cell is finite, since the cells from
  a blank boundary up to it fall as a number (`window_falls`, `descent`).
  Mirror versions by reflection (`lowest_right`, `isolated_right`,
  `descent_right`). Notes: `decidability/targets/4x2-few.md`, lowcell lane.
- `StepPotential.lean` — step potentials, on `PConf`: the tape read as a
  number in base `b`, heaviest at one end, plus a number for the state at
  the head. When every transition's bracket is negative (`Valid`, one
  integer inequality per entry, by `decide`), the potential falls at every
  step, so while a run stays at cells `≥ z` at most
  `bound C L = (2·phiMax + 2·kMax)·b^(L+1)` of its steps are at cells
  `≤ z + L` (`low_le`), and a run inside a window of span `L` halts or leaves
  it within that many steps (`exits`); `high_le` is the mirror, from a
  certificate for `M.reflect`. Under `LowCell.Cond` the certificate is
  generic (base 4, `condCert`, `low_le_of_cond`: `96·4^(L+1)`). Worked
  examples for #12 and #24 of `(4, 2)`. Certificates for the open holes come
  from `decidability/docket4x2/steppot/emit.py`. Notes:
  `decidability/targets/4x2-steppot.md`.
- `HeavyReturn.lean` — what a step potential settles: a run that stays at
  cells `≥ z` and comes back to `≤ P` after every time it is right of `P`
  halts or settles (`stops_left`, `reaches_left`, and mirrors), since at most
  `bound C (P - z)` of its steps are at `≤ P`. `reaches_left_walk` /
  `reaches_right_walk` replace the confinement by "walkers off the tape's
  heavy end settle", leaving `hE` as a statement about positions only.
  Worked cases: #18, #40 and #44 of `(4, 2)` in `HeavyBatch`, through
  `Heavy/Wall.lean`'s `hret_of_exc`. Notes:
  `decidability/targets/4x2-steppot.md` §7.
- `Calls.lean` — a scan's rules as data. `Prog` is a tree of reads, calls
  (with a context cell list), jumps (restarts on the same left tape),
  returns, stops and unreachable leaves, over several frames (start points)
  that call each other; `Ev` is its meaning on words. `check` walks it with
  a weighted automaton and, per frame, a signed credit table by (phase,
  input state, answer state), an entry set and an offset: `bound` says
  every return respects the table, and `total` (strict) says every word has
  an outcome, by induction on the cost plus a bonus for the state of the
  whole word. `link` replays each rule on the machine with `Macro.microN`,
  and `settles_or_returns` turns outcomes into `Reaches`. `settles_left`
  does the left continuation: each crossing of a left cell from a return
  point is another `Prog`, checked by `link`, and the blank end is a
  hypothesis. Each check is one `decide +kernel`. Worked cases: #17 of
  `(4, 2)` in `Few6Batch` and #31 in `Narrow2Batch`. Inference and the
  ranking search: `decidability/docket4x2/calls/`. Notes: `decidability/targets/4x2-calls.md`.

### Universality bridges (`Utmost/`)

- `Universality.lean` — `UniformUTMWitness` and `StandardUTMWitness`.
- `TwoTag.lean`, `CockeMinsky.lean`, `TagUniversality.lean` — Binary TM →
  2-tag normal form (`2 + 44m` symbols) → `StandardUTMWitness`.
- `BiTag.lean`, `TagToBiTag.lean`, `BiTagUniversality.lean`, `NearyWoods.lean` —
  Binary TM → `BiTag.Normal` → `StandardUTMWitness`, plus shared Neary–Woods
  tape/cycle lemmas.
- `GeneraTag.lean`, `TagToGenera.lean`, `GrillTag.lean`, `GeneraToGrill.lean`
  (with `GeneraToGrill/Pad.lean`), `GrillTagSpaced.lean`,
  `GrillTagUniversality.lean` — Full 4-link Grill Tag chain and its
  spaced-word / power-of-two-weight specialization (`GrillTagUTMWitness.toUniform`,
  `SpacedGrillWitness.toUniform`).
- `OptStep.lean` — Step systems with an optional next state (`Opt.Reaches`,
  `Opt.Reaches₁`, `Opt.Halts`), simulations between them
  (`Opt.Simulates.halts_iff`, `Opt.Simulates.trans`), and `TM.ostep`, a
  machine as such a system (`halts_ostep_iff`).
- `WordQueue.lean`, `CounterQueue.lean`, `GeneraToCounter.lean` (with
  `GeneraToCounter/{Pass,Expansion,BlockPass,Generation,Drain,Stop}.lean`),
  `CounterToWord.lean` (with
  `CounterToWord/{Sites,Sizes,Schedule,Lookup,Tiles,Controls,Output,Packet}.lean`),
  `WordQueueUniversality.lean` — The word-queue chain of `haskallcurry/UTMs`,
  carried over from its Lean and Mathlib proof: Genera Tag → a queue of
  packets with a counter of eighteen positions (`GeneraToCounter.halts_iff`)
  → a word-queue program whose price is a power of two
  (`CounterQueue.Table.halts_iff`, `program_cost`). Composed with
  `CockeMinsky` and `TagToGenera` as `WordQueue.halts_ofMachine`;
  `WordQueueWitness.toUniform` gives the `UniformUTMWitness`.
- `BitQueue.lean` — The queue of bits both of haskallcurry's machines run the
  word queue on: runs of appends and a delete, chunks of runs, and the bits
  of the word queue as blocks of pairs, with no machine in it.

### Decidable classes and Collatz proofs (`Decidability/`)

- `OneSymbol.lean`, `OneState.lean`, `NeverLeft.lean` — `(m, 1)`, `(1, n)`,
  and reducible 2-state machines (`D`).
- `M2N2.lean` (+ `M2N2/Table*`) — `(2, 2)` (`D`, default build, 625
  certificates).
- `M2N3.lean`, `M2N3/Families.lean`, `M2N3Slow.lean`, `M2N3/{Docket/*,Quadratic1,Shift1,Shift2,ZigzagOne,Confined}` —
  `(2, 3)` (`D★`, dedicated target `M2N3`; `M2N3Slow` and docket modules are
  in the default build).
- `M3N2.lean`, `M3N2/{Families,Routes,ByCore}` — `(3, 2)` (`D`, dedicated
  targets `M3N2` and `M3N2Core`).
- `M4N2/{Core,CheckRoutes,Special,SpecialLabelled,Hard/*,Docket/*}`, `M4N2Free.lean`, `M4N2FreeMore.lean` —
  `(4, 2)` reduction to ≤ 85,809 core orbits (`decidedBy_of_core`) plus
  individual proofs for the hardest survey and sample docket machines.
- `M4N2/Docket/Zigzag6.lean` — zigzag 6 of the `(4, 2)` docket: visits to
  the left by induction on length, the walk to the right, and a
  kernel-checked prefix abstraction of the visits (60 keys, emitted by
  `decidability/docket4x2/zigzag6lean.py`) for the walk over blanks
  (default build, `propext` + `Quot.sound`).
- `Collatz/{M7N2,M4N3,M3N4,M2N7}.lean` — Madison's four unary halting `3x+1`
  machines (`C✓`, default build, `propext` + `Quot.sound`).
- `Collatz/{Ternary,M5N3,M4N4,M3N7,M2N8}.lean` — Our four binary/ternary
  halting `3x+1` machines (default build, `propext` + `Quot.sound`).
- `*Samples.lean` — Kernel-checked smoke tests for certificates and families.

### Universal machines (`Universality/`)

`Universality.lean` imports these modules in the default build. The
standalone witnesses use `propext` and `Quot.sound`.

- `M4N5.lean` (`M4N5/{Machine,Reader,Queue,Runs,Blocks,Interpreter}.lean`) —
  `haskallcurry`'s `(4, 5)` (`U✓`, through `WordQueueWitness`; the bit queue
  with the delete first and a gate, on `Utmost/BitQueue.lean` and the
  prefix-XOR lemmas of `M2N14/Register.lean`).
- `M14N2.lean` (`M14N2/{Machine,Reader,Queue,Runs,Blocks,Interpreter}.lean`) —
  `haskallcurry`'s `(14, 2)` (`U✓`, through `WordQueueWitness`, on
  `Utmost/BitQueue.lean` and the prefix-XOR lemmas of
  `M2N14/Register.lean`).
- `M2N13.lean` (`M2N13/Machine.lean`) — `haskallcurry`'s `(2, 13)` (`U✓`,
  reusing `M2N14/Register.lean`).
- `M2N14.lean` (`M2N14/{Register,Machine}.lean`) — ais523's `(2, 14)` (`U✓`).
- [`M3N7.lean`](Universality/M3N7.lean) — Our [`(3, 7)`](../universality/3x7.md)
  (`U★`). `halts_iff` runs the `M7N3` queue on any nonempty command
  period. `Upstream.M3N7.uniformWitness` and `fixed_prefix_complete`
  are in `lean-upstream/`.
- `M3N8.lean` (`M3N8/{Skip,Machine}.lean`) — Our `(3, 8)` (`U★`).
- `M8N3.lean` (`M8N3/{Program,Machine}.lean`) — Our `(8, 3)` (`U★`).
- [`M7N3.lean`](Universality/M7N3.lean) — Our [`(7, 3)`](../universality/7x3.md)
  (`U★`). `halts_iff` simulates the cyclic parity queue for any power-of-two
  command period. `Upstream.M7N3.uniformWitness` and the fixed-program
  RE-completeness theorem are in `lean-upstream/`.
- [`M11N2.lean`](Universality/M11N2.lean) — Our [`(11, 2)`](../universality/11x2.md)
  (`U★`). The [shared proof](Universality/Paired.lean) verifies both
  binary queues, including the delayed halt at the next sample.
- [`M12N2.lean`](Universality/M12N2.lean) — Our [`(12, 2)`](../universality/12x2-utm.md)
  (`U★`). `lift` turns a guarded simulation through a binary queue into
  a simulation on the table. The packet compiler and fixed-prefix
  RE-completeness proof are in `lean-upstream/`.
- `M5N4.lean` — Our `(5, 4)` (`U★`, PQ54): `halts_iff`, the simulation of the
  fused parity queue on the integrate-then-difference register. Its
  `uniformWitness` is in `lean-upstream/` (`Upstream.M5N4`), joined to
  `haskallcurry`'s `(13, 2)` proof, since the queue's universality is that
  proof.
- `M2N17.lean` — Our `(2, 17)` 2-tag machine (`R17`).
- `R110.lean` — Rule 110 on finite rows over a 0 background (`R110.next`,
  checked against Wolfram's table), `R110F` at `(4, 3)` proved exact, and
  the halting tables `R110H6` at `(6, 3)` and `R110H4` at `(4, 4)`
  (`halts_iff`). Their `witness`es turn `R110.Universal ends101` into a
  `UniformUTMWitness`, but that structure has no inhabitant (every valid
  row eventually ends `1 0 1`; `universality/rule110-engine.md` §1, by hand
  with exhaustive checks), so they are vacuous.
- `R110D63.lean` — `R110D63` at `(6, 3)`: `R110F`'s pass and walk with a
  right end that halts when the row ends `0 1 1` and the run of `1`s ending
  the next row has `0 0` in front (`eventD`, what a `D` glider makes at the
  ether's wall and `A` gliders never do). `halts_iff`, and a `witness` from
  `R110.Universal eventD`, which is open; `propext`, `Quot.sound` only.
- `R110D36.lean` — `R110D36` at `(3, 6)`, on the same event from the same
  padded tape: `A` is both the pass's first state and the walk home (the
  pass writes `3`/`4`, the walk puts back `1`/`2`), and a row ending `0 1 1`
  sends a blank hole left over the run of `1`s, then marks `0`s (`walk`,
  `marks2`). `halts_iff` is `R110D63`'s word for word, and `witness` takes
  the same `R110.Universal eventD`; `propext`, `Quot.sound` only.
- `R110D122.lean` — `R110D122` at `(12, 2)`, on the same event, with each
  Rule 110 cell written as a marker `1` and then its value. Since `0 0`
  occurs only left of the row, the walk home is two states. `halts_iff` and
  `witness` are `R110D63`'s, with the pair encoding; `propext`, `Quot.sound`
  only.
- `M3N9.lean` — Kudlek & Rogozhin's `(3, 9)` (`U`).
- `M5N5.lean` — Neary & Woods's `(5, 5)` (`U`).

---

## Reproducing the emitted class tables

### The class `(2, 3)` (`lake build M2N3`)

`Decidability.M2N3.decidedBy` rests on 91,117 certificates (~71 MB emitted
Lean across 2,610 modules, 11.5 CPU-hours / 80 min wall time at 9 processes on
x86-64 Linux; see [`../decidability/targets/2x3.md`](../decidability/targets/2x3.md)).
The committed certificate store `decidability/data/2x3-certs.txt.gz` (7.6 MB)
reproduces the exact emitted table in seconds without re-running search:

```bash
mkdir -p target
gunzip -c decidability/data/2x3-certs.txt.gz > target/2x3-certs.txt
rm -rf lean/Generated/M2N3
cargo run --release -- rank 2 3 --families frontier,never-left --threads 24 \
    --certs target/2x3-certs.txt --no-search \
    --certs decidability/data/2x3-certs-raised.txt \
    --certs decidability/data/2x3-certs-docket.txt \
    --proved decidability/data/2x3-proved.tsv \
    --proved decidability/data/2x3-proved-docket.tsv \
    --proved decidability/data/2x3-proved-quadratic.tsv \
    --proved decidability/data/2x3-proved-zigzag.tsv \
    --proved decidability/data/2x3-proved-shift.tsv \
    --out target/2x3-missing.tsv \
    --lean Generated.M2N3.Table --lean-root lean \
    --chunk-certs 64 --chunk-rows 371293 --chunk-weight 150000 \
    --split-weight 150000 --file-chunks 1 \
    --family-term Decidability.M2N3.family \
    --family-import Decidability.M2N3.Families
cd lean && lake build M2N3
```

To re-run the automated certificate search from scratch (~90 CPU-min) instead
of reading the committed store, replace `--certs target/2x3-certs.txt --no-search`
with `--certs-out target/2x3-certs.txt`.

**Memory & chunking notes:** Kernel memory scales roughly linearly with
certificate weight (`Entry::weight` in `src/cell.rs`). `--chunk-weight 150000`
and `--file-chunks 1` cap each chunk process, and `--split-weight 150000`
moves heavy certificates (105 of them, up to 256 × 21 states) into piecewise
modules (`Generated/M2N3/Table/Split<code>/`) using `Mitm.check_of_pieces` and
`Rank.check_of_pieces` (1.1–2.7 GB per piece vs. > 23 GB whole). Late docket
machines are filed through `--proved` rather than `--certs` so adding one
rebuilds only its own chunk, `Table/Proved.lean`, and `Table.lean`.

### The class `(3, 2)` (`lake build M3N2` and `lake build M3N2Core`)

`Decidability.M3N2.decidedBy` covers 153,929 halting orbits via 6 structural
families (145,667 orbits) and 8,262 certificates (5.6 MB emitted Lean across
413 modules, 471 jobs, 1.95 CPU-hours on x86-64 Linux; see
[`../decidability/targets/3x2.md`](../decidability/targets/3x2.md)).

```bash
# 1. Enumerate the 153,929 halting orbit representatives
cargo run --release -- rank 3 2 --no-search --out target/3x2-rows.tsv

# 2. Classify each row with the compiled Lean family tests (~95 s)
(cd lean && lake build routes &&
    .lake/build/bin/routes 3 2 < ../target/3x2-rows.tsv > ../target/3x2-routes.tsv)

# 3. Unpack committed certificates (or swap for --certs-out to re-search in ~3 CPU-min)
mkdir -p target
gunzip -c decidability/data/3x2-certs.txt.gz > target/3x2-certs.txt
R=target/3x2-routes.tsv
rm -rf lean/Generated/M3N2
cargo run --release -- rank 3 2 --threads 24 \
    --families "frontier,reducible@$R,absorb@$R,first-visit@$R,window-cell@$R,window-1@$R" \
    --certs target/3x2-certs.txt --no-search \
    --certs decidability/data/3x2-certs-raised.txt \
    --certs decidability/data/3x2-certs-docket.txt \
    --out target/3x2-missing.tsv \
    --lean Generated.M3N2.Table --lean-root lean \
    --chunk-certs 64 --chunk-rows 371293 --chunk-weight 150000 --row-weight 40 \
    --split-weight 150000 --file-chunks 1 \
    --family-term Decidability.M3N2.family \
    --family-import Decidability.M3N2.Families

# 4. Build and print axioms
cd lean && lake build M3N2
```

`--row-weight 40` charges the tree walk and failed family tests into
`--chunk-weight` so each chunk stays around 10–14 CPU-s and 3–3.5 GB.

`(3, 2)` is also re-proved through the `(4, 2)` irreducible-core enumeration
(`Decidability.M3N2.ByCore`, `lake build M3N2Core`: 193 jobs, 23 CPU-min,
0.6 MB emitted); commands are in section 7 of
[`../decidability/targets/4x2-enumeration.md`](../decidability/targets/4x2-enumeration.md).

### The walk family's batch (`lake build WalkBatch`)

The 969 core machines of `(4, 2)` that the walk family's Python sweep passes,
each with a `Walk.Cert` checked in the kernel
([`../decidability/targets/4x2-walk.md`](../decidability/targets/4x2-walk.md)):

```bash
python3 decidability/docket4x2/walkcert.py --emit decidability/data/4x2-walk-pass.tsv lean
cd lean && lake build WalkBatch
```

20 modules of 50 machines (`Generated/Walk/Part<i>.lean`), 38 jobs, 40 to
55 s wall and 7 to 9 CPU-minutes on an M5 Max, at most 3.7 GB per process.
