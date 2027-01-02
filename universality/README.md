# Standard Universality Frontier (Upper Staircase)

Work aimed at pushing the **standard universal** boundary down-left:
constructing and Lean-verifying smaller single-tape deterministic UTMs on
finite-support tapes over a blank background with an explicit `.halt`
transition.

## Formal target and reusable Lean bridges (`lean/Utmost/`)

A universality witness in `lean/Utmost/Universality.lean` (`UniformUTMWitness`
or `StandardUTMWitness`) pairs a concrete machine `U : Utmost.TM m n` with a
computable finite-tape encoder from arbitrary binary Turing machines `M` and
finite tapes `t` such that `Halts U (.running q0 (encode M q t)) ↔ Halts M (.running q t)`.

Five machine-independent reduction bridges live in `lean/Utmost/` so new
machines only need a simulation proof against an intermediate model:

1. **2-tag systems (`CockeMinsky.lean`, `TwoTag.lean`, `TagUniversality.lean`):**
   Reduces binary `TM m 2` to 2-tag systems in `TwoTag.Normal` over `2 + 44m`
   symbols (`TwoTagUTMWitness.toStandardOfNormal`). Used by `(3, 9)` and
   `(2, 17)`.
2. **Bi-tag systems (`BiTag.lean`, `TagToBiTag.lean`, `BiTagUniversality.lean`, `NearyWoods.lean`):**
   Reduces binary TMs through 2-tag normal form to `BiTag.Normal`
   (`BiTagUTMWitness.toStandardOfNormal`), with shared Neary–Woods tape-layout
   and cycle helpers. Used by `(5, 5)`.
3. **Grill Tag (`GeneraTag.lean`, `TagToGenera.lean`, `GrillTag.lean`, `GeneraToGrill.lean`, `GrillTagUniversality.lean`):**
   Formalizes ais523's 4-link chain (binary TM → 2-tag → Genera Tag → Grill
   Tag, cyclic tag with appendants `0(10)^n`). `GrillTagUTMWitness.toUniform`
   turns any Grill Tag simulator into a `UniformUTMWitness`. Used by `(2, 14)`
   and `(2, 13)`.
4. **Spaced Grill Tag with power-of-two weight (`GrillTagSpaced.lean`, `GeneraToGrill/Pad.lean`):**
   Proves two invariants of compiled Grill Tag instances—words are *spaced*
   (every `1` is followed by `0`, so `10` fits in one cell) and run `1` is
   never read on a `1` (letting program weight be padded to `2^e` in the
   compiler, eliminating in-machine padding). `SpacedGrillWitness.toUniform`
   is used by `(3, 8)` (both invariants) and `(8, 3)` (power-of-two weight on
   arbitrary words).
5. **Word queue (`OptStep.lean`, `WordQueue.lean`, `CounterQueue.lean`, `GeneraToCounter.lean`, `CounterToWord.lean`, `WordQueueUniversality.lean`, `BitQueue.lean`):**
   Carries over `haskallcurry/UTMs`'s chain below Genera Tag: Genera Tag →
   18-position counter-packet queue → cyclic word-queue program on a queue of
   bits whose price is a power of two, joined to bridge 3's 2-tag chain.
   `WordQueueWitness.toUniform` yields a `UniformUTMWitness`, and
   `BitQueue.lean` holds the machine-independent bit-queue compilation. Used
   by `(14, 2)` and `(4, 5)`.

## Active antichain and next targets

| Record | `m·n` | Mark | Origin & model | Immediate next target & current wall |
|---|---:|---|---|---|
| `(2, 13)` | 26 | `U✓` | `haskallcurry/UTMs`, Grill Tag (`2x13.md`) | **`(2, 12)`** — all 26 entries used; Grill Tag recuts come up 1 symbol short (`grill/recut-2x12.md`); parity queue 2 symbols short, bit queue no better (`2x12-parity.md`); no Rule 110 detector fits (`rule110-ends.md`) |
| `(3, 7)` | 21 | `U★` | Found & proved here, the same queue as `(7, 3)` with a cyclic shift register ([`3x7.md`](3x7.md)) | **`(3, 6)`** — the transfer uses 18 moves plus explicit halts. The Rule 110 route depends on `R110.Universal eventD`. |
| `(4, 5)` | 20 | `U✓` | `haskallcurry/UTMs`, gated bit queue via `WordQueueWitness` (`4x5-machine.md`) | **`(4, 4)`, `(3, 5)`** — all 20 entries used; `(4, 4)` see `(5, 4)`'s row; at `(3, 5)` nothing known fits (`4x4-3x5.md`) |
| `(5, 4)` | 20 | `U★` | Found & proved here, `haskallcurry`'s parity queue fused on an integrate-then-difference register (`5x4-architectures.md`); joined to the `(13, 2)` proof in `lean-upstream/` | **`(4, 4)`** — all 20 entries used; every register-driven queue table there runs `IPQ44`'s system, whose universality is open and looks very unlikely (`4x4-design.md`, `ipq44-core.md`) |
| `(7, 3)` | 21 | `U★` | Found & proved here, parity queue with tokens `10` and `110` ([`7x3.md`](7x3.md)) | **`(6, 3)`** — all 21 entries used. The Rule 110 route at `(6, 3)` depends on `R110.Universal eventD`. |
| `(11, 2)` | 22 | `U★` | Found & proved here, a paired register and a delayed empty test ([`11x2.md`](11x2.md)) | **`(10, 2)`** — the binary table uses all 22 entries including the explicit halt. |

## Current walls and paradigm leads

- **2-tag and bi-tag surgery** hits role walls: locating the data front after
  a clean return and carrying "unit vs. terminator" to the right end leave
  little slack (`design.md`, `2x16.md`, `3x8-tag.md`, `4x5.md`, `14x2.md`).
- **Prefix-XOR Grill Tag** eliminates pointers and restoration—supporting
  `(2, 13)`, `(3, 8)`, and `(8, 3)`—but odd-length appendants `0(10)^n` force
  two append trips plus a halt entry, stopping 1 entry shy at `(3, 7)` and
  `(7, 3)` and 1 symbol shy at `(2, 12)`.
- **Bit queue (`WordQueueWitness`):** Supports `(4, 5)` and `(14, 2)` by
  running single-cell bits where both bits append; still 1 entry short at
  `(3, 7)` and `(7, 3)` (`X37`), though 20-instruction + halt tables exist
  there for modified systems (`strict.py`, `after-14x2.md`) whose universality
  is open.
- **Parity queue (`(13, 2)`):** Appends `1 0 1` or `0 1 0 1` based on the
  parity of zeros in the queue, so the scanner carries no bit from the front
  and halts on an empty-queue pop (`13x2.md`). Its split half-push runs in 21
  entries without a halt at `(3, 7)` and `(7, 3)` (`T37PQ`, `FH73`).
- **Shorter parity queue**. Moving the separator at every command
  and differencing on the return pass gives `(7, 3)` with a halt. The
  [compiler](7x3.md) uses two alternating programs and a pair of independently
  readable bits per unit. It shares the stack controller of `(13, 2)`.
  The [three-state transfer](3x7.md) uses the left turn to extend the longer token.
- **Other paradigm directions:** Unary / modular-affine / FRACTRAN-like
  systems (given Madison's compact unary `3x+1` machines at `(7, 2)`,
  `(4, 3)`, `(3, 4)`, `(2, 7)`), binary tag systems (Halava & Salo
  `arXiv:2612.09469`; costed and retired in `binary-tag.md`).
- **Binary parity queues (`(11, 2)` and `(12, 2)`).** A command frees one data cell.
  The register gains that cell and a blank at its other end. The program
  selects only safe samples, so two states suffice for the return. The
  packet compiler is shared with the short parity queue.
- **Rule 110 on finite rows:** detectors at `(12, 2)`, `(6, 3)` and `(3, 6)`
  halt exactly when a `D` glider reaches the ether's wall (`R110D122`,
  `R110D63`, `R110D36`, in Lean), so `R110.Universal eventD` would move
  `(6, 3)` and `(3, 6)` and give a second proof at `(12, 2)`. Whether it
  holds is open (`rule110-eventd.md`).

Fuzz-testing candidate machines and encoders against hundreds of random
systems via `utmost` or Python scripts under `scripts/` before formalizing
catches encoding edge cases early.

## Index of notes

**Proved machines & baselines:**
- [`3x7.md`](3x7.md) — The `(3, 7)` transfer with 18 move instructions.
- [`7x3.md`](7x3.md) — The `(7, 3)` table, queue proof, packet compiler,
  executable uniform witness and fixed-program RE-completeness.
- [`5x4-architectures.md`](5x4-architectures.md) — Our `(5, 4)` machine
  (`PQ54`, the integrate-then-difference register), its Lean proof and join,
  and the `(4, 4)` account (`IPQ44`).
- [`11x2.md`](11x2.md) — The eleven-state machine, its delayed halt and
  four 48-token copying schedules.
- [`12x2-utm.md`](12x2-utm.md) — The twelve-state machine, its moving program,
  the two output words and the proof of safe sampling.
- [`13x2.md`](13x2.md) — `haskallcurry`'s `(13, 2)` parity-queue machine,
  upstream proof size, and parity-queue tests at `(7, 3)` and `(3, 7)`.
- [`8x3.md`](8x3.md) — Our `(8, 3)` machine (`INV`, reversed register + inverted queue).
- [`4x5-machine.md`](4x5-machine.md) — `haskallcurry`'s `(4, 5)` machine and
  standalone `lean/` proof.
- [`3x8.md`](3x8.md) — Our `(3, 8)` machine (`G38`, spaced Grill Tag).
- [`2x13.md`](2x13.md) — `haskallcurry`'s `(2, 13)` machine and Lean proof.
- [`14x2.md`](14x2.md) (§7), [`binary14/`](binary14/) — `haskallcurry`'s
  `(14, 2)` machine and word-queue proof notes.
- [`2x14.md`](2x14.md) — ais523's `(2, 14)` machine and 4-link Grill Tag proof.
- [`2x17.md`](2x17.md) — Our `(2, 17)` 2-tag machine (`R17`, paired-use families).
- [`2x18.md`](2x18.md) — Stage invariants of Rogozhin's `(2, 18)`.
- [`baselines.md`](baselines.md), [`notes.md`](notes.md) — Record-holder tables,
  bench findings, and literature notes.

**Open-frontier analyses & paradigm studies:**
- [`7x3-variants.md`](7x3-variants.md) — The `(7, 3)`/`(3, 7)` halting
  variants as systems: `V37b`'s staircase, dual rail and a nesting gate in
  `N1`, prior art.
- [`12x2-2x12-ideas.md`](12x2-2x12-ideas.md) — Why every twelve-state halt
  on the parity queue is decidable, single-arrival far ends at `(2, 12)`, a
  second `(2, 13)` table.
- [`binary-tag.md`](binary-tag.md) — Neary's and Halava–Salo's binary tag
  systems as an intermediate model: three views (one is cyclic tag with the
  deletion as program length), costed against the walls and retired.
- [`collatz-route.md`](collatz-route.md) — Collatz, FRACTRAN and counter
  machines against the frontier, and a `(15, 11)` machine for generalized
  Collatz functions.
- [`after-14x2.md`](after-14x2.md) — Bit-queue and modified-system tables at
  `(3, 7)`, `(7, 3)`, `(5, 4)`, `(13, 2)`, and `(2, 12)`.
- [`after-2x13.md`](after-2x13.md) — Triage of the `(2, 13)` blank-as-`q`
  trick and `(7, 2)` `3x+1` machine on neighboring cells.
- [`reversible.md`](reversible.md) — The injective `(7, 3)`/`(3, 7)`
  tables against reversible computation: garbage that passes a carry, why
  it must be a coset and is an exact vacuum at `(7, 3)` (never at a register
  length), `V37b`'s immortal sector.
- [`near-miss.md`](near-miss.md) — One- and two-edit neighbourhoods of the
  near-miss tables at `(12, 2)`, `(7, 3)`, `(4, 4)` and `(3, 7)` against Grill
  Tag, the bit queue and the parity queue, on restricted inputs too: no hit.
- [`t12a-trick.md`](t12a-trick.md) — `T12a`'s halt trick at `(7, 3)` and
  `(3, 7)`: its saving is already in `FH73` and `T37PQ` (with three symbols
  the empty test is free); the missing entry is elsewhere (at `(7, 3)` the
  command states are also the queue walk, so the separator and the queue's
  end are one event; at `(3, 7)` the turn and the last pop share `(A,_)`),
  and re-encoding the letters with the third symbol makes it worse.
- [`free-halt.md`](free-halt.md) — Where a halt entry comes from: nine
  records read (eight halt when a state working on a region meets what lies
  past it because the region is empty), nine tricks priced in entries, and
  the one-short tables measured against them (the fifteen `(6, 2)` 3x+1
  simulators and `sep12` are each two or more states from a halt).
- [`cheap-queue.md`](cheap-queue.md) — `T12a`, a 12-state table with a halt
  (23 instructions) that runs ais523's register and a new queue system, CQ:
  the `(13, 2)` without state `P`, the return walk's double-zero repair also
  finishing the pop, the queue in `(1 | 1 0)*` so that the front is `1`
  unless the queue is empty. CQ integrates its reads over all consumed token
  ends, pushes like a fair coin and is very probably not universal; on this
  two-symbol shape a parity-queue-like system needs a thirteenth state.
- [`12x2-2x12-design.md`](12x2-2x12-design.md) — The `(13, 2)`'s and the
  `(2, 13)`'s entries by job; `sep12`, a 12-state parity-queue table with all
  24 entries and no halt (a separator `0 1` and an exit fix take out state
  `F`, but the push end is a pop of the empty queue, so a halt costs two
  states); the family's count of 26 entries; and lead 1 at `(2, 12)` priced
  (a Lucas filter on the program, no known system tolerates it).
- [`12x2-reader.md`](12x2-reader.md) — The `(12, 2)` door through a register
  reader that exits without `0 0`: it frees `F` only with the marker's
  double zero gone too, so eight reader entries; no four-state reader under
  the bare walk exists (right-moving and up to two left moves, complete),
  and the cheapest clean one, nine entries, leaves 25 before the marker.
- [`4x4-design.md`](4x4-design.md) — A 16-entry machine designed for
  `(4, 4)`: PQ54's and the `(4, 5)`'s entries by job (19 and 20, none
  spare), why every register-driven queue table at `(4, 4)` runs `IPQ44`'s
  system, 18 entries at `(6, 3)`/`(3, 6)` (four short), and `R110T35`, a
  Rule 110 sweep at `(3, 5)` whose `1 0 1` halt is vacuous.
- [`v37b-medium.md`](v37b-medium.md) — `V37b` and the four `(7, 3)` systems
  as media: differences are transported and never multiply (a free gas), and
  with a power-of-two period or integer growth the carry is finite, so those
  programs are D0L systems on finitely many states and decidable. Open:
  irrational growth at odd periods.
- [`v37b-mean2.md`](v37b-mean2.md) — `V37b` at mean 2: the stream is one
  region's orbit under a lattice bijection that is a shear, with an exact
  quadratic invariant per sector, so signals (moving dipoles) keep their
  levels and only pass or halt. Retires mean 2 as a route to `(3, 7)`.
- [`ipq44-core.md`](ipq44-core.md) — `IPQ44`'s system, the one every
  register-driven `(4, 4)` table runs, as a self-describing tag system: a
  queue is the word of its next `n` commands' reads, and each turnover maps
  `n` to `3p - |w|`. The window map behaves as a hash for every program
  tried, so no signal survives a turnover; periodic windows are solved
  exactly. Universality very unlikely; decidability behind a Collatz-type
  barrier.
- [`grill/`](grill/) — Grill Tag proof notes (`lean-*.md`) and recut logs
  (`recut-*.md`, `system-4x5.md`, `system-5x4.md`, `recut-2x12.md`, `recut-7x3.md`).
- [`3x8-tag.md`](3x8-tag.md), [`4x5.md`](4x5.md), [`14x2.md`](14x2.md) (§0–6),
  [`2x16.md`](2x16.md), [`design.md`](design.md) — 2-tag, bi-tag, and
  nested-production queue explorations.
- [`echo2.md`](echo2.md) — Echo Tag at `n = 2` analysis.
- [`paradigms/README.md`](paradigms/README.md) — Semi-weak vs. standard
  obstructions and unfollowed paradigm leads.
- [`no-shuttle.md`](no-shuttle.md) — Machines that don't shuttle: why queue
  machines shuttle, what Rule 110's backgrounds cost a standard machine,
  `R110F` (Rule 110 on finite configurations, `(4, 3)`) and `R110S`
  (register-fed, `(6, 5)`), Rule 110's left edge as an `A`-glider gun.
- [`prior-art-2026.md`](prior-art-2026.md) — What was posted through
  December 2026: Watanabe's 1966 `(7, 3)` (21 rules, dynamic stops, no halt
  entry), Schroeder's standard `(5, 5)` U20 and U21, Yokoyama's reversible
  `(4, 2)` decided in Lean, the BBB(4) champion as a Collatz-like `(4, 2)`
  machine with no halt, and nothing on Rule 110 from finite rows.
- [`rule110-cook.md`](rule110-cook.md), [`rule110-left.md`](rule110-left.md),
  [`rule110-wall.md`](rule110-wall.md), [`rule110-halt.md`](rule110-halt.md) —
  Rule 110 from finite rows: the literature and Cook 2009's compiler as a
  bench, the left front and its eaters, the passive right wall, and the
  halting tables at `(6, 3)` and `(4, 4)` (`lean/Universality/R110.lean`).
  [`rule110-engine.md`](rule110-engine.md) §1: no finite row keeps its wall
  period-3 for ever, so those tables halt on every valid word.
  [`rule110-swap.md`](rule110-swap.md): an `Ebar` tape read by `A` leaders
  from the left (clean reads and appends exist; still needs an engine and
  the `(8, 3)` detector).
- [`rule110-engine.md`](rule110-engine.md) — Engines and the halting event:
  the wall cannot stay period 3 (so `ends101` is always reached), the
  detector searches, and `R110D63` at `(6, 3)`, which halts when a `D`
  reaches the ether's wall (`lean/Universality/R110D63.lean`).
- [`rule110-eventd.md`](rule110-eventd.md) — Layouts for `Universal eventD`:
  a `D` survives at most one `A` and every other right-mover but `E3`; two
  halt channels work in isolation (a dark wall with a parked `C1` fired by
  5 or 6 `A`s, and a lit wall fed single `A`s of the right spacing, plugged
  by a `C2` that loops on 7 `A`s a turn, fired by a `C2` then a `D`), and
  every layout breaks at supply.
- [`rule110-passes.md`](rule110-passes.md) — Detectors on other passes for
  `(4, 4)`, `(5, 3)`, `(3, 5)`: none. The `D` at the wall is "the wall's
  trailing run of `1`s reaches 6" (equivalently a row ending `00011` two
  steps later), every other sweep transducer is larger than `R110F`'s,
  persistent marks carry one bit to the turn, and shallow multi-round
  detection needs three or four states of memory.
- [`rule110-detectors.md`](rule110-detectors.md) — The detector side
  finished: `R110D36` at `(3, 6)` on the same event and padded tape
  (`lean/Universality/R110D36.lean`).
- [`rule110-ends.md`](rule110-ends.md) — `eventD` at the two-symbol and
  two-state ends: `R110D122` at `(12, 2)` in Lean
  (`lean/Universality/R110D122.lean`); `(2, 12)` forced out by hand (the
  trailing run carries no flag).
- [`rule110-source.md`](rule110-source.md),
  [`rule110-program.md`](rule110-program.md),
  [`rule110-supply.md`](rule110-supply.md) — Supply for a lit wall: which
  `A` streams a parked `C2` plugs (classes mod 84), converters of the
  front's stream, why gun-borne payloads settle to period 2, and SAT
  bounds on period-3 objects in the gun's frame.
- [`rule110-dress.md`](rule110-dress.md) — Dressings of Cook's gun: its
  core is rigid, a `B` from behind deletes one `A`, and the two streams
  decouple, so a modulated gun is a payload divider and nothing more.
- [`rule110-debruijn.md`](rule110-debruijn.md) — Complete de Bruijn
  searches: no slow glider at five more periods, no stationary gun to
  period 36, and a new periodic background at (32, −2).
- [`rule110-finite.md`](rule110-finite.md) — Do clean gliders collide
  finitely often? Proved for 33 types (an exact pairwise potential);
  beyond them compounds and type-level pumps block a potential.
- [`rule110-spacing.md`](rule110-spacing.md) — Gap-dependent chemistry:
  stable `Ebar` pairs compose, one tight pair triples a datum, and a
  remnant reads spacing mod 10 cleanly; the queue can't grow yet.
- [`rule110-grow.md`](rule110-grow.md) — Can the spacing read grow its
  queue? No route found: reads give at most 2 data per pair, and every
  way to more is closed; a full read-write cycle runs exactly.
- [`rule110-rom.md`](rule110-rom.md) — The `B` multiplier as a ROM
  reader: one chain keeps the tape, reads two characters at most, never
  restores it, and its data cancel against the `B` stream.
- [`rule110-tag.md`](rule110-tag.md) — The swap layout's hard-wired tag
  route: crossing is a two-state transducer, `F` writes give one lasting
  symbol (unary), and no read from the left deletes a character.
- [`rule110-conv.md`](rule110-conv.md) — Converters of the front's
  stream: the cheapest stage is a modulator clean collisions can't make;
  SAT rules out the cheap slots to width 20–24.
- [`rule110-blank.md`](rule110-blank.md) — No blank source ahead of a
  trailing gun: `F`s drift into the gun, and an `E`-family source must
  divide its `B`s by about 30.
- [`rule110-cavity.md`](rule110-cavity.md) — The two-gun cavity is a
  frozen counter, not a delay line, and each gun's own streams shield it,
  so it has no port; junk ahead can move a live gun once.
- [`rule110-map.md`](rule110-map.md) — One dependency map for
  `Universal eventD`: every open entry is supply; valves, the crossing
  principle and two power regimes; no powered reflector in the clean
  model; a uniform-input tag route alive on paper; partial and
  conditional impossibility statements.
- [`rule110-plug.md`](rule110-plug.md) — Lit-wall halts: one `D` at a
  count `≡ 5 (mod 7)` halts by starving the old plug; the necklace
  condition in simulation; parity and thinning constraints on any
  pluggable source, and its cheapest open slots.
- [`rule110-literature.md`](rule110-literature.md) — The published guns,
  gliders and collision atlases read against the supply barrier: nothing
  gets around it; `H` and `Bhat` added to the collision model; no slow
  glider of period below 29 (de Bruijn search).
- [`scripts/README.md`](scripts/README.md) — Python invariant checks and
  scratch interpreters.
