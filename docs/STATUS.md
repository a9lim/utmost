# Current state and open docket

Authoritative snapshot of `utmost`'s active frontier antichains, Lean 4
verification status, provenance, and open targets. [`README.md`](../README.md)
holds the public `[2, 14]²` table; detailed logs live under
[`decidability/`](../decidability/README.md) and
[`universality/`](../universality/README.md).

Last updated: 2026-12-28.

## At a glance (`[2, 14] × [2, 14]`)

- **Open gap:** **28 cells** inside `[2, 14]²`.
  - **1** non-Collatz open cell (`?`): `(4, 2)`.
  - **6** Collatz-like cells (`c`): `(5, 2)`, `(6, 2)`, `(3, 3)`, `(2, 4)`, `(2, 5)`, `(2, 6)`.
  - **4** directly Lean-verified halting `3x+1` cells (`C✓`): `(7, 2)`, `(4, 3)`, `(3, 4)`, `(2, 7)` (Madison's unary machines).
  - **17** cells dominating `C✓` (`C`).
- **Decidable antichain:** `(1, n)`, `(m, 1)`, `(2, 3)` (`D★`), `(3, 2)` (`D`), plus `(2, 2)` (`D`) — all Lean-verified in `lean/`.
- **Standard universal antichain:** `(13, 2)` (`U✓`), `(8, 3)` (`U★`), `(5, 4)` (`U★`, new 2026-12-28), `(4, 5)` (`U✓`), `(3, 8)` (`U★`), `(2, 13)` (`U✓`).
  - Inside `[2, 14]²`, all **138** universal cells are directly Lean-verified (`U★`/`U✓`) or implied by one (`U`). Neary & Woods's `(6, 4)` and `(7, 4)` above it, the two literature-only cells until now, lie above `(5, 4)`.
- **Lean builds:**
  - `cd lean && lake build`: 191 jobs, zero `sorry`, no Mathlib.
  - `cd lean-upstream && lake exe cache get && lake build`: 2,699 jobs with Mathlib, checking `(13, 2)` via its author's proof joined to `Utmost.TM 13 2`, and `(5, 4)` by joining PQ54's simulation (proved in `lean/`) to that proof.

## Decidable antichain (arbitrary finite inputs)

| Cell | Mark | Prior work | Lean theorem & module | Axioms (decider / proof) | Build / notes |
|---|---|---|---|---|---|
| `(1, n)` | `D` | Hermann (1968) | `Utmost.OneState.decidedBy` (`Decidability/OneState.lean`) | none / `+choice` | Default build; half-tape response calculus ([`decidability/one-state.md`](../decidability/one-state.md)). |
| `(m, 1)` | `D` | Trivial | `Utmost.OneSymbol.decidedBy` (`Decidability/OneSymbol.lean`) | none / none | Default build. |
| `(2, 2)` | `D` | Pavlotskaya (1973), Kudlek (1996) | `Decidability.M2N2.decidedBy` (`Decidability/M2N2.lean`) | `propext, Quot.sound` / same | Default build; 625 orbit certificates via `Utmost.Cell`. |
| `(2, 3)` | `D★` | Claimed unpublished by Pavlotskaya (1973) | `Decidability.M2N3.decidedBy` (`Decidability/M2N3.lean`) | `propext, Quot.sound` / `+choice` | `lake build M2N3` (2,667 jobs, 11.5 CPU-h, 71 MB emitted from `decidability/data/2x3-certs.txt.gz`). 230,599 halting orbits: 139,471 by `Frontier` + `NeverLeft`, 91,117 by closed set + rank, 11 by individual Lean theorems (`M2N3Slow.lean` and `M2N3/` docket modules are in the default build). |
| `(3, 2)` | `D` | Pavlotskaya (1978) | `Decidability.M3N2.decidedBy` (`Decidability/M3N2.lean`) | `propext, Quot.sound` / `+choice` | `lake build M3N2` (471 jobs, 2 CPU-h, 5.6 MB emitted from `decidability/data/3x2-certs.txt.gz`). 153,929 halting orbits: 145,667 by 6 families, 8,262 by closed set + rank. Also proved via the core route (`lake build M3N2Core`, 193 jobs, 23 CPU-min, 0.6 MB emitted). |

## Standard universal antichain (finite tape, explicit halt)

All witnesses in `lean/` have computable encoders and pass `#print axioms`
with only `propext` and `Quot.sound` (default `lake build`). `(13, 2)` is
checked in `lean-upstream/` via its author's Mathlib proof, where
`uniformWitness` is `noncomputable` (`Classical.choice`) and `words_complete`
carries the computability statement (RE-completeness via primitive recursive
reductions). `(5, 4)` is proved to simulate its queue in `lean/` and joined to
the `(13, 2)` proof in `lean-upstream/`; its `uniformWitness` is
`noncomputable` for the same reason, and `Upstream.M5N4.words_complete`
carries the computability statement as for `(13, 2)`.

### Active antichain

- **`(13, 2)` — `U✓` (`haskallcurry/UTMs`, verified via upstream Lean + Mathlib in `lean-upstream/`):**
  `0RB1RA_0RE1RB_1RF1RC_0RJ0LC_1RH1RA_0RI0LG_0LH1LG_1LD1LG_---1LG_0RA1RK_0RJ1RL_0RC1RM_1RL0RJ`
  (25 instructions + halt, all 26 entries used; start state `G`). Runs a
  parity-based bit queue whose push appends `1 0 1` or `0 1 0 1` by the parity
  of zeros in the queue, halting on an empty-queue pop. `lean-upstream/`
  builds `haskallcurry/UTMs` at commit `07f5d3c` (287 modules, 52 s on an M5
  Max from Mathlib cache) and joins it entry-for-entry and step-for-step to
  `Utmost.TM 13 2` (`Upstream.M13N2.uniformWitness`,
  `Upstream.M13N2.words_complete`; [`universality/13x2.md`](../universality/13x2.md),
  [`lean-upstream/README.md`](../lean-upstream/README.md)).
- **`(8, 3)` — `U★` (found and proved here):**
  `0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH`
  (23 instructions + halt, all 24 entries used). `Utmost.M8N3.uniformWitness`
  (`lean/Universality/M8N3.lean`, [`universality/8x3.md`](../universality/8x3.md)).
  Reversed-register Grill Tag with inverted queue bits (`SpacedGrillWitness`,
  needing only power-of-two program weight on arbitrary words).
- **`(5, 4)` — `U★` (found and proved here, 2026-12-28):**
  `1LD1LA2LB3LA_1LA2LB1LA3LE_0LA1RC2RD3RC_1RD2RC1RD3RC_---3RC3RC3LE`
  (PQ54: 19 instructions + halt, all 20 entries used; start state `C` on the
  blank right of the register). Runs `haskallcurry`'s parity queue with each
  append fused to the delete after it, on an **integrate-then-difference
  register**: going left, `A`/`B` write running parities over the register;
  coming back, `C`/`D` write each cell XOR the one before, which restores it
  shifted one place. Each round trip rotates the program, the register's
  parity is the current command, and any cyclic program with an even number
  of deletes can be stored (no power-of-two length). `E` deletes (halting on
  an empty queue); the push's tokens are upstream's with every bit flipped.
  - `Utmost.M5N4.halts_iff` (`lean/Universality/M5N4.lean`, default build,
    `propext` + `Quot.sound`): from a turn of an even-weight cyclic program,
    the machine halts exactly when the program deletes from an empty queue.
  - `Upstream.M5N4.uniformWitness : UniformUTMWitness Utmost.M5N4.machine`
    (`lean-upstream/Upstream/M5N4.lean`): upstream's `(13, 2)` run group by
    group (`upstream_groups`) matched to the fused program (`groups_fused`),
    with an explicit layout whose groups are positive (`hw`, built as
    upstream's `realizable` builds one). `halts_input`: PQ54 halts on
    `encode P w` iff upstream's `(13, 2)` halts on `P.input w`, `encode`
    computable. Axioms `propext`, `Classical.choice`, `Quot.sound`.
  - `Upstream.M5N4.words_complete`: the words on which PQ54 halts (from `C`,
    head on the blank right of the word) are RE (`Upstream.halting_re`, RE
    membership of halting for every `Utmost.TM`, `Upstream/Halting.lean`),
    and every RE set reduces to them by a primitive recursive map, rebuilt
    from upstream's reduction with the explicit layout `hw`.
    `fixed_program_complete`: one fixed register, only the queue varies.
  - Checked end to end against upstream's own `(13, 2)` table on its tape
    encoding (`universality/scripts/lab54arch/e2e.py`; 550 random
    program/queue pairs over three seeds, halting on the same command in all
    138 that halt). Notes: [`universality/5x4-architectures.md`](../universality/5x4-architectures.md).
  - Dominates Neary & Woods's `(6, 4)` (bi-tag, 23 instructions, 2009; not
    formalized here).
- **`(4, 5)` — `U✓` (`haskallcurry/UTMs`, re-proved here in `lean/` without Mathlib):**
  `0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA`
  (19 instructions + halt, all 20 entries used — smallest table on the
  antichain; start state `A` on the blank left of the word).
  `Utmost.M4N5.uniformWitness` (`lean/Universality/M4N5.lean`,
  [`universality/4x5-machine.md`](../universality/4x5-machine.md)). Runs a
  gated bit queue (delete first, appends after) over a prefix-XOR register,
  joined to `WordQueueWitness.toUniform` (`Utmost/BitQueue.lean`,
  `Utmost/WordQueueUniversality.lean`).
- **`(3, 8)` — `U★` (found and proved here):**
  `0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB`
  (22 instructions + halt, 1 unreachable entry). `Utmost.M3N8.uniformWitness`
  (`lean/Universality/M3N8.lean`, [`universality/3x8.md`](../universality/3x8.md)).
  Spaced Grill Tag with power-of-two program weight (`SpacedGrillWitness`).
- **`(2, 13)` — `U✓` (`haskallcurry/UTMs`, re-proved here in `lean/` without Mathlib):**
  `cRBaLB3LA2RA6RA7RA8LA9LA7RA6RA1LAcLAbLA_1LA7RB2LA2RB2LB2RA4LB5LB7RB6RB---0RAbRB`
  (25 instructions + halt, all 26 entries used). `Utmost.M2N13.uniformWitness`
  (`lean/Universality/M2N13.lean`, [`universality/2x13.md`](../universality/2x13.md)).
  Grill Tag with blank serving as register symbol `q` (`GrillTagUTMWitness`).

### Dominated machines also Lean-verified in `lean/`

| Cell | Mark | Origin | Model & bridge | Lean module | Notes |
|---|---|---|---|---|---|
| `(14, 2)` | `U✓` | `haskallcurry/UTMs` (2026) | Bit queue (`WordQueueWitness`) | `Universality/M14N2.lean` | [`universality/14x2.md`](../universality/14x2.md) |
| `(5, 5)` | `U` | Neary & Woods (2009) | Bi-tag (`BiTagUTMWitness`) | `Universality/M5N5.lean` | Dominated by `(4, 5)` |
| `(3, 9)` | `U` | Kudlek & Rogozhin (2002) | 2-tag (`TwoTagUTMWitness`) | `Universality/M3N9.lean` | Dominated by `(3, 8)` |
| `(2, 14)` | `U✓` | ais523 (2023) | Grill Tag (`GrillTagUTMWitness`) | `Universality/M2N14.lean` | [`universality/2x14.md`](../universality/2x14.md) |
| `(2, 17)` | *(outside `[2,14]²`)* | Found & proved here | 2-tag (`TwoTagUTMWitness`) | `Universality/M2N17.lean` | [`universality/2x17.md`](../universality/2x17.md); smallest known 2-state 2-tag UTM |

## Collatz (`3x+1`) strata inside the gap

Every Collatz proof in `lean/Decidability/Collatz/` proves
`halts_iff_collatz : 1 ≤ n → (HaltsFrom machine qA (startTape n) ↔ ∃ k, iter collatz k n = 1)`
at `propext` and `Quot.sound` (default `lake build`).

- **Active halting exact `3x+1` antichain (`C✓`):** Madison's (`@madis_sins`)
  four unary machines, all proved in Lean here:
  - `(7, 2)`: `1LE0RB_1RF1RC_1LD0RC_0LE0RA_1LA1LB_0RZ1RG_1LC0RG` (`Collatz/M7N2.lean`, [`decidability/collatz-7x2.md`](../decidability/collatz-7x2.md)).
  - `(4, 3)`: `1LD0RB0RZ_2RC1RC0RB_2LA0RC1LC_1LA1LB1RB` (`Collatz/M4N3.lean`; unary `n − 2` blanks).
  - `(3, 4)`: `0RA0RB1LB1RC_3RC2RC1LA---_1LC2RC0LA0RZ` (`Collatz/M3N4.lean`; unary `n − 1` twos).
  - `(2, 7)`: `5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB` (`Collatz/M2N7.lean`; unary `n` ones).
  - Details for `(4, 3)`, `(3, 4)`, `(2, 7)`: [`decidability/collatz-unary.md`](../decidability/collatz-unary.md).
- **Dominated halting `3x+1` proofs in `lean/`:** Binary/ternary machines at
  `(5, 3)`, `(4, 4)`, `(3, 7)`, and `(2, 8)` (`Collatz/{Ternary,M5N3,M4N4,M3N7,M2N8}.lean`,
  [`decidability/collatz-small.md`](../decidability/collatz-small.md)).
- **Collatz-like antichain (`c`):** `(5, 2)`, `(3, 3)`, `(2, 4)` (Michel
  1993/2004/2014). Every open cell except `(4, 2)` dominates one of these.

## Open docket

### Track 1 — `(4, 2)` decidability (lone non-Collatz open cell)

55,958,553 orbits with a halting transition (82.1% reducible to `(3, 2)`).
Logs: [`decidability/targets/4x2-structure.md`](../decidability/targets/4x2-structure.md),
[`4x2-docket.md`](../decidability/targets/4x2-docket.md),
[`4x2-enumeration.md`](../decidability/targets/4x2-enumeration.md).

- **Decided in Lean except for listed holes**
  (`lean/Decidability/M4N2/Holes.lean`, `lake build M4N2Core M4N2Holes`,
  15,225 jobs, on `jobe`): `Decidability.M4N2.ByCore.decidedBy_of_holes`
  takes any decider that is right on the tables of
  `Generated.M4N2Core.holes` and gives one that is right for every `(4, 2)`
  machine, from every state and every finite tape. The emitted plan covers
  all 9,991,252 irreducible tables in 14,375 chunks (`gapFree`: no chunk is
  a gap; `holes_eq`: the listed holes are all there are), leaving **282**
  holes (`data/4x2-holes.tsv`). The
  build took about 101 CPU-hours on a shared `jobe` (the whole run about
  124 CPU-hours over 11 hours, one chunk at 35 GB), and its 75 GB of chunk
  oleans exist only there; a fold-in of new witnesses rebuilds the chunks
  they touch (the 83 of the run classes and short words: 466 chunks, about
  45 minutes, since `Extent.lean` had changed; the 75 of ExtentLex and the
  LP: 73 chunks, 13 minutes). The theorem, the decider and the generated root theorems rest
  on `propext` and `Quot.sound`. Notes and the rebuild recipe: §7–§8 of
  [`4x2-enumeration.md`](../decidability/targets/4x2-enumeration.md).
  `M4N2Class`, the class theorem, waits on no holes.
- **Reduced in Lean to ≤ 85,809 core orbits:**
  `Decidability.M4N2.decidedBy_of_core` (`lean/Decidability/M4N2/Core.lean`)
  reduces `(4, 2)` to `(3, 2)` plus strongly connected machines missed by 18
  Lean-proved routes (`one-sided`, `fenced`, `one-ink`, `pushdown`,
  `sustained-3`, `dead-halt-20`, `frontier`, `absorb`, `first-visit`,
  `one-turn`, `typed`, `carry`, `sweep`, 4 windows, wide `typed`).
- **Automated certificates + trail triage:** A 5 s Rust certificate search
  covers **79,973** of the 85,809 core orbits (leaving 5,836). The prototype `trail.py`
  margin-typing family settles 4,586 of those 5,836 (0 mismatches over
  600,000 starts), leaving **≤ 1,250** uncertified machines.
- **Hardest known machines:** All 34 hardest survey machines plus 4 free-loop
  machines are decided in Lean (`M4N2/Special.lean`, `SpecialLabelled.lean`,
  `M4N2Free.lean`, `M4N2FreeMore.lean`, `M4N2/Hard/`). Of 13 sample docket
  machines without plain certificates, 5 are decided in Lean
  (`M4N2/Docket/{CounterA,CounterB,Zigzag1,Zigzag6,Zigzag8}`), leaving
  **8 open** (5 stack-like zigzags, `CounterC.FrontierHalts`, 1 glider, 1
  bouncer covered by `trail.py`).
- **Zigzag 6 in Lean** (`M4N2/Docket/Zigzag6.lean`,
  [`4x2-zigzag6.md`](../decidability/targets/4x2-zigzag6.md)): visits to the
  left halt or come back by induction on length, the run walks right, and
  over blanks a kernel-checked 7-cell prefix abstraction of the visits (60
  keys) bounds the walk by four visits to a halt or the glider; `decider` on
  `propext`, `Quot.sound`.
- **Enumeration, ready for `(4, 2)`:** `lean/Utmost/Enumerate.lean`
  (`Enum.decided_of_covered`, on `propext` and `Quot.sound`) walks all
  9,991,252 irreducible `(4, 2)` orbits. Rows carry witnesses
  (`Decidability/M4N2/Witness.lean`: typed pairs, carry, sweep, rank, trail,
  walk, a theorem by code, or a certificate for another machine of the orbit
  checked at its image); the tool `lean/Enum.lean` files each core table with
  the cheapest certificate found over its 48-machine orbit, writes groups of
  chunks, and cuts heavy certificates into split modules (`utmost rank
  --split-out`). `(3, 2)` on these rows: `lake build M3N2Core` in 233 CPU-s
  (was 23 CPU-min). A `(4, 2)` slice of 1,344 tables with trail, walk, rank,
  filed and via rows checks in the kernel. `M4N2Class` states the class
  theorem from the emitted `Closed` module, which the tool writes only when no
  table is open. Calibrated estimate for the class build: **33–37 CPU-h**
  ([`4x2-enumeration.md`](../decidability/targets/4x2-enumeration.md) §5, §7).
  Still to produce: certificates for the core tables (the 5 s search's
  79,973 were not kept; a 30 s search over the core is ~28 CPU-h), the plan
  (~4 CPU-h), and the open tables below.
- **Trail family in Lean** (`lean/Utmost/Trail.lean`, `Utmost/Grow.lean`,
  [`4x2-trail.md`](../decidability/targets/4x2-trail.md)): `Trail.decided`
  decides any machine whose trail certificate passes its checks; the blank
  half's visits end by Typed's check 2 or by a growth check (growth bounds,
  strata of visits that call only lower strata, and a potential inside a
  stratum), the wall half by induction on length. All **4,119** machines of
  `data/4x2-trail-pass.tsv` (3,487 by Typed's check, 632 by growth) pass in
  the kernel: `lake build TrailBatch` (emitted, 83 parts, ~18 CPU-min).
- **Walk family in Lean** (`lean/Utmost/Walk.lean`,
  [`4x2-walk.md`](../decidability/targets/4x2-walk.md)): zigzag 6's
  argument as finite checks. Visits to one side end (by induction on length
  over a finite set of tails), the run walks to the other side, and over
  blanks a prefix abstraction of the visits reaches a halt, an escape or a
  glider. A sub-visit returns only in states the least-fixpoint table allows
  (`Walk.procOK`), and translated cyclers count as escapes (`Cert.tcs`).
  `Walk.decided` takes certificates from `walkcert.py`; the decider rests on
  `propext`, `Quot.sound`. **1,435** machines pass in the kernel: the 969 of
  `4x2-walk-pass.tsv` and 466 of `4x2-walkref-pass.tsv` taken from the 2,016
  the trail and the first walk left (`lake build WalkBatch`, emitted, 13.8
  CPU-min), with eight samples in the default build
  (`Decidability.WalkSamples`).
- **Ranked walk** (`lean/Utmost/WalkW.lean`,
  [`4x2-walk-precision.md`](../decidability/targets/4x2-walk-precision.md)):
  the walk over blanks may cycle outside the glider when every cycle loses
  1s below the prefix; each table outcome carries a bound on how much its
  visit changes that count. `WalkW.decided` rests on `propext`, `Quot.sound`.
  **60** machines (`data/4x2-walkw-pass.tsv`, `lake build WalkWBatch`,
  emitted, 6.6 CPU-min), and **25** more by the plain walk at K = 13 or 15
  (`data/4x2-walkK-pass.tsv`, in `WalkBatch`), and **5** by the plain walk
  with up to 1,000 tails (`data/4x2-walkV-pass.tsv`, `walkcert.py` columns
  6–7).
- **Extent family** (`lean/Utmost/Extent.lean`,
  [`4x2-extent.md`](../decidability/targets/4x2-extent.md)): visits on
  tails (classes from a reverse automaton, learnt from sampled visits or
  k-testable) end by induction on strata and then on extent times a bound
  plus a potential; visits on other words by the cells before the longest
  tail suffix, which no visit adds to. `Extent.decided` rests on `propext`,
  `Quot.sound`. A second round added weights: cells counted by symbol and
  the class of the word beneath, with a ranked walk on that weight (as in
  `WalkW`) and a visit measure ordered by stratum, then the word's weight,
  then extent (`Cert.wv`). **719** machines (`data/4x2-extent-pass.tsv`,
  `lake build ExtentBatch`, emitted, 67 parts, 32 GB peak in one part),
  84 of them in holes of the class run (`data/4x2-extent-holes.tsv`);
  samples in the default build (`Decidability.ExtentSamples`).
- **Left after trail, walk, ranked walk and extent:** **629** of the 5,836
  uncertified core orbits, 11 of them decided by hand proofs, so **618
  open** (`data/4x2-core-open.tsv`: 325 where the walk's prefix abstraction
  fails, 225 with more than 64 tails, 68 other). The 30 s rank search of the
  class run takes more: its fourth emission leaves **445** holes
  (`data/4x2-holes.tsv`), 439 of them in `4x2-core-open.tsv`, and the five
  `walkV` machines take that to 440 (folded in), and the 36 of `ExtentRun`
  and the 53 of extent rows 720–772 below (6 machines in both) to **357**
  (folded in). What the rest need, by the extent lane's
  reads: value-based measures (counter-like visits, call cycles with no
  descent, unbounded growth inside a stratum), and for the walk side the
  extent family's visits joined to the walk's glider.
- **Where the holes stand** ([`4x2-blocks.md`](../decidability/targets/4x2-blocks.md)):
  the walk's tails exist only to prove that visits on the blank tail end,
  and with them left free **212** holes pass the walk and its check A (217
  sides: 207 at K = 7, 8 at K = 9, 2 by the ranked walk). For those the one
  missing claim is that a visit on a tail ends. No finite tail list gets
  there: 260 sides pass 20,000 tails, and tails written with `^k` runs still
  take 109–722 shapes in the first 1,000. The cell processes have two or
  more sub-visits each, so induction on length alone fails; what's wanted is
  a tail language given by an automaton that visits map into itself, with a
  constructive proof that they end. 248 holes have a side where only A fails,
  157 in both groups, 303 of the 445 between them; there the K-cell prefix
  merges words that behave differently (on run parity, for one), and no
  measure over that abstraction descends, so a finer one (run lengths modulo
  their period, at least) comes first. The holes don't cluster: of 306
  one-entry groups, 232 are single machines.
- **Run classes** (`docket4x2/runcert.py`,
  [`4x2-refine.md`](../decidability/targets/4x2-refine.md)): on the
  A-only sides the cycles are mostly real. A periodic run on top of the
  left word grows by eating the word below, a bounded chunk a round (on
  `---0LB_0LC0RC_1RD1LD_1RB1LA` R each step turns one `101` into a `1001`), so
  no partition alone passes A; a partition and a falling measure do. A run
  class strips copies of a block off the top and keeps a window of the next
  2–3 cells, as a reverse DFA for the extent family, and a cell weighs 1 if
  it breaks the block's period, so the run weighs nothing. **36** holes
  pass (`data/4x2-run-pass.tsv`, `lake build ExtentRunBatch`, 11 parts, a
  few CPU-minutes; every `_decided` theorem rests on `propext`,
  `Quot.sound`), with no new Lean: `Extent.decided` takes the classes as
  they are. About 165 of the rest fail because the table's weight bounds
  diverge: down a run the bound inference recurses through the same keys and
  takes, at each level, the largest gain over outcomes no single word gives
  together (sampled real steps do rank). Changing the classes cannot fix
  that (an adjustment by a function of the classes cancels around a cycle);
  the inference can, with bounds per pair of sub-visit outcomes or a gain
  per stage of the run. 7 more pass A once V' is skipped, where a real tail
  visit never comes back (a cycler drifting left on `[1]`), and want exact
  tail words simulated as the blank word is.
- **Short words simulated, and the tail-free sides**
  ([`4x2-sweeps.md`](../decidability/targets/4x2-sweeps.md)): `Cert.sim` in
  `Extent.lean` makes a key whose tail is one exact word of extent at most
  `sim` a base case, its visit simulated as the blank word's is (translated
  cyclers into `tcs`), so a cycler drifting off a word like `1` needs no
  measure. Visits on the tail-free sides are mostly not single sweeps:
  sweepers (one turn), counters (visits read a few cells; the tail grows by
  carries) and rounds (bouncers whose number of rounds is a count on top of
  the word, each round turning it into a longer word below). With wider DFA
  candidates, `sim`, weights first and run classes from the tails' top runs,
  **53** holes pass (extent rows 720–772, `ExtentBatch` at 772 rows, 95
  parts, 38 CPU-min; `Extent.decided` on `propext`, `Quot.sound`), one a
  rounds machine (`---0LB_0LC1LB_0RD1LA_1RC0LD` L, block `011` at K = 3).
  133 tail-free machines stay open, 104 of their sides failing only on a
  sub-visit after unbounded growth: the rounds. Open directions: weights
  from an automaton over the whole tail language, or a measure on the
  rounds left. 7 sides have visits that never end (real bouncers) and need
  a proof that their tails stay outside what visits produce.
- **A second stratum for the rounds** (`lean/Utmost/ExtentLex.lean`,
  `docket4x2/lexcert.py`, [`4x2-rounds.md`](../decidability/targets/4x2-rounds.md)):
  the extent measure with a second stratification after the weight. A
  sub-visit that keeps the weight may go to a lower second stratum (the
  strongly connected parts of the weight-keeping edges), and an edge with
  unbounded growth has to leave its part. With classes from a 3-class
  automaton (blank, next cell 0, next cell 1), alone or times a learnt or
  k-testable one, and 0/1 weights on cell pairs, **25** holes pass
  (`data/4x2-lex-pass.tsv`, `lake build ExtentLexBatch`, 6 parts, 105
  CPU-s; every `_decided` theorem and `ExtentLex.decided` on `propext`,
  `Quot.sound`), 18 of which need the second stratum (folded in,
  `data/4x2-lex-proved.tsv`). Why rounds resist: a round count is not a
  sum of per-cell weights (a top run of 1s depends on the cells above), a
  sweep rewrites a body the table knows only by class, and the count must
  fall on every cycle through the growth edge. On most of the other 111
  tail-free sides the real growth before a later sub-visit is at most 3 on
  300 tails, so the table's precision, not the measure, is what's short;
  about a third are real counters; 3 have visits that never end. Next: a
  top-run component (the run's length as an outer induction, extent
  inside).
- **Weights by a linear program** (`docket4x2/lpcert.py`,
  [`4x2-bounds.md`](../decidability/targets/4x2-bounds.md)): on the A-only
  sides the divergent bounds were real, not the inference's
  (`---0LB_0LC1LB_0RD1LA_1RC0LD` R from C on `0 (00111)^k 01` changes the
  window weight by `k − 3`), so the weights were wrong. With the classes
  fixed, the bound system and the ranked walk's potentials are linear in
  the weights, and an integer LP finds weights or shows there are none.
  Candidate classes: run classes, periods from real walks, runs counted mod
  2–6 (some nodes mix words that glide forever with words that end, as on
  `---1LB_1RC0LB_1RD0LA_1RB0RC` R from B on `0^k 1`, gliding iff 3 | k),
  exact tails with `sim`, learnt classes. **59** holes pass as plain extent
  certificates (`data/4x2-lp-pass.tsv`, `lake build ExtentLPBatch`, 22
  parts, 619 CPU-s; all 59 `_decided` on `propext`, `Quot.sound`), 9 of
  them also ExtentLex's; with those 25, **282** holes (folded in,
  `data/4x2-lp-proved.tsv`). Left in this group: about 60 bouncers and
  counters where one walk step converts a whole run and the walk loses
  only across a round (a shift-rule family, `C: 0^k (01)^j X` to
  `C: 0^(k+3j) X` as one macro step, looks next; first case
  `---0LB_1RC1LA_1RD0LC_1RB1LC` R), about 40 with hidden gliders, about 25
  failing V' on the plain run class.
- **The rank search restored, and refined closed sets**
  ([`4x2-neither.md`](../decidability/targets/4x2-neither.md)): the speed-up
  of 2026-12-25 (3f19bf2) had weakened `utmost rank`. Its SAT solver needed
  about 5 times the conflicts on a 3x3 level, and its level search lost a
  rank on a later closed set, so the class run's searches missed ranks the
  earlier search finds. `src/sat.rs` and the level search of `src/rank.rs`
  are back as before it (9ab8a9f), matching that search conflict for
  conflict, with a test on two such counters. `utmost rank --refine PATTERN`
  refines a closed set's side automata by a pattern's (so a closed set with
  1x1 sides can rank a bouncer), `--closed PATTERN` gives the closed set
  directly, and `docket4x2/ctl.py` builds closed sets from a machine's runs,
  with exponents grouped by residue. **34** holes pass, 30 of them in group
  N (`data/4x2-refine-certs.txt`, `4x2-refine-proved.tsv`, `lake build
  RefineBatch`; all 34 on `propext`, `Quot.sound`): 20 from the restored
  search, 9 from refined learnt closed sets, 5 from closed sets built from
  runs. Of the 112 N machines left, the bouncers stop for want of a level
  (no budget helps), the machines that halt from everywhere want side
  states that count between two markers, and the translated cyclers want
  closed sets with free far ends. Every counter seen is a binary counter.
- **Counted runs times exact tails** ([`4x2-macro.md`](../decidability/targets/4x2-macro.md)):
  **21** holes of groups A and AT pass as extent certificates whose classes
  count a run mod 2 to 6, alone, times exact tails, or in chains
  (`data/4x2-mac-pass.tsv`, `lake build ExtentMacBatch`; all 21 on
  `propext`, `Quot.sound`), one also in the refine batch, so with those 34,
  **228** once folded in. Walk lengths by word length
  (`docket4x2/walkgrowth.py`, `data/4x2-mac-growth.tsv`): 12 of the other
  96 grow superlinearly, up to about `2^n`, which no extent certificate can
  bound (its walks are linear in the word); the 84 bounded or linear sides
  lose precision where a visit goes below the prefix. Closest to a Hydra:
  `---0LB_1RC1LA_1RD0LC_1RB1LC` R, whose round map is `k -> 3k/2 + 2` on
  `k = 4 mod 6` with exits on the other residues, applied at most once from
  blank, so with input under the run the rounds are bounded by the input.
- **The tail language as classes** ([`4x2-toprun.md`](../decidability/targets/4x2-toprun.md)):
  on many T and AT sides the words a visit can leave form a small regular
  language (4 to 24 classes), and with it as the classes plain `Extent`
  passes, usually at K = 5 with `sim` 3 (the tails of
  `---1LB_1RC1LD_1RD0RC_1LB0LA` R are runs of 1s fixed mod 4: 8 classes).
  **13** holes (`docket4x2/tailcert.py`, `data/4x2-tail-pass.tsv`, `lake
  build ExtentTailBatch`) and **4** with classes learnt from how visits grow
  (`growcert.py`, `ExtentGrowBatch`), all 17 on `propext`, `Quot.sound`, 2
  also in the batches above: **213** once folded in. Of the 64 T and AT
  machines left (`data/4x2-toprun-open.tsv`): 4 have visits that push a
  growing word ahead for ever (a nested-repeat decider would take them), 2
  bounce on short tails, 17 have no regular tail language up to 14 states,
  and 41 have one and are real counters, wanting extent then the top run's
  length, or the word's value from the far end, as a measure.
- **Visits that never come back** ([`4x2-precision.md`](../decidability/targets/4x2-precision.md)):
  `Utmost/ExtentEsc.lean` lets an extent certificate list table keys with
  no outcomes. The table covers every visit that halts or comes back, by
  induction on its length, so a word with a listed key never halts or
  comes back, and the decider stops at the start of its visit as at an
  escape (the T lane's nested repeat, in general form). **17** holes pass
  (`docket4x2/esccert.py`, `data/4x2-escape-pass.tsv`, `lake build
  ExtentEscBatch`; all 17 on `propext`, `Quot.sound`), 10 of them A
  machines on their other side and 4 N machines needing no listed key at
  K = 3, which `tailcert` never tries. With three more ranked by the
  restored search on jobe (certificates to land at the next fold-in),
  **193** once folded in (`data/4x2-holes-left.tsv`: N 104, AT 44, A 34,
  T 11). Every side of those tried on jobe fails, most often on a walk over
  blanks (157 sides), a sub-visit after unbounded growth (86), a cycle in
  the visit cell graph (74), or a visit on a tail that leaves a word not
  in it (55).
- **Halting from everywhere and translated cyclers** ([`4x2-everywhere.md`](../decidability/targets/4x2-everywhere.md)):
  of the 56 N machines that aren't bouncers, **26** pass
  (`docket4x2/evsweep.py`, `data/4x2-everywhere-proved.tsv`, `lake build
  EverywhereBatch`; all 26 on `propext`, `Quot.sound`). 22 rank over side
  automata told the nearest cell or two, or over closed sets built from
  the machine's own translated cyclers (`evtc.py`); 4 pass as tail-language
  extent certificates, one at K = 13 (148 s and about 23 GB alone). The 4
  also pass in the escape batch, so **171** once folded in (N 82, AT 44,
  A 34, T 11). The 30 left of the slice bounce before their cycler or
  move a defect through an alternating stretch; the rank they want is the
  defect's position times 2 plus a phase, then the distance to the turn,
  where the defect is consumed and re-made a step later, so no linear form
  over fixed features stays monotone entry by entry.
- **Bouncers through windows** ([`4x2-bouncers.md`](../decidability/targets/4x2-bouncers.md)):
  refining the rank's side automata to see one to three cells beside the
  head (`utmost rank --refine 'A:.*1[0]1.*'` and two- and three-cell
  windows) closes **49** holes (`docket4x2/bsweep.py`,
  `data/4x2-sweep-proved.tsv`, `lake build SweepBatch`, 357 jobs, about 2.5
  min; all 49 on `propext`, `Quot.sound`), N 45, A 3, AT 1, 33 of them new:
  **138** once folded in (N 52, AT 43, A 32, T 11). `utmost rank --sweep`
  asks levels to fall only at turns and steps onto the frontier and closes
  the list with a fixed frontier level, so it needs no new Lean; it found 5
  the ordinary search with the same window misses. Of the 52 N left, 20 end
  only in translated cyclers, 16 bounce into one, 8 are clean bouncers, 6
  halt from everywhere, 2 count. A clean bouncer such as
  `0LB---_0LC0RD_1LD1LB_1RB1LA` rewrites a long stretch of garbage into its
  own block out of phase and a later bounce realigns it; what falls is a
  count of defects with an out-of-phase run counted once, which wants an
  automaton that guesses where the clean run ends (Yokoyama's 20 hardest
  reversible cases needed nondeterministic automata for the same move).
- **Counters by their digits** ([`4x2-counters.md`](../decidability/targets/4x2-counters.md)):
  a rank whose side automata are refined by a pattern that spells a binary
  counter's digits (`utmost rank --refine 'A:(.1)*[.].*'`,
  `'A:(11|0)*[.].*'`) closes the N counters `0LA1RB_1RC0RA_0LD---_1RA1LD`
  and `0LB---_0LC0RD_1RD1LC_1LA1RB` (`docket4x2/cntrank.py`,
  `data/4x2-counter-proved.tsv`, `lake build CounterBatch`; `propext`,
  `Quot.sound`): **136** once folded in (N 50, AT 43, A 32, T 11). The 37
  category-d T/AT sides left are not counters (visit times are linear on
  every side; what blocks them is how closely the classes track growth),
  and the 12 fast A/AT walks are nested counters over arbitrary input. The
  two N counters left, `---1LB_0LC0RA_0RD1LA_1LC1RD` and
  `---1LB_1LC0RA_0RD0LA_1LA1RD`, resist about 150 digit patterns, but
  every sampled run stays within 4 cells left and 2 right of its input, so
  a potential that never rises and bounds the tape (Yokoyama's shape),
  then a finite simulation, is the proof to try.
- **Bigger tail languages** ([`4x2-tails.md`](../decidability/targets/4x2-tails.md)):
  on three category-c sides the tail language is regular but has 42
  Nerode classes, past the 14 the T lane's learner reached; computed
  exactly (a C closure to 34–50 cells) and used as `Extent`'s classes it
  passes (`docket4x2/tailccert.py`, `data/4x2-tailc-proved.tsv`, `lake
  build ExtentTailCBatch`, 10 GB; `propext`, `Quot.sound`), 2 new:
  **134** once folded in (N 50, AT 41, A 32, T 11). Of category c, 2 sides
  have regular, visit-closed tails that `Extent`'s table still can't keep
  closed (it checks a second sub-visit on every word of the abstract key,
  not the words the first leaves), and 7 show no regular language to 46
  cells (budget-type: the top length bounded by a count of blocks deeper
  down), which fits a one-counter language. Asking calls only not to raise
  the measure, with a stop at a nested repeat of (state, word), passes
  `---0LB_1LC0LC_1LA0RD_1RD1RC` R and `1LB---_0LC0LA_1LA0RD_1RC0RC` R (sound
  by hand: an infinite chain of non-rising calls repeats a (state, word));
  not yet a Lean family. On category d the tail languages are tiny (3 to 5
  classes) and 35 of 37 fail on a sub-visit after unbounded growth.
- **A bound on space** ([`4x2-span.md`](../decidability/targets/4x2-span.md)):
  `lean/Utmost/Span.lean` decides by a potential that never rises (side
  automata from the far end, cell weights at least 1, a number per class),
  so the tape stays shorter than the start value and a finite run decides
  (Yokoyama's shape without his ghost automata). The LP over class
  transitions finds one for the two period-3 counters
  `---1LB_0LC0RA_0RD1LA_1LC1RD` and `---1LB_1LC0RA_0RD0LA_1LA1RD`, with the
  last cell and the run of 1s mod 3 as automata (`docket4x2/spancert.py`,
  `data/4x2-span-proved.tsv`, `lake build SpanBatch`; `propext`,
  `Quot.sound`): **132** once folded in (N 48, AT 41, A 32, T 11). Their
  span is not constant (the left grows by `L/2 + 2`), so `Margin` can't
  take them. Over every word of 4 to 10 cells, 126 of the 136 holes then
  open escape 200+ cells past the input, 2 grow or bounce, 2 halt in
  superlinear space, and 4 halt in linear space but have no potential over
  about 25 automaton shapes (`data/4x2-span-survey.tsv`), so the family
  reaches little further.
- **Category d** ([`4x2-catd.md`](../decidability/targets/4x2-catd.md)):
  no closures. The tail DFAs are exact (closure to 18 cells) on 35 of the
  37 sides, so the classes are right; what fails is the bound on growth.
  On `1LA0LB_0LC---_0RA1RD_0RD0RC` R growth is unbounded and a later
  sub-visit can be on a word as long as its parent's (what falls is the
  content, not the length). On 17 sides real growth before a later
  sub-visit is at most 2, but a cycle of keys pumps the table's bound, and
  no bound stored per key (caps, budgets of either sign, additive weights,
  an LP over them) carries the link between the first sub-visit's effect
  and the second's. Crossing sequences grow on 33 of 34, which rules out a
  measure-free route. What would take them: keys that remember what a
  growing first visit left, or an induction on word length whose
  hypothesis includes the growth bound.
- **Frame patterns** ([`4x2-defects.md`](../decidability/targets/4x2-defects.md)):
  rank refinements that tell a side automaton whether the last two zeros
  (or ones) on that side are aligned mod 3 or mod 2 (`Z3L`
  `A:.*011(111)*01*[0].*` and its mirror, `B3` `A:(.*0)?1(...)*[0]` +
  `A:[0](...)*1`, `O3`, `B2`/`Z2`), several per `--sweep` try
  (`docket4x2/dfsweep.py`), rank 20 machines (`data/4x2-defect-proved.tsv`,
  `lake build DefectBatch`, 156 jobs, 2.9 GB; `propext`, `Quot.sound`), 17
  new: **115** once folded in (N 43, AT 41, A 20, T 11). No new Rust or
  Lean: lexicographic levels already let a lower level reset while a higher
  one falls, and the solver finds doubling levels itself; what the machines
  lacked was side information. The period-3 counters are exact binary
  counters on a period-3 frame. Two of the 20 are the holes four entries
  from the BBB(4) Collatz machine, so neither is a Collatz-like round map.
  The class-run form (`--certs F --no-search`) counts 18 of the 20: it
  visits only the lexicographically least table of each orbit, and
  `1LB---_0RC1LD_0LA1RB_1LC0RC` and `1LB---_1LC1RD_1LA0RC_0LC0RB` (the Lean
  walk's representatives, as `4x2-holes.tsv` lists them) are not the least
  (`0LB1RC_0RD1LA_1RB0LB_1RA---`, `0LB0RC_1LD0RB_1LB1RA_1LC---`), so their
  certificates are never looked up. `enum emit` files a certificate for any
  machine of the orbit, so the Lean fold-in sees all 20 ([`4x2-movers.md`](../decidability/targets/4x2-movers.md) §3). Open closest to a rank:
  the period-2 defect movers, among them `---1LB_1RC0LD_1LD0RB_0LA0LC`, a run
  sweeper in coordinates XORed with position parity whose 15-step glider
  defeats every monotone count of run boundaries.
- **Run residues** ([`4x2-walks.md`](../decidability/targets/4x2-walks.md) §4–8):
  the A-side bouncers' fate depends on `(a + 3j) mod 6`, so a `--refine`
  pattern that reads the run next to the head mod 6 and the blocks after it
  mod 2 (`A:.*[0](000000)*(1010)*1.*`, or `(100100)*` for the `(100)`
  bouncers; `docket4x2/walkpat.py` reads each side's commonest shape
  `X^a B^j Z` from its walks) ranks 12 machines, 8 also in DefectBatch:
  `WalkABatch`, 4 new (`data/4x2-walka-proved.tsv`; `propext`,
  `Quot.sound`): **111** once folded in. A frontier-walk prototype (a ghost
  frontier and a lexicographic rank) passes none of 78 sides. Open: counters
  under a prefix (`---1LB_1LA0LC_1LA0RD_1RC1RD` L writes `(101)^k` over a
  region that counts), AT sides dominated by gliders, and bounded walks
  whose set of words that take a step isn't regular.
- **Bouncers and guesses** ([`4x2-guess.md`](../decidability/targets/4x2-guess.md)):
  no closures. The rank format already carries a nondeterministic guess
  (an ℕ-weighted side automaton is a sum over runs, and a rank against a
  cone of guesses is an ordinary level of higher dimension in another
  basis), so what limits it is the search and classes that lump different
  tapes. On the clean bouncer `0LB---_0LC0RD_1LD1LB_1RB1LA` the count of
  walls (adjacent equal cells) plus a local potential never rises, which
  the LP finds as a first level strict on 1,432 of 3,166 transitions; a
  second level for how far each wall still has to travel is missing. The
  near misses (14 to 42 transitions left) fail on lumped classes, not on
  missing levels. New diagnostics: `UTMOST_RANK_PARTIAL=FILE` writes the
  closed set and the levels found when there is no full rank, and
  `UTMOST_RANK_SIDES=FILE` refines the closed set by given side automata
  (`docket4x2/gsides.py`; `docket4x2/lplevels.py` is the LP level finder).
- **Growth by induction** ([`4x2-growth-induction.md`](../decidability/targets/4x2-growth-induction.md)):
  dead. An induction on word length with a per-key growth hypothesis proves
  only what `Extent`'s table does: a later sub-visit after growth is on a
  word at least as long as its parent's, so its bound has to come from a
  per-key table closed under `keyOK`, whose least fixpoint is extcert's.
  Replacing the table by each key's true growth still overshoots in one
  cell process (`B:10|1` at 4 on `0LA0LB_1RB0RC_0RD---_1LA1RA` R, real
  growth at most 2): two growths that never happen together are added.
  On 11 of the 17 low-growth category-d sides the growth climbs with word
  length (to 8 by 25 cells), and on 7 no extent-type measure fits the real
  visits at any K, so they need a measure on content; 10 fit, where a table
  that knows the first sub-visit's output could still work. Both sides read
  by hand are counters (one in the binary numbers with no `00`).
- **Nested repeats** ([`4x2-repeat.md`](../decidability/targets/4x2-repeat.md)):
  `lean/Utmost/ExtentRep.lean` lets a call only not raise the measure and
  stops at a nested repeat of (state, word), which never returns; it takes
  `---0LB_1LC0LC_1LA0RD_1RD1RC` R and `1LB---_0LC0LA_1LA0RD_1RC0RC` R
  (`docket4x2/repcert.py`, `data/4x2-rep-proved.tsv`, `lake build
  ExtentRepBatch`; `propext`, `Quot.sound`): **109** once folded in (N 43,
  AT 40, A 15, T 11). Rerun over the 111 on both sides, it passes nothing
  else, so the strictness was never what blocked another side. A table
  that follows the first sub-visit's output can't be had by keying on its
  outcome (that is more exact cells, K by another name), and a Nerode table
  of visit behaviour never closes to 22 cells; what it needs is a
  two-segment abstract word (a class for the region the first visit
  touched, a cut, the class of the untouched deep part), a new family whose
  targets are the ten category-d sides whose real visits fit a measure.
- **The six that always halt** ([`4x2-halters.md`](../decidability/targets/4x2-halters.md)):
  on all six, exempting the configurations at one or both ends of the tape
  (the head on a blank beyond the support) lets a rank through at once, so
  only the steps that lengthen the tape block it. On
  `---1LB_1RC0LD_1LD0RB_0LA0LC` the exempt set `C:[0].*` halts in two
  steps whatever the right half holds, so the rank closes it
  (`Decidability/M4N2/Halters/H3.lean`, `lake build HaltersBatch`;
  `propext`, `Quot.sound`): **108** once folded in (N 42, AT 40, A 15, T
  11). On the other five the exempt set is visited unboundedly (on two,
  exponentially often: `---0LB_1LC1RB_0LD1RD_1LA0RB`, a binary counter, runs
  170.6M steps from a start of span 63, and `---1LB_1LA0LC_1LA0RD_1RC1RD`), except `0LB---_1LC1LB_1RD0RD_1LA1RC`, whose
  frontier visits look bounded by 10 a side but escape every fixed window
  of the ends up to 5/5 cells; each needs a hand argument about what the run
  does between frontier visits. No input of any shape ran forever.
- **Defect movers** ([`4x2-movers.md`](../decidability/targets/4x2-movers.md)):
  no closures. The frontier exemption lets a rank through on the three
  movers left (`---0LB_1RC1LD_1LA0RB_1RC1LC`, `0LA1LB_1RC1LA_1RD0RB_1LB---`,
  `0LA1LB_1RC1LA_1RD0RB_1RA---`), but their exempt configurations neither
  halt soon nor are visited boundedly (visits grow with the start, about one
  per isolated 1), so each is decided only given that its frontier is
  visited finitely often. What looks right is a count of defects moving
  right through the regular part `(1110)*110` or `(011)*` and absorbed at
  the right end. With the halters lane's five, that makes eight holes whose
  rank is blocked only at the frontier.
- **A sides, round two** ([`4x2-aside2.md`](../decidability/targets/4x2-aside2.md)):
  no closures, but the obstacle is located. Over each machine's evtc closed
  set, with a frontier exempt (`--exempt 'ABCD:.*[0]'`, `'ABCD:[0].*'` or
  both, `--sweep`, 20 s), 43 of the 55 A/AT holes rank: 25 with the right
  frontier, 17 more with the left, and one only with both. So on 43
  machines tiny automata rank everything between two frontier visits
  (`---0LB_1LB0LC_1LA0RD_1RD1RC`: 5 levels over 5 × 5 side states, 0.7 s),
  and what is missing is the hypothesis `hE` of
  `machineDecidedBy_of_rank_exempt` alone, that the frontier is visited
  finitely often (per machine: `4x2-aside-exempt.tsv`). On most of them
  visits grow with the start, as a counter's; on six they stay small (2 to 8
  up to 64 cells). A Descent count over the closed set times end windows
  has bad cycles on every machine up to 9.4M classes (a window state stands
  for two tapes, and stepping back out of it writes a 1 the machine never
  wrote), and learned visit counts never close. On kind 2 (gliders) the
  round map is exact and the open step is a regular set of processed words
  that extension rounds land in (§5).
- **Content measures** ([`4x2-content.md`](../decidability/targets/4x2-content.md)):
  no closures on the seven T-side counters. Each counts in a numeration
  (six in binary with no `00`, one in two-cell digits), and its other
  visits are compositions of the successor with the visits themselves; on
  M1 `---1LB_1RC0LB_0RB0LD_1LA0LD` the recursion nests, `D(φ(D(D v)))`
  in the shape of McCarthy's 91, with outputs up to about 4.26v. No digit
  pattern gives a rank (219 tries). D's value with its near-end run of 1s
  stripped falls on all 13,070 call edges up to 16 cells and misses 22 at
  23. The outcomes of the non-successor visits are not regular, and their
  visit times are not weighted-automaton functions (Hankel ranks grow), so
  what is left is a hand proof of the recursion per machine, as for
  `CounterC`. Nothing Collatz-like: no residue branching.
- **H4 and H1 by rounds** ([`4x2-halter-rounds.md`](../decidability/targets/4x2-halter-rounds.md)):
  neither closed; both need a hand macro proof. H4
  `0LB---_1LC1LB_1RD0RD_1LA1RC` with its right part empty is a word system
  on δ, the XOR of neighbouring cells of the reversed left part: with `c`
  the number of leading 0s of δ, `c` even is a step Z that raises the block
  `j` by one, `c` odd and `j` even a step S that visits the right end and
  resets `j`, and `c` odd with `j` odd the halt. After a sweep with block at
  least 16 the next two phases have 5 and 12 Z's whatever follows, so the
  run halts; exhaustive starts up to 20 cells make at most 10 right and 8
  left visits, and the right-visit count is not regular. H1
  `---0LB_1LC1LB_1RD0RA_1LB0RC` bounces in pairs 9 steps apart, each eating
  junk and leaving a processed part of period 9 for that junk (other junk,
  other periods). Descent over windows or the bounce lane's stretch
  automata, and `--refine` by the processed language, all leave a cycle or
  40 to 55 transitions.
- **Bouncers by stretches** ([`4x2-bounce.md`](../decidability/targets/4x2-bounce.md)):
  four closed, `1LB---_1RC0LB_1LD0RB_0LA0LC` (a clean `(10)^k` bouncer),
  `---0LB_1LC1RD_1RD0LA_1RB0RB`, `0LB---_0RC1LC_1RD0LA_1LC0RB` and
  `---0LB_1RC1LC_1RD0LA_1LC0RB`, by ordinary sweep ranks over side automata
  that read each half-tape in alternating stretches (the last cell, the
  stretch's length exact to 3 then its parity, and whether a wall of two
  equal neighbours lies further out), fed through `UTMOST_RANK_SIDES`
  (`bdom.py`; `lake build BounceBatch`, 56 jobs, 230 s on the Mac; `propext`,
  `Quot.sound`): **104** once folded in (N 38, AT 40, A 15, T 11). The main
  example `0LB---_0LC0RD_1LD1LB_1RB1LA` reads as domains of `1010…`: the
  right sweep flips each domain it crosses and tunnels through odd ones, the
  left sweep only reads, and one left-end turn makes two new walls (148 of
  about 13,000 events), so a walls measure has to tolerate them; it is open.
- **Two segments** ([`4x2-twoseg.md`](../decidability/targets/4x2-twoseg.md)):
  a two-segment table (touched region, untouched part) is Extent over a DFA
  refining every product of the two, so it needs no new family, only
  possibly large classes. None of the ten target sides closes: the growth
  congruence keeps adding Nerode rows, and the one candidate for bounded
  crossing sequences (Hennie's condition) has crossings 2, 3, 5, 6 on
  `1110 (111110)^k 11111101`, so that was a horizon effect. A sweep of both
  sides of every hole took `1LA1LB_1RC0RC_1LD0RB_0LA---` (N) on its right
  side, with run classes that see the parity of the near run (`segcert.py`;
  `lake build ExtentSegBatch`, 21 jobs; `propext`, `Quot.sound`): **103** once
  folded in (N 37, AT 40, A 15, T 11). Open: an induction on content rather
  than extent, which fits the counter behaviour of the clean sides.
- **H4 always halts** ([`4x2-h4.md`](../decidability/targets/4x2-h4.md)):
  `0LB---_1LC1LB_1RD0RD_1LA1RC` halts from every configuration, by hand and
  in Lean with no rank (`Decidability/M4N2/Halters/H4.lean`, decider
  `fun _ _ => true`, in `HaltersBatch`; `propext`, `Quot.sound`): every
  phase of the word system of the rounds lane ends, the ladder is exact
  (checked by prefix simulation: an S-form `a` goes to `a' > a` for
  `a < 8`), a block `(10)^8` forces a halt, and the phase before the first
  right visit ends by induction on the length of the right part. **102**
  once folded in (N 36, AT 40, A 15, T 11).
- **Nested counters** ([`4x2-nested.md`](../decidability/targets/4x2-nested.md)):
  no termination argument yet for M1 `---1LB_1RC0LB_0RB0LD_1LA0LD`. Its
  left visits are exact arithmetic on the tail read as a number (B the
  successor on words with no `00`, `D(2x) = K(Ax)`, `A(2x+1) = K(Bx)`,
  checked below `2^13`), and on run lists the one nested case is
  `F[a,s] = inc₁ F inc₁ F[a−2,s]`. A visit ends iff its tree is finite;
  growth per visit reaches 5 cells by 36 cells, so no length-plus-constant
  measure works, and any measure that never rises under B is eventually
  constant on B's orbit, so far-end potentials have positive cycles for
  every window to 14. What a proof could use: words whose far 10 cells
  alternate never grow, and D's inner loop has every inner call at least 3
  cells shorter (exhaustive to 22). M2 `---1LB_0RC1RD_1RB0LC_1LA0LD` works
  differently: B and C on 0s call each other one cell down, and on every
  word to 14 cells a visit returns or escapes, with growth at most 2.
- **Next steps:**
  1. Settle the holes (282 in the class theorem, 102 once the 180 of the
     refine, counted-run, tail, growth, escape, everywhere, sweep, counter,
     tail-c, span, defect, walk-A, repeat, halters, bounce and two-segment batches and the
     three restored-search ranks are folded in). On 68 of them a rank goes
     through once a frontier is exempt (`4x2-aside-exempt.tsv`,
     `4x2-nt-exempt.tsv`), so what is missing there is `hE`, the frontier
     visited finitely often; 13 N holes have no closed set yet.
  2. `Classical.choice`: done. `Enum.decided_of_covered`,
     `checkRoutes_sound`, `routes_sound`, `kind_sound`, the emitted `(3, 2)`
     proof (`M3N2.ByCore.decidedBy`), every family's `decided` and every
     hand proof rest on `propext` and `Quot.sound`
     ([`4x2-choice.md`](../decidability/targets/4x2-choice.md),
     `lean/scripts/choice-entry.sh`).

### Track 2 — Standard universality below the active antichain

- **`(12, 2)` ([`universality/12x2.md`](../universality/12x2.md)):** All 26
  entries of `(13, 2)` are used. On its layout twelve states run the parity
  queue in every way but the halt: a search on whole cycles with the halt
  tests dropped finds 22 tables of 24 instructions each, and with the halt
  tests on it exhausts the same space with none. Each of 13 jobs needs a
  state of its own, and the halt needs `P1` plus the halt itself, so 24 +
  2 = 26. The double-zero state `F` stays because ais523's pair reader
  exits leaving a `0 0` beside the delimiter, and a front `0` beside the
  marker is another. Same shape as `(7, 3)` and `(3, 7)`: a halt-free
  table, one entry short.
  (Separately, porting `haskallcurry/UTMs`'s `(13, 2)` proof from
  `lean-upstream/` into standalone `lean/` would take ~181 modules / ~19,500
  lines and gain a computable encoder if its layout choice were made
  explicit; not started.)
- **`(7, 3)` and `(3, 7)` ([`universality/after-14x2.md`](../universality/after-14x2.md), [`13x2.md`](../universality/13x2.md), [`grill/recut-7x3.md`](../universality/grill/recut-7x3.md)):**
  Both sit **one entry short** (the halt) on Grill Tag, on the `(14, 2)`/`(4, 5)`
  bit queue (`X37` runs all 21 entries with no halt), and on the `(13, 2)`
  parity queue (`T37PQ` and `FH73` run pop + half-push in 21 entries with no
  halt). Tables with 20 instructions + halt exist at `(7, 3)` (four
  normalizing-append variants `N1`/`M1`/`N0`/`M0` and strict `FOLD`) and at
  `(3, 7)` (strict `G37`), tested on 1,500 random command strings
  (`universality/scripts/after-14x2/strict.py`), but universality of those
  modified systems is open. Of these and the gate tables `D37`, `V37a`,
  `V37b`, `Y37` (`strict-chase.md`), every system except strict Grill Tag
  (`SF`, `SG37`) and `Y37` is injective: the halt took the one entry that
  could forget a bit. So the `(13, 2)` proof cannot be used on them as it
  stands. Strict Grill Tag is at the other extreme: any two runs that agree
  on pointer, length and value sum merge within log2 generations, so it
  cannot keep a word in the queue and cannot carry that proof either; `Y37`
  merges the same way ([`13x2.md`](../universality/13x2.md) §7,
  [`strict-device.md`](../universality/strict-device.md)).
- **`(5, 4)` — moved (`U★`, above).** The wall recorded before
  ([`after-14x2.md`](../universality/after-14x2.md),
  [`5x4-parity.md`](../universality/5x4-parity.md): six states for six jobs
  on a prefix-XOR register) belonged to that register; the
  integrate-then-difference register of PQ54 carries the program in the
  sweep states themselves.
- **`(4, 4)` ([`5x4-architectures.md`](../universality/5x4-architectures.md) §5):**
  PQ54 uses all 20 entries. Merging the delete state into a return state
  conflicts on every symbol; letting `B` continue through the gap makes both
  commands delete-and-append, so the queue never shrinks. Dropping the
  difference step gives **IPQ44**
  (`1LB1LA2LB3LA_2RC2LB1LA3LD_0LA1RC2RC3RC_---3RC3RC3LD`, 15 instructions +
  halt): a prefix-XOR register, but each push also replaces the queue by its
  running parities, `q ← T q ++ tok(parity q)` with tokens `[0,1]`/`[1]`
  (checked on 1,000 runs, `scripts/lab54arch/ipq44.py`). Whether that system
  is universal is open. Any queue design of this kind needs two appends of
  different lengths (equal lengths are affine, one kind is one counter).
  IPQ44's system ([`4x4-3x5.md`](../universality/4x4-3x5.md)): as
  polynomials over GF(2), a delete drops the lowest digit in base `x` and a
  push drops and reads the lowest digit in base `1+x`; the reads satisfy one
  closed Pascal-mod-2 recurrence. A push is injective with a local inverse,
  so a program's halting set is the backward closure of its halts; that
  closure is finite, deciding halting, for every program of length 8 and
  for 1,172 of the 1,219 length-16 classes. The open core is the infinite
  closures at the draining end (deletes near twice the pushes), where long
  repelling fixed points exist, so no drain weight decides it. A
  difference-mirror table and a three-symbol recut of the `(4, 5)` toggle
  both collapse to one counter. `(3, 5)`: first look, nothing known fits
  (15 entries; it dominates the `(3, 4)` `3x+1` machine). The register does not transfer below
  `(5, 4)` ([`register-transfer.md`](../universality/register-transfer.md)):
  it is free in PQ54 only through one trade (the integrator counts the
  queue, which removes `M64`'s count states, and a differentiating return
  pops it), which needs a separator both passes read alike, the queue in the
  register's symbols, and a fifth state for the delete. Without that state
  every halt at `(4, 4)` makes the system decidable (`nodelete.py`), so in
  this family `(4, 4)` comes down to whether IPQ44's system is universal; at
  `(7, 3)`, `(3, 7)`, `(12, 2)` it costs more than ais523's register, and a
  cyclic register cannot close `FH73`'s join gap.
- **`(2, 12)` ([`universality/grill/recut-2x12.md`](../universality/grill/recut-2x12.md), [`after-2x13.md`](../universality/after-2x13.md), [`2x12-parity.md`](../universality/2x12-parity.md)):**
  All 26 entries of `(2, 13)` are used; Grill Tag recuts come up one symbol
  short. The parity queue is worse at two states: 13 symbols and 25 entries
  before a token is written, 14 with the writer. Upstream's power-of-two
  program length forces pop = one state-1 trip and push = a state-0 trip
  and its state-1 trip; counting needs both states to cross every cell and
  popping needs a stop form, so each cell takes three forms (six symbols,
  twelve entries). The bit queue keeps every one of those costs and adds
  carrying the front bit. The architecture runs at 15 symbols
  (`scripts/lab212/skeleton.py`).
- **(7, 3) and (3, 7), 2026-12-28 ([`7x3-variants.md`](../universality/7x3-variants.md)):**
  In `N1` a bit carried as the pair `x x̄` is copied and negated by a read,
  and nesting a pair inside a marker bit gives a controlled copy of fixed
  length (the alignment lookup of the `(13, 2)` proof), so `N1` has a gate,
  reversibly, with garbage riding along as pairs. Proved in Lean (default
  build, `propext` + `Quot.sound`):
  - `Utmost.V37b.cmd_halt_or_empty` ([`v37b-mean.md`](../universality/v37b-mean.md)):
    `V37b` programs of mean below 2 halt or empty on every queue, with an
    explicit bound.
  - `Utmost.BitRuns`: in `N0`/`N1`/`M0`/`M1` a bit read at run `k` writes
    exactly `k` ones, so one weight of the queue depends on time alone;
    below mean 2/3 (`N1`), 1/2 (`N0`), 1 (`M0`) every run halts or empties.
    Above it the queue grows geometrically on a schedule the program fixes.
  Balanced segment layouts of `N1` (every letter emitting one period) are
  forced to that threshold and come out affine over GF(2), so a
  self-rebuilding `N1` layout must compute in a sparse part of a queue that
  grows on its own schedule, as Insercle does; the missing piece is how the
  computing part finds its phase again after the filler around it grows.
- **(12, 2) and (2, 12), 2026-12-28 ([`12x2-2x12-ideas.md`](../universality/12x2-2x12-ideas.md)):**
  Every halt that fits twelve states on the parity-queue layout makes
  halting decidable (equal-length tokens are affine over GF(2); a pop that
  keeps the front `1` is one counter), and the 22 halt-free tables read
  every entry on long queues. At `(2, 12)`, any far end with one kind of
  arrival is a one-counter machine. Open: a push in fewer than three states,
  or a register cheaper than four.
- **Non-tag systems ([`collatz-route.md`](../universality/collatz-route.md)):**
  No Collatz, FRACTRAN or counter-machine route fits a frontier cell: a
  built-in universal generalized Collatz function needs ~144 states (the
  smallest known, Schroeder's, has modulus 144), and one read from the tape
  needs a division and a multiply pass. A `(15, 11)` machine interpreting
  such functions from the tape is the by-product (`scripts/collatz/gcfutm.py`).

- **Four routes, 2026-12-28, no cell moved:**
  - *Binary tag* ([`binary-tag.md`](../universality/binary-tag.md)): Neary's
    and Halava–Salo's binary tag systems, costed against the walls and
    retired.
  - *Reversible* ([`reversible.md`](../universality/reversible.md)): a
    packet construction's garbage has to survive a whole coset of the
    carry. At `(7, 3)` every coset hit of `N1`, `M0` and `N0` (P up to 12) is
    an exact vacuum whose command string is never a register length. At
    `(3, 7)` `V37b` passes at register lengths, but with every program entry
    at least 2 its words never halt except by a collision of a few growing
    excitations.
  - *Near misses* ([`near-miss.md`](../universality/near-miss.md)): no one-
    or two-entry edit of the near-miss tables at `(12, 2)`, `(7, 3)`,
    `(4, 4)` and `(3, 7)` keeps Grill Tag, the bit queue or the parity queue
    with halts only near the empty queue; every edit that confines the halts
    loses the queue's information.
  - *Halting 3x+1 below the C frontier* ([`collatz-below.md`](../decidability/collatz-below.md)):
    none at `(6, 2)` or `(5, 2)`. A split tree search (halving cores that
    take `[A]1^(2k)` to `[A]1^k`, then extensions checked for n up to 30;
    `collatz-below/schain*.c`) over unary blocks `1^(v+c)`, `c` in −1..+1,
    every head convention, the `(4, 3)`'s lone-1 shape, and halting on any
    value up to K = 4 or 8, with cores to five states and six-state cores of
    up to 10 entries (2.8 × 10¹⁰ nodes on jobe), recovers Madison's `(7, 2)`
    and finds fifteen exact `(6, 2)` simulators that never halt, such as
    `0RA0RB_1LC1RB_1RF0LD_0LA1LE_0LC1LD_0RB1RD` (checked for n to 3000).
    Each reads all twelve entries on values from 2 up, so the halt needs a
    thirteenth, the same one-entry shortfall as the universality designs.
    `(5, 2)` has no exact simulator in these families; open are six-state
    cores of 11 entries, other conventions and non-unary encodings.
  - *Halting 3x+1 with more symbols* ([`collatz-symbols.md`](../decidability/collatz-symbols.md)):
    none at `(2, 6)`, `(2, 5)`, `(3, 3)` or `(2, 4)`. `(2, 5)` has an exact
    simulator in nine entries, `4RB2RB0RA0LB---_1LA3RB0RA1LB1RB` (one step a
    round for every `w = v + 1` from 2 to 300, `check25.py`), Madison's
    `(2, 7)` bounce with a blank gap for her separator, which never halts: at
    `w = v + 1` no value has a degenerate block, and the bounce's one-entry
    parts reach no other encoding (`x = v` needs Madison's 6-trick, a symbol;
    `x = v − 1` needs a floor that a right wall gives at the cost of a unit
    in the tripling, `forms.py`). Empty: full merge-family enumerations at
    `(2, 4)` and `(3, 3)` (to 2.8G nodes), and every seeded `(2, 5)`/`(2, 6)`
    design family tried, including `(2, 7)` with two symbols merged. Open:
    full `(2, 5)` (3 to 4.5 CPU-hours a start), a few `(3, 3)` conventions,
    non-unary encodings.
  - *IPQ44's core* ([`ipq44-core.md`](../universality/ipq44-core.md)): not
    settled, and universality now looks very unlikely. A queue of length `n`
    and its next `n` reads determine each other (every read word is realised
    by exactly `2^(deletes)` queues), and after them the length is exactly
    `3p - |w|`, so the system is a self-describing tag system with a
    Collatz-shaped length map. Its windows behave like coin flips (one
    flipped read changes half the next window, for every program tried), and
    only periodic windows are predictable; those are solved exactly by a
    finite residue check, and no growing pattern persists. Halting is decided
    if no draining run grows for ever and no growing program halts on
    infinitely many non-periodic windows, both pseudo-random-walk statements
    of the open Collatz kind. Gemini leans 85/15 against universality (a
    linear core clocked by its own output, as in self-shrinking LFSRs). So
    the register route at `(4, 4)` looks dead for a `U`.
  - *A detector for D gliders* ([`rule110-engine.md`](../universality/rule110-engine.md) §2–4):
    `R110D63 = 0LD1RA2RB_2RA2RA2RC_2LE2RA1RC_0RA1LD2LD_---1RE2RF_1LD0LE2LF`
    at `(6, 3)` (17 moves and a halt) is `R110F`'s pass and walk with a right
    end that halts on `eventD`: the row ends `0 1 1` and the run of `1`s
    ending the next row has `0 0` in front, which a `D` glider makes on
    reaching the ether's period-7 wall and `A` gliders never do (1,400 of
    1,400 and 0 of 1,680 in simulation). Unlike `ends101` the event is not
    forced: 62 of 80 rows never show it in 30,000 to 100,000 steps.
    `lean/Universality/R110D63.lean` proves `halts_iff` and a `witness :
    Universal eventD → UniformUTMWitness` (`propext`, `Quot.sound`). The
    same event fits at `(3, 6)`: `R110D36 =
    0RA3RA4RB1LA2LA0LB_2LA4RA4RC5LB4RC---_4LC4RA3RC3RA5RA3RB`
    ([`rule110-detectors.md`](../universality/rule110-detectors.md) §1),
    from the same padded tape (one `0` cell left of the row, which keeps a
    run reaching the left end from writing a stray `1`);
    `lean/Universality/R110D36.lean` proves the same `halts_iff` and a
    `witness` at `(3, 6)` (`propext`, `Quot.sound`), so one
    `Universal eventD` moves both cells. Nothing fits at `(4, 3)`, `(5, 3)`,
    `(3, 5)` or `(4, 4)` with the extra symbol a `0` cell (exhaustive, with
    `R110F`'s pass fixed). So `(6, 3)` and `(3, 6)` are `U` if Rule 110 can
    run a universal system on finite rows whose wall stays ether until the
    halt and then receives a `D`, which is open.
  - *Untried universal systems* ([`untried.md`](../universality/untried.md)):
    none fits an open cell or comes within an entry. Sorted by where the
    program comes from: read from the tape through a pointer, every open
    cell is at least 6 instructions below the pre-2023 frontier, which is
    already that design (2-tag with a halting letter, Acyclic and Fusion
    Tag, lag systems, CPMs, Korec's and Wang's machines, the Waterfall model,
    clockwise and reversible machines); built into the table, the open cells
    hold 81 to 135 bits, and the systems proven universal that small are so
    only on periodic or non-periodic backgrounds (Rule 110, Wolfram's
    `(2, 3)`); driven by ais523's register, only two-letter systems run, and
    the proven ones were all tried. Schroeder's `U20` (20 instructions and a
    halt) misses `(3, 7)` by about 6 entries and `(4, 4)` by 3; ais523's
    `a t fd` is Grill Tag with a one-cell append and costs the same. Smith's
    `(2, 3)` on a finite tape exits on a timer fixed by the encoding, not a
    halt.
  - *Detectors finished, and other passes* ([`rule110-detectors.md`](../universality/rule110-detectors.md),
    [`rule110-passes.md`](../universality/rule110-passes.md)): at a `W` wall
    the event is a suffix: a row ends `1^6` ⟺ the next ends `00001` ⟺ the
    one after ends `00011`, which implies eventD (by hand, and over every
    row to 16 cells); quiet rows and `A` trains never push the wall's
    trailing run of 1s past 5. `R110R36 =
    0RA3RA4RB1LA2LA1LB_2LA4RA4RC---2LA5RC_0LC4RA3RC5LC4RB3RB` halts on the
    first row ending `1^6` (simulation), but on arbitrary rows run6 and
    eventD differ in transients, so eventD stays the target that moves both
    cells. Every `(3, 6)` candidate halts on a `D` at `W`, by one of five
    events, none cheaper for an engine. No detector fits in 15 or 16
    entries: the smallest one-step sweeps are 3 states left to right
    (`R110F`), 4 right to left, 7 or 12 for two steps a sweep; three-state
    folds are forced to `R110T35`'s and its two-state reader cannot count the
    three or four equal cells every form of the event needs; marks move one
    way and carry one bit to the turn. `(4, 4)` with the extra symbol a `1`
    cell is closed for `D1 = 1LD` (4.6G nodes, 0 candidates) and open for
    `D1 = 0LD` (1 to 2 CPU-hours).
  - *The same detector at the ends* ([`rule110-ends.md`](../universality/rule110-ends.md)):
    `R110D122 =
    1LK1RB_0RA1RE_1RA1RG_1RA0RF_1RA1RC_1RA1RD_1RH1RD_1LI1LJ_0LH1LI_---1LK_0LL1LK_0RB1LK`
    at `(12, 2)` halts on `eventD` from the padded row with each cell
    written as a marker `1` and its value. That puts `0 0` only left of the
    row, so the walk home is two states; `R110F`'s `C` entered from `B` is
    split off as `G`, which makes `G0` the `0 1 1` turn. All 24 entries are
    used, with one halt. `lean/Universality/R110D122.lean` proves `halts_iff`
    and a `witness : Universal eventD → UniformUTMWitness` (`propext`,
    `Quot.sound`). So one `Universal eventD` moves `(6, 3)`, `(3, 6)` and
    `(12, 2)`. `(2, 12)` doesn't fit, by a forcing argument (by hand):
    Rule 110 alone fits at `(2, 8)` in 16 entries, with the walk home
    carrying the right neighbour's value. But then both states have fixed
    meanings on every symbol a cell of the new row's trailing run can hold,
    so no flag can cross that run, and `eventD`'s read needs one to.
  - *Layouts for eventD* ([`rule110-eventd.md`](../universality/rule110-eventd.md)):
    `Universal eventD` is open; the halt half works in isolation and every
    layout breaks at supply. A `D` born ℓ cells from the wall arrives in 5ℓ
    steps, survives at most one `A` (`A + D2 → D1`, `A + D1 → C2`), and of
    other right-movers only `E3` lets it through. Two halt channels work:
    a dark wall, where a parked `C1` never fires alone (0 of 2,940) and 5 or
    6 `A`s after the halt fire it (`C1 → F → Ebar → E2 → E1 → D1 → wall`);
    and a lit wall fed single `A`s at a pluggable spacing (half the classes,
    period 28), where a `C2` loops on 7 `A`s a turn, sending nothing right,
    and a `C2` then a `D` dropped into one gap fire eventD (1,440 of 1,440;
    0 of 1,440 without the `C2`). No source makes either: Cook's layout needs
    a stationary program source (the one gun known walks at −20/77), a
    trailing gun lights the wall with `A`s in a 70/71/73 pattern no `C`
    plugs (882 of 882), and the front's five-`A` stream is only thinned.
    The cheapest open piece is a single-`A` source, or a converter to one.
  - *T12a's trick at `(7, 3)`/`(3, 7)`* ([`t12a-trick.md`](../universality/t12a-trick.md)):
    no table. With three symbols the empty test is already free (`FH73`'s
    `(F,_)`, `T37PQ`'s return walk doing the lookahead), so the missing
    entry lies elsewhere: at `(7, 3)` the command states also walk the queue
    for the half push, so the separator and the queue's end are one event
    (`(D,_)` read at both); at `(3, 7)` the turn and the last pop share
    `(A,_)`, and all 18 non-blank entries have a job. What buys the entry is
    a fourth symbol at `(7, 3)` or an eighth at `(3, 7)`, both settled cells.
  - *Free halts* ([`free-halt.md`](../universality/free-halt.md)): of nine
    records, eight halt when a state working on a region meets what lies
    past it because the region is empty; with three or more symbols that
    entry is idle by default, with two it needs a one-entry state that an
    invariant keeps reading the other symbol (Madison's `F` is there for a
    skip, haskallcurry's `P` only for the halt). The fifteen `(6, 2)` 3x+1
    simulators split their 12 entries 8 + 4 or 9 + 3 between halving and
    tripling with no one-entry job, and their small-value runs are, read for
    read, pieces of large-value runs, so each is two or more states from a
    halt.
  - *A cheaper queue* ([`cheap-queue.md`](../universality/cheap-queue.md)):
    `T12a = 0RA1RV_0RU1RW_0RD1RX_1RW0RU_0LM1LL_1LF1LL_0RU1LL_0RB1RA_0RI1RB_1LL1RA_1RJ1RD_---0RL`
    has 12 states, 23 instructions and a halt, and runs ais523's register with
    a new queue system CQ (41,649 commands against its reference). It is the
    `(13, 2)` without `P`: the return walk's double-zero repair also finishes
    the pop, and with the queue in `(1 | 1 0)*` the front cell is `1` unless
    the queue is empty, so `J0` is the halt. CQ's read is the parity of every
    token end consumed so far, an integrating read like `IPQ44`'s, and it
    pushes like a fair coin (298 of 300 programs within 0.02 of one half), so
    it is very probably not universal. On this shape every sound one- or
    two-entry variant is integrating or affine, because both parity paths end
    through `I0` and in `(1 | 1 0)*` one extra cell changes the length or the
    parity, never both: a parity queue needs a thirteenth state.
  - *The ends by job* ([`12x2-2x12-design.md`](../universality/12x2-2x12-design.md)):
    `sep12 = 0LZ1RV_0RU1RW_0RD1RX_1RW0RU_1RB0RK_0LM1LL_0RV1LL_0RB1RA_0RI1RB_1LD1RA_1RZ1RD_1LL1LL`
    runs upstream's parity queue in 12 states and all 24 entries (60,000
    commands against the reference) with no halt: its push end is the same
    operation as a pop of the empty queue, so the halt's lookahead would fire
    on every push. By job the family costs 25 entries and a halt (register 8,
    return 4, push walk 6, pop crossing 2, front 2, lookahead 1, the double
    zeros 2), so a `(12, 2)` table has to break one of those lines. At
    `(2, 12)` the register and marks of the `(2, 13)` on 1-cells give the far
    end a Lucas filter of the program (`m AND (k - 1) = 0`), which no known
    system tolerates.
  - *A 16-entry design* ([`4x4-design.md`](../universality/4x4-design.md)):
    PQ54 does 19 jobs and the `(4, 5)` 20, none spare. At `(4, 4)` a
    delete inside the tape is a shift or a neutral cell `x`, and with `x`
    fourteen entries are forced, so every register-driven queue table there
    runs `IPQ44`'s system, whose universality is the open question. At
    `(6, 3)`/`(3, 6)` the known tables are four entries short.
  - *Media* ([`v37b-medium.md`](../universality/v37b-medium.md)): in
    `V37b` and in `N0`, `M1`, `N1`, `M0`, differences between starts are
    carried along and never multiply. With a power-of-two period (every
    `(7, 3)` program of those four systems, every `V37b` program not of mean
    2) or integer growth the carry is finite and the program is a D0L
    system on finitely many states, so halting is decidable; a halt timed by
    a collision is dead wherever the queue grows. Open: mean 2 at `(3, 7)`
    from period 8 on, and irrational growth at odd periods.
  - *No shuttle* ([`no-shuttle.md`](../universality/no-shuttle.md)): a
    machine that doesn't shuttle is a queue machine (which shuttles because
    that is cheapest) or a cellular automaton, whose two backgrounds cost a
    standard machine about 35 entries. By-product: `R110F`, a `(4, 3)` table
    that runs Rule 110 exactly on finite rows.
- **Prior art through December 2026 ([`prior-art-2026.md`](../universality/prior-art-2026.md)):**
  no new standard UTM at or below the antichain (Schroeder's Lean-checked
  U20 and U21 are standard `(5, 5)` machines with 20 and 21 instructions).
  Watanabe's 1966 `(7, 3)` has 21 rules on 21 pairs and uses dynamic stops,
  so it never halts and isn't standard. Yokoyama
  (`yokoyama-lab/small-machine-zoo`) decides reversible `(4, 2)` from every
  finite tape in Lean, which covers none of the holes left. The BBB(4)
  champion `1RB1LD_1RC1RB_1LC1LA_0RC0RD` is Collatz-like (`D(3k+1) →
  D(5k+6)`, `D(3k+2) → D(5k+7)`) with every entry used and no halt; its
  eight single-halt variants are all decided by the class run.
- **Rule 110 from finite rows, 2026-12-28 ([`rule110-cook.md`](../universality/rule110-cook.md), [`rule110-left.md`](../universality/rule110-left.md), [`rule110-wall.md`](../universality/rule110-wall.md), [`rule110-halt.md`](../universality/rule110-halt.md)):**
  Whether Rule 110 is universal from a finite row on a 0 background is
  open (esolangs W110, Cook 2004, 2009). `Universality/R110.lean` proves
  `R110F` exact and gives halting tables at `(6, 3)` (`R110H6`) and `(4, 4)`
  (`R110H4`), 13 moves and a halt each, whose witnesses rest on the
  hypothesis `R110.Universal ends101` (halting shown as a row ending `1 0 1`
  at a period-3 wall). That hypothesis is false
  ([`rule110-engine.md`](../universality/rule110-engine.md) §1, by hand with
  exhaustive checks, rechecked by brute force): a period-3 wall drags the
  period-9 background left at speed 1, the left front's depths are
  eventually periodic with power-of-two periods, and the background read
  along the front has period 9, so no finite row keeps its wall period-3
  for ever and both tables halt on every valid word. The cheapest detector
  left, on an ether-class wall, is `(8, 3)`: Rule 110 from finite rows moves
  an open cell only with a new halting detector, whatever else exists. Cook's
  weak construction needs a table stream from the right and ossifiers from
  the left. The right edge (the fixed rightmost 1) settles to a passive
  period-7 wall, nothing moving right crosses the tape's `C`s, and the
  only engine found (Cook's `(77, −20)` gun) walks at 0.26, leaks `B`s that
  wreck the tape and emits no `E`s: the right side needs a stationary
  `E`-emitter nobody has seen. The left edge emits Cook's `A^4` plus one
  `A` every 32 steps, about 7 times too dense; a `000` in the ether becomes
  a receding eater that thins it, but no chain of eaters lasts, the front's
  object never ossifies cleanly, and the `Ebar` invisibles of every tape
  read cross the whole left side. Ossifier gaps are free above a floor,
  their insides rigid. Halting needs, beyond those, a channel from Cook's
  halt (at the tape's left end) to the wall. Bench:
  `scripts/rule110/cook/bench.py` runs Cook 2009's compiler exactly on
  programs without empty appendants (an empty one, block `L`, breaks at
  the next leader).

### Track 3 — Writeup and Rust crate

- **Writeup:** `writeups/frontier.tex` / `frontier.pdf`, live at
  <https://a9l.im/blog/small-turing-machine-frontier>. Covers `(3, 8)`,
  `(8, 3)`, `(2, 14)`, and `(2, 3)` in full, with a live-frontier note
  summarizing subsequent moves and pointing to this repository.
- **Crate:** `utmost v0.1.0` on crates.io (zero external dependencies,
  Rust-only CI passing on `main`).

## Verification boundaries

- **Kernel vs. human review:** Every theorem in `lean/` and `lean-upstream/`
  is checked by the Lean 4 kernel with zero `sorry`, and most `lean/` targets
  were rebuilt from scratch on x86-64 Linux; none has yet had an independent
  human line-by-line review.
- **End-to-end simulation limits:** For Grill Tag and WordQueue machines,
  running a compiled Turing machine end-to-end is infeasible in practice (a
  1-state halting TM compiles to ~91k Grill Tag runs and a `2²⁷`–`2²⁸`-cell
  register), so the Lean proof is the sole end-to-end check; every machine
  table and individual simulation stage is independently fuzz-tested across
  hundreds to thousands of random instances.
- **Upstream computability:** `Upstream.M13N2.uniformWitness` in
  `lean-upstream/` is `noncomputable` (`Classical.choice`); computability for
  `(13, 2)` is carried by `Upstream.M13N2.words_complete` (RE-completeness
  under primitive recursive reductions).
- **Prior-art coverage:** Searches across esolangs.org, Code Golf / CSTheory
  Stack Exchange, bbchallenge, GitHub, X, Wikipedia, arXiv, and Zenodo found
  no standard UTM at or below `(3, 8)` or `(8, 3)` (Watanabe 1972's 21-rule
  `(7, 3)` is classified as semi-weakly universal in Neary & Woods 2009) and
  no published proof of decidability for `TM(2, 3)`; negative searches cannot
  rule out unindexed work.
