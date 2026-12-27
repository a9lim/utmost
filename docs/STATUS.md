# Current state and open docket

Authoritative summary of `utmost`'s live frontier antichains, Lean 4
verification status, provenance, and open targets. [`README.md`](../README.md)
holds the public `[2, 14]²` table; detailed logs live under
[`decidability/`](../decidability/README.md) and
[`universality/`](../universality/README.md).

Last updated: 2026-12-27.

## At a glance (`[2, 14] × [2, 14]`)

- **Open gap:** **29 cells** inside `[2, 14]²`.
  - **1** non-Collatz open cell (`?`): `(4, 2)`.
  - **6** Collatz-like cells (`c`): `(5, 2)`, `(6, 2)`, `(3, 3)`, `(2, 4)`, `(2, 5)`, `(2, 6)`.
  - **4** directly Lean-verified halting `3x+1` cells (`C✓`): `(7, 2)`, `(4, 3)`, `(3, 4)`, `(2, 7)` (Madison's unary machines).
  - **18** cells dominating `C✓` (`C!`). No cell carries `C` (never-halting `3x+1`) alone anymore.
- **Decidable antichain:** `(1, n)`, `(m, 1)`, `(2, 3)` (`D★`), `(3, 2)` (`D✓`), plus `(2, 2)` (`D✓`). All five are Lean-verified here.
- **Standard universal antichain:** `(13, 2)` (`U✓`), `(8, 3)` (`U★`), `(6, 4)` (`U`), `(4, 5)` (`U✓`), `(3, 8)` (`U★`), `(2, 13)` (`U✓`).
  - Inside `[2, 14]²`, **135 of 137** universal cells are either directly Lean-verified (`U★`/`U✓`) or implied by one (`U·`); **2 cells** are `U` by a proof published elsewhere only (`(6, 4)`, `(7, 4)`). One of the 135, `(13, 2)`, is verified by its author's proof built here with Mathlib (`lean-upstream/`), not by a proof in `lean/`.
- **Default Lean build:** `cd lean && lake build` builds 184 jobs with zero warnings and zero `sorry`. `cd lean-upstream && lake exe cache get && lake build` is a second build, with Mathlib, for the `(13, 2)` (2,686 jobs). None of the proofs below has yet undergone an independent line-by-line human audit.

## Decidable antichain (arbitrary finite inputs)

| Cell | Status | Prior work | Lean theorem & module | Axioms (decider / proof) | Build / notes |
|---|---|---|---|---|---|
| `(1, n)` | `D✓` | Hermann (1968) | `Utmost.OneState.decidedBy` (`Decidability/OneState.lean`) | none / `+choice` | Default build; half-tape response calculus (`decidability/one-state.md`). |
| `(m, 1)` | `D✓` | Trivial | `Utmost.OneSymbol.decidedBy` (`Decidability/OneSymbol.lean`) | none / none | Default build. |
| `(2, 2)` | `D✓` | Pavlotskaya (1973), Kudlek (1996) | `Decidability.M2N2.decidedBy` (`Decidability/M2N2.lean`) | `propext, Quot.sound` / same | Default build; 625 orbit certificates via `Utmost.Cell`. |
| `(2, 3)` | `D★` | Claimed unpublished by Pavlotskaya (1973) | `Decidability.M2N3.decidedBy` (`Decidability/M2N3.lean`) | `propext, Quot.sound` / `+choice` | Dedicated target `lake build M2N3` (2,667 jobs, 11.5 CPU-h, 71 MB emitted from `decidability/data/2x3-certs.txt.gz`). 230,599 halting orbits: 139,471 by `Frontier` + `NeverLeft`, 91,117 by closed set + rank, 11 by individual Lean theorems (`decidability/data/2x3-proved-*.tsv`). |
| `(3, 2)` | `D✓` | Pavlotskaya (1978) | `Decidability.M3N2.decidedBy` (`Decidability/M3N2.lean`) | `propext, Quot.sound` / `+choice` | Dedicated target `lake build M3N2` (471 jobs, 2 CPU-h, 5.6 MB emitted from `decidability/data/3x2-certs.txt.gz`). 153,929 halting orbits: 145,667 by 6 families, 8,262 by closed set + rank. Also re-proved via the `(4, 2)` core route as `M3N2.ByCore` (`lake build M3N2Core`, 193 jobs, 23 CPU-min, 0.6 MB emitted). |

The six exponential-time `(2, 3)` machines also have standalone proofs in
`lean/Decidability/M2N3Slow.lean` (default build).

## Standard universal antichain (finite tape, explicit halt)

All Lean-verified witnesses below but one have computable encoders and pass
`#print axioms` with only `propext` and `Quot.sound` (no `Classical.choice`),
and are in the default `lake build`. The one is `(13, 2)`: it is verified by
its author's proof, in the package `lean-upstream/` with Mathlib, its witness
is `noncomputable`, and its axioms include `Classical.choice`.

### Active antichain members proved in Lean here

- **`(4, 5)` — `U✓` (machine by `haskallcurry/UTMs`, 2026-12-27; re-proved here without Mathlib the same day; replaces Rogozhin 1996 `(4, 6)` and Neary & Woods 2009 `(5, 5)`):**
  `0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA`
  (19 instructions, 1 halt, all 20 entries used; started in `A` on the blank
  left of its word). `Utmost.M4N5.uniformWitness`
  (`lean/Universality/M4N5.lean`,
  [`universality/4x5-machine.md`](../universality/4x5-machine.md)). Their
  table starts from `T45a'` of
  [`universality/grill/system-4x5.md`](../universality/grill/system-4x5.md),
  the toggle-layout table of 2026-12-26 whose queue system (System Z) was
  left there with its universality open, and changes three entries: the two
  appends write each other's digit (the swap that section 6.5 of that note
  names and does not examine), and the sweep starts with carry one. With a
  digit `1` read as the bit `1`, a digit `2` as `0 1`, and an open gate as one
  more `1` in front, the table then runs the bit queue of the `(14, 2)`
  machine, delete first and appends after. So the proof here is the machine
  half of theirs on top of bridge 5 (`WordQueueWitness.toUniform`), with one
  change to the compile: a site's letters come before its idle pairs, so
  every append has a delete of its own site after it and data behind the
  gate when it crosses. Checked pre-proof by a script written from the table
  and the layout (`universality/scripts/binary14/check45.py`): 3,000 random
  command strings against a bit-queue reference (594,821 queue comparisons;
  1,108 halts on the empty queue and 362 at an append with nothing behind an
  open gate, the second way to halt, each where the reference puts it) and
  300 random word-queue programs (1,984 comparisons, no early halt; with the
  `(14, 2)` order of a site, 5 of 300 halt early), all 20 entries reached in
  each; 6 kernel-evaluated runs (their example at 427 steps, and five tapes
  through `encodeTape`, the longest 8,205 steps). What is proved is the
  halting equivalence; their numerical readout of the halted tape is not
  carried over. Their separate Mathlib project was not built here.
- **`(14, 2)` — `U✓` (machine by `haskallcurry/UTMs`, 2026-12-27; re-proved here without Mathlib the same day; replaces Neary & Woods 2009 `(15, 2)`; above his `(13, 2)` since the evening of the same day):**
  `0RB1RA_0RG1RA_---1LH_1RE1RD_0RC0LC_0RG1RF_1LD1RF_0LI1LH_1LN1LH_0RA1RK_0RJ1RL_0RD1RM_1RL0RJ_0RJ1RE`
  (27 instructions, 1 halt, all 28 entries used; started in `H`, their `L`).
  `Utmost.M14N2.uniformWitness` (`lean/Universality/M14N2.lean`,
  [`universality/14x2.md`](../universality/14x2.md) section 7). Not a tag
  machine: a prefix-XOR register of two commands (append a word that depends
  on the front bit, or delete the front bit) drives a queue of single-cell
  bits, and the reduction runs binary TM → 2-tag → Genera Tag → queue of
  packets with a counter of eighteen positions → word queue → machine. The
  last three links are carried over from their Lean and Mathlib proof
  (`Utmost/GeneraToCounter.lean`, `Utmost/CounterToWord.lean`,
  `Universality/M14N2/`); the first two are the ones already here, in place of
  their two-stack grammar. `WordQueueWitness.toUniform`
  (`Utmost/WordQueueUniversality.lean`) is the reusable interface. Checked
  pre-proof by a script written from the table and the tape layout
  (`universality/scripts/binary14/check.py`): 3,000 random command strings
  against a bit-queue reference (743,624 queue comparisons) and 300 random
  word-queue programs (2,029 comparisons), all 28 entries reached in each;
  6 kernel-evaluated runs (their two examples at 430 and 641 steps, and four
  tapes through `encodeTape`, the longest 19,852 steps). Their separate
  Mathlib project was not built here.
- **`(3, 8)` — `U★` (found and proved here, 2026-12-25; replaces Kudlek & Rogozhin 2002 `(3, 9)`):**
  `0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB`
  (22 instructions, 1 halt, 1 unreachable entry). `Utmost.M3N8.uniformWitness`
  (`lean/Universality/M3N8.lean`, [`universality/3x8.md`](../universality/3x8.md)).
  Recuts ais523's prefix-XOR Grill Tag register for three states via
  `SpacedGrillWitness`: translated words are spaced (every `1` is followed by
  `0`, letting `10` occupy one cell without word inversion) and run `1` is
  never read on a `1` (so the translation pads program weight to a power of
  two, eliminating in-machine padding). Checked pre-proof on 1,000+ random
  systems (126,000 dequeues) and 4 kernel-evaluated examples; rebuilt from
  scratch on Linux (135 jobs, 8 CPU-min at commit `9b25e2c`).
- **`(8, 3)` — `U★` (found and proved here, 2026-12-25; replaces Neary & Woods 2009 `(9, 3)`):**
  `0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH`
  (23 instructions, 1 halt, all 24 entries used). `Utmost.M8N3.uniformWitness`
  (`lean/Universality/M8N3.lean`, [`universality/8x3.md`](../universality/8x3.md)).
  Sweeps the prefix-XOR register away from the word so consumed cells sit as
  harmless zeros at the start of the sweep, and inverts Grill Tag's queue bits
  so `(R1, _)` both converts the separator into garbage and writes the first
  cell of an appended pair; works on arbitrary words and needs only
  power-of-two program weight. Checked pre-proof on all 8,757 systems of
  weight ≤ 8 on words ≤ 5 cells, 4,372 independent-simulator systems (167,000
  moves, all entries reached, halt only at `(E0, _)`), and 5 kernel-evaluated
  runs; rebuilt from scratch on Linux (138 jobs, 8 CPU-min at commit
  `89f79e3`).
- **`(13, 2)` — `U✓` (machine by `haskallcurry/UTMs`, 2026-12-27; verified by their proof, built here with Mathlib; replaces his `(14, 2)` of the same day):**
  `0RB1RA_0RE1RB_1RF1RC_0RJ0LC_1RH1RA_0RI0LG_0LH1LG_1LD1LG_---1LG_0RA1RK_0RJ1RL_0RC1RM_1RL0RJ`
  (25 instructions, 1 halt, all 26 entries used), started in `G`; its rows
  are their states `A B D F I J L M P U V W X`. A queue of bits with two
  commands: a pop, which halts on the empty queue, and a push of `1 0 1` or
  `0 1 0 1` by the parity of the zeros in the queue. Their proof simulates
  binary machines directly, through packets of tokens and a stack
  controller. It is not carried over. `lean-upstream/` requires their
  repository at commit `07f5d3c` and builds the 287 of its modules that the
  theorems need (52 s on an M5 Max, Mathlib from its cache), and
  `lean-upstream/Upstream/` joins them to `Utmost.TM`: `halts_join` (two
  machines with the same table halt on the same configurations), `same`
  (the table of `Upstream.M13N2.machine` is theirs, entry for entry), and
  `toBinary` (a `Utmost.TM m 2` as one of their binary machines).
  `Upstream.M13N2.uniformWitness : UniformUTMWitness machine` is
  `noncomputable`: their layout of a simulated machine is taken by
  `Classical.choice`, so there is no encoder to run.
  `Upstream.M13N2.words_complete` puts the computability in the theorem:
  the words on which the machine halts are recursively enumerable, and
  every recursively enumerable set reduces to them by a primitive
  recursive map. Axioms of both: `propext`, `Classical.choice`,
  `Quot.sound`. Their first published run (68 instructions and the halt) is
  evaluated by the kernel in this model, and both published runs are
  reproduced by an independent simulator.
  [`universality/13x2.md`](../universality/13x2.md),
  [`lean-upstream/README.md`](../lean-upstream/README.md).
- **`(2, 13)` — `U✓` (machine by `haskallcurry/UTMs`, Dec 2026; re-proved here without Mathlib, 2026-12-26; replaces `(2, 14)`):**
  `cRBaLB3LA2RA6RA7RA8LA9LA7RA6RA1LAcLAbLA_1LA7RB2LA2RB2LB2RA4LB5LB7RB6RB---0RAbRB`
  (25 instructions, 1 halt, all 26 entries used). `Utmost.M2N13.uniformWitness`
  (`lean/Universality/M2N13.lean`, [`universality/2x13.md`](../universality/2x13.md)).
  Saves one symbol from ais523's `(2, 14)` by letting the blank serve as
  register symbol `q` (self-reflecting `P P` left wall), freeing `e` for the
  word end/halt and giving `(B, q)` a job. Checked pre-proof on 600 random
  systems (15,755 word comparisons, all 26 entries reached) and 6
  kernel-evaluated runs; rebuilt from scratch on Linux (141 jobs, 8.6 CPU-min
  at commit `1f4d48e`). Their separate Mathlib project was not built here.
### Active antichain members by a proof published elsewhere only (`U`)

- **`(6, 4)`** (Neary & Woods 2009, bi-tag, 23 instructions).

Two machines left the antichain on 2026-12-27 and are not formalized here:
`(4, 6)` (Rogozhin 1996, 2-tag, 22 instructions), which lies above `(4, 5)`,
and `(15, 2)` (Neary & Woods 2009, bi-tag, 29 instructions; outside
`[2, 14]²`), which lies above `(14, 2)`. `(14, 2)` left it the same evening
and stays `U✓`: it lies above `(13, 2)`.

### Dominated machines still Lean-verified here

- **`(2, 14)` — `U✓` (ais523 2023, Code Golf SE #265539; proved here 2026-12-25):**
  `1LA0LB3LA2RA6RA7RA8LA9LA7RA6RAaRBcLAbLAcRB_---7RA2LA2RB2LB2RA4LB5LB7RB6RB---dRAbRB---`
  (25 instructions, 1 halt). `Utmost.M2N14.uniformWitness`
  (`lean/Universality/M2N14.lean`, [`universality/2x14.md`](../universality/2x14.md)).
  Formalized the full 4-link chain (`CockeMinsky` → `TagToGenera` →
  `GeneraToGrill` → `M2N14`), catching one minor wiki typo (`a − 2` vs `a − 4`).
  Now dominated by `(2, 13)`.
- **`(5, 5)` — `U✓` (Neary & Woods 2009, bi-tag; proved here 2026-12-25):**
  `2LA3LA0RB1LA1LA_1LC3RB0RB3RA3RB_2LC4RE2RC1LC1LE_2LC3RD0RD---1LB_---4RC4RA---1LD`
  (22 instructions). `Utmost.M5N5.uniformWitness` (`lean/Universality/M5N5.lean`),
  via `TagToBiTag` + `BiTagUniversality` + `NearyWoods`. Now dominated by `(4, 5)`.
- **`(3, 9)` — `U✓` (Kudlek & Rogozhin 2002, 2-tag; proved here 2026-12-24):**
  `Utmost.M3N9.uniformWitness` (`lean/Universality/M3N9.lean`). Now dominated by `(3, 8)`.
- **`(2, 17)` — outside `[2, 14]²` (found and proved here 2026-12-25):**
  `Utmost.M2N17.uniformWitness` (`lean/Universality/M2N17.lean`,
  [`universality/2x17.md`](../universality/2x17.md)). Rogozhin's `(2, 18)` minus
  symbol `b3` (33 instructions), using paired-use family compilation. Remains
  the smallest known 2-state 2-tag UTM, now dominated by `(2, 13)`.

## Collatz (`3x+1`) strata inside the gap

All Lean theorems below prove `halts_iff_collatz : 1 ≤ n → (HaltsFrom machine
qA (startTape n) ↔ ∃ k, iter collatz k n = 1)` at `propext` and `Quot.sound`
(default `lake build`).

- **Halting exact `3x+1` antichain (`C✓`):** **`(7, 2)`**, **`(4, 3)`**, **`(3, 4)`**, **`(2, 7)`** — all four are unary machines from Madison (`@madis_sins` on X, sent without encodings or proofs) and all four are proved here on 2026-12-26 (replacing Michel 2014's `(13, 2)`, `(6, 3)`, `(5, 4)` and absorbing every formerly never-halting `C` cell):
  - `(7, 2)`: `1LE0RB_1RF1RC_1LD0RC_0LE0RA_1LA1LB_0RZ1RG_1LC0RG` (`Decidability/Collatz/M7N2.lean`, [`decidability/collatz-7x2.md`](../decidability/collatz-7x2.md); posted 2026-12-17, reported as Gemini + SMT).
  - `(4, 3)`: `1LD0RB0RZ_2RC1RC0RB_2LA0RC1LC_1LA1LB1RB` (`M4N3.lean`; unary `v − 2` blanks).
  - `(3, 4)`: `0RA0RB1LB1RC_3RC2RC1LA---_1LC2RC0LA0RZ` (`M3N4.lean`; unary `v − 1` twos).
  - `(2, 7)`: `5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB` (`M2N7.lean`; unary `v` ones).
  - Details of the three smaller machines: [`decidability/collatz-unary.md`](../decidability/collatz-unary.md).
- **Dominated halting `3x+1` machines proved here:** `(5, 3)`, `(4, 4)`, `(3, 7)`, `(2, 8)` (`lean/Decidability/Collatz/M5N3.lean`, `M4N4.lean`, `M3N7.lean`, `M2N8.lean`, sharing `Ternary.lean`; [`decidability/collatz-small.md`](../decidability/collatz-small.md)), found here earlier on 2026-12-26 using `n − 1` in binary or ternary.
- **Collatz-like antichain (`c`):** `(5, 2)`, `(3, 3)`, `(2, 4)` (Michel 1993/2004/2014). Every open cell except `(4, 2)` dominates one of these three.

## Open docket

### Track 1 — `(4, 2)` decidability (lone non-Collatz open cell)

55,958,553 orbits with a halting transition (82.1% reducible to `(3, 2)`).
Detailed logs: [`decidability/targets/4x2-structure.md`](../decidability/targets/4x2-structure.md),
[`4x2-docket.md`](../decidability/targets/4x2-docket.md),
[`4x2-enumeration.md`](../decidability/targets/4x2-enumeration.md).

- **Reduced in Lean to a core of ≤ 85,809 orbits:**
  `Decidability.M4N2.decidedBy_of_core` (`lean/Decidability/M4N2/Core.lean`)
  reduces `(4, 2)` to `(3, 2)` (done) plus strongly connected machines that
  pass none of 18 Lean-proved routes (`one-sided`, `fenced`, `one-ink`,
  `pushdown`, `sustained-3`, `dead-halt-20`, `frontier`, `absorb`,
  `first-visit`, `one-turn`, `typed`, `carry`, `sweep`, 4 windows, wide
  `typed`).
- **Automated certificates + trail triage:** A 5 s Rust certificate search
  covers **79,973** of the 85,809 core orbits (leaving 5,836; a 30 s search
  was started on `jobe` at `~/utmost-scratch/core42/`). The prototype
  `trail.py` margin-typing family settles 4,586 of those 5,836 (0 mismatches
  across 600,000 starts), leaving **≤ 1,250** uncertified machines before
  longer searches and menu-labeling recipes.
- **Hardest known machines:** All 34 hardest survey machines plus 4 free-loop
  machines are already decided in Lean (`M4N2/Special.lean`,
  `SpecialLabelled.lean`, `M4N2Free.lean`, `M4N2FreeMore.lean`, `M4N2/Hard/`).
  Of 13 sample docket machines without plain certificates, 4 are decided in
  Lean (`M4N2/Docket/CounterA`, `CounterB`, `Zigzag1`, `Zigzag8`), leaving
  **9 open** (6 stack-like zigzags, `CounterC.FrontierHalts`, 1 glider, and 1
  bouncer covered by `trail.py`).
- **Enumeration infrastructure:** `lean/Utmost/Enumerate.lean`
  (`Enum.decided_of_covered`) walks all 9,991,252 irreducible `(4, 2)` orbits
  and was proven out on `(3, 2)` (`lake build M3N2Core`: 23 CPU-min, 0.6 MB).
  Branch `enumeration-4x2-wip` holds in-progress extensions for `(4, 2)` scale
  (carrying typings in rows, chunk groups, estimated 60–90 CPU-h kernel time).
- **What remains:**
  1. Formalize `Utmost/Trail.lean` (typing trails left by a walk).
  2. Settle the remaining 9 docket machines (`CounterC.FrontierHalts`, 6
     zigzags, glider) and triage the ≤ 1,250 uncertified core machines.
  3. Wire the full `(4, 2)` enumeration and decide how to handle the
     `Classical.choice` audit across `decideExit` in `Utmost/Reduce.lean`
     (which takes `DecidedBy d3` as a proof argument).

### Track 2 — Standard universality below the frontier

The Grill Tag recut campaign moved `(3, 8)` and `(8, 3)` and hit clear entry
accounting walls on every remaining neighbor, pointing toward new
intermediate models rather than further surgery on 2-tag, bi-tag, or Grill
Tag:

- **`(2, 12)` (`universality/grill/recut-2x12.md`, `after-2x13.md`):** Every
  Grill Tag design built so far comes up one symbol short (all 26 entries of
  `(2, 13)` are used, and combining `haskallcurry`'s blank-as-`q` with
  spaced-word compression still hits symbol conflicts).
- **`(3, 7)` and `(7, 3)` (`universality/after-14x2.md`, `3x8.md`, `8x3.md`, `grill/recut-7x3.md`):**
  Both sit **one entry short** (the halt) on Grill Tag, and on the bit queue
  as well: `X37`, the `(3, 7)` table that is to `G37` what the `(4, 5)` is to
  `T45a'`, runs the bit queue with all 21 entries and no halt. What is new
  on 2026-12-27 is tables that do have the halt, for changed systems: at
  `(7, 3)` four with an append that normalizes the first cell (`N1`, `M1`,
  `N0`, `M0`) and the strict form of `FOLD`, at `(3, 7)` the strict form of
  `G37`; each has 20 instructions and a halt and agrees with its system on
  1,500 random command strings (`universality/scripts/after-14x2/strict.py`).
  **Open: is any of those systems universal?** `N1` is Grill Tag with leaky
  zeros (a `0` read at a live run puts that run's ones on the last grill, a
  `1` read at a run of no appends halts); a Genera Tag translation whose
  zeros fall on empty runs, or one that books the leak, would settle
  `(7, 3)`. Strict Grill Tag would settle both cells. The parity queue of
  the `(13, 2)` is one entry short too (`universality/13x2.md` section 6):
  its push is two half pushes of one sweep each, and `T37PQ` and `FH73` run
  pop and half push with all 21 entries and no halt. A search of the eleven
  entries of `(7, 3)` that the sweep leaves free finds no table with a halt
  on the layout of `FOLD` at the speed of `FH73`
  (`universality/scripts/binary13/tablesearch.c`).
- **`(5, 4)` (`universality/after-14x2.md` section 4, `4x5.md`, `grill/system-5x4.md`):**
  No table fits, for Grill Tag or for the bit queue. The toggle layout of
  the `(4, 5)` needs four symbols besides the blank; without it the register
  takes 8 of the 20 entries and an append with a gate does not fit in what a
  delete leaves. A fit would need the blank to do a digit's work or a
  register that is not ais523's.
- **`(4, 5)`: settled on 2026-12-27** (above). The five lanes here before it
  (2-tag, bi-tag, Grill Tag, System Z, `PF20`) stopped at 22 entries or at a
  system that was not universal; the machine came from changing three
  entries of the System Z table, two of them the swap its note lists and
  does not examine.
- **`(12, 2)` and below (`universality/13x2.md`, `14x2.md`, `grill/recut-2-symbols.md`, `echo2.md`):**
  `(14, 2)` and then `(13, 2)` were settled from outside on 2026-12-27 by
  `haskallcurry`'s machines; each uses every entry of its table. The
  `(14, 2)` carries its front bit to the end of the queue in the state, by
  two scanners; the `(13, 2)` carries nothing, its push going by the parity
  of the zeros in the queue. `(12, 2)` is not looked at. The `(13, 2)`
  proof is used as published (`lean-upstream/`) and not carried over into
  `lean/`: that would be 181 modules, about 19,500 lines, of which the
  two-stack controller is the larger part (`13x2.md` section 4), and would
  buy a computable encoder if their choice of layout were made a
  definition. Not started. The ways of holding a cyclic
  program in two symbols costed here before it all stood higher:
  pair-encoded Grill Tag register (17 states), pointer marks (18), indexed
  entries (15), and 2-Echo Tag (16 states; universality of Echo Tag at
  `n = 2` is itself open). `14x2.md` section 7.3 sets his design against the
  three points where those notes stopped: the sweep runs toward the queue,
  a bit is one cell, and the system is one in which both bits append.
- **The word queue on other cells:** `WordQueueWitness` asks a machine only
  to simulate a cyclic program of words on a queue of bits, with the price a
  power of two; it is what the `(4, 5)` and the `(14, 2)` are proved
  through, and `Utmost/BitQueue.lean` holds the part of the compile that
  does not depend on the machine. `after-14x2.md` goes through the open
  cells with it; `(2, 12)` is not costed.
- **Easy Lean-coverage win (no frontier move):** Formalizing `(6, 4)` (via
  `Utmost/NearyWoods.lean`) would eliminate the 2 remaining `U` cells in
  `[2, 14]²`.

### Track 3 — Writeup and package

- **Paper:** `writeups/frontier.tex` / `frontier.pdf`, live at
  <https://a9l.im/blog/small-turing-machine-frontier>. Currently covers
  `(3, 8)`, `(8, 3)`, `(2, 14)`, and `(2, 3)` (including Neary–Woods–style
  symbolic configuration traces for `(3, 8)` and `(8, 3)` and the `(2, 17)`
  correction note). `(2, 13)`, `(14, 2)`, `(4, 5)` and the new `C✓` Collatz
  machines post-date the current edition.
- **Crate:** `utmost v0.1.0` published on crates.io (zero dependencies,
  Rust-only CI passing on `main`).

## Prior-art search log and boundaries

- **2026-12-25 (first search, via Gemini):** Missed ais523's `(2, 14)` on
  Code Golf SE.
- **2026-12-25 (second & third searches, via Gemini):** Targeted esolangs.org,
  Stack Exchange, bbchallenge wiki, Wikipedia, arXiv, and Zenodo; found no
  standard UTM at or below `(3, 8)`, `(8, 3)`, `(4, 5)`, or `(5, 4)` (noting
  Watanabe 1972's 21-rule `(7, 3)` is classified as semi-weakly universal in
  Neary & Woods's survey, and M. Schroeder's Oct 2026 Lean-checked 20-instruction
  `(5, 5)` optimizes instruction count rather than cell size), and no
  published proof of decidability for `TM(2, 3)`. Later missed `haskallcurry`'s
  Dec 2026 `(2, 13)` on GitHub and Madison's Dec 2026 `3x+1` machines on X
  (both relayed by a9). `haskallcurry`'s `(14, 2)` of 2026-12-27 also came by
  a9, on the day it was published.
- **Review boundary:** Every Lean theorem above has been checked by the Lean 4
  kernel (most also rebuilt from scratch on x86-64 Linux); none has yet had an
  independent human line-by-line proof review. For Grill Tag machines,
  end-to-end simulation of a compiled Turing machine is infeasible in practice
  (even a trivial 1-state halting TM compiles to 91,336 Grill Tag runs and a
  `2²⁷`–`2²⁸`-cell register), so the Lean theorem is the sole end-to-end check.
