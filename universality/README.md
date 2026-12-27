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

Five machine-independent reduction bridges are already proved in `lean/Utmost/`
so new machines only need a simulation proof against the intermediate model:

1. **2-tag systems (`CockeMinsky.lean`, `TwoTag.lean`, `TagUniversality.lean`):**
   Reduces binary `TM m 2` to 2-tag systems in `TwoTag.Normal` over `2 + 44m`
   symbols (`TwoTagUTMWitness.toStandardOfNormal`). Used by Kudlek &
   Rogozhin's `(3, 9)` (`M3N9.lean`) and our `(2, 17)` (`M2N17.lean`).
2. **Bi-tag systems (`BiTag.lean`, `TagToBiTag.lean`, `BiTagUniversality.lean`, `NearyWoods.lean`):**
   Reduces binary TMs through 2-tag normal form to `BiTag.Normal`
   (`BiTagUTMWitness.toStandardOfNormal`), with shared Neary–Woods tape-layout
   and cycle helpers. Used by Neary & Woods's `(5, 5)` (`M5N5.lean`).
3. **Grill Tag (`GeneraTag.lean`, `TagToGenera.lean`, `GrillTag.lean`, `GeneraToGrill.lean`, `GrillTagUniversality.lean`):**
   Formalizes ais523's 4-link chain (binary TM → 2-tag → Genera Tag → Grill
   Tag, cyclic tag with appendants `0(10)^n`). `GrillTagUTMWitness.toUniform`
   turns any Grill Tag simulator into a `UniformUTMWitness`. Used by ais523's
   `(2, 14)` (`M2N14.lean`) and haskallcurry's `(2, 13)` (`M2N13.lean`).
4. **Spaced Grill Tag with power-of-two weight (`GrillTagSpaced.lean`, `GeneraToGrill/Pad.lean`):**
   Proves two structural invariants of compiled Grill Tag instances—words are
   *spaced* (every `1` is followed by `0`, so `10` fits in one cell) and run
   `1` is never read on a `1` (so program weight can be padded to `2^e` in
   the compiler, eliminating in-machine padding). `SpacedGrillWitness.toUniform`
   is used by `(3, 8)` (`M3N8.lean`, using both invariants) and `(8, 3)`
   (`M8N3.lean`, using only power-of-two weight on arbitrary words).
5. **Word queue (`OptStep.lean`, `WordQueue.lean`, `CounterQueue.lean`, `GeneraToCounter.lean`, `CounterToWord.lean`, `WordQueueUniversality.lean`, `BitQueue.lean`):**
   The chain of `haskallcurry/UTMs` below Genera Tag, carried over from its
   Lean and Mathlib proof: Genera Tag → a queue of packets with a counter of
   eighteen positions → a cyclic program of words run on a queue of bits
   (on a `1` the current word is appended with its ones doubled, on a `0` two
   ones a letter), whose price (sites plus letters) is a power of two. Joined
   here to the 2-tag chain of bridge 3 in place of the source's two-stack
   grammar. `WordQueueWitness.toUniform` turns any machine that simulates the
   word queue from one start state into a `UniformUTMWitness`. Used by
   haskallcurry's `(14, 2)` (`M14N2.lean`) and `(4, 5)` (`M4N5.lean`), which
   both run it as a queue of bits: `BitQueue.lean` has the runs, the chunks
   of runs and the blocks of that compile, without a machine.

## Active antichain and next targets

| Record | `m·n` | Status | Origin & model | Immediate next target & current wall |
|---|---:|---|---|---|
| `(2, 13)` | 26 | `U✓` | `haskallcurry/UTMs` (2026), Grill Tag (`2x13.md`); dominates ais523 `(2, 14)` (`U✓`), our `(2, 17)`, Rogozhin `(2, 18)` | **`(2, 12)`** — all 26 entries of `(2, 13)` used; Grill Tag recuts come up 1 symbol short (`grill/recut-2x12.md`) |
| `(3, 8)` | 24 | `U★` | Found & proved here (2026-12-25), spaced Grill Tag (`3x8.md`); dominates Kudlek & Rogozhin `(3, 9)` (`U✓`) | **`(3, 7)`** — 1 entry short (the halt) on Grill Tag and on the bit queue; a table with the halt runs strict Grill Tag, universality open (`after-14x2.md`) |
| `(4, 5)` | 20 | `U✓` | `haskallcurry/UTMs` (2026-12-27), the bit queue with a gate on this repository's `T45a'` table, three entries changed (`4x5-machine.md`); dominates Rogozhin `(4, 6)` (`U`) and Neary & Woods `(5, 5)` (`U✓`) | **`(3, 5)`, `(4, 4)`** — all 20 entries are used; not looked at |
| `(6, 4)` | 24 | `U` | Neary & Woods (2009), bi-tag (23 instr) | **`(5, 4)`** — no table fits, for Grill Tag or the bit queue (`after-14x2.md` section 4, `grill/system-5x4.md`) |
| `(8, 3)` | 24 | `U★` | Found & proved here (2026-12-25), reversed-register Grill Tag (`8x3.md`); dominates Neary & Woods `(9, 3)` | **`(7, 3)`** — 1 entry short (the halt: `grill/recut-7x3.md`); five tables with the halt run changed systems, universality open (`after-14x2.md`) |
| `(13, 2)` | 26 | `U✓` | `haskallcurry/UTMs` (2026-12-27), a queue of bits whose push goes by the parity of its zeros, with a direct simulation of binary machines proved in Lean and Mathlib there; verified by that proof as published, built in `lean-upstream/` and joined to `Utmost.TM 13 2`, and not carried over into `lean/` (`13x2.md` section 4); dominates his `(14, 2)` (`U✓`, proved here through the word queue) and Neary & Woods `(15, 2)` (`U`, bi-tag, 29 instr) | **`(12, 2)`** — all 26 entries of `(13, 2)` are used; not looked at |

## What the explorations found

Across every paradigm tried so far, the remaining cells share two recurring
bottlenecks:

- **2-tag and bi-tag surgery** hits role walls: locating the data front after
  a clean return and carrying "unit vs. terminator" to the right end leave
  little slack (`design.md`, `2x16.md`, `3x8-tag.md`, `4x5.md`, `14x2.md`).
- **Prefix-XOR Grill Tag** eliminated pointers and restoration—immediately
  moving `(3, 8)` and `(8, 3)`—but its odd-length appendants `0(10)^n` force
  two kinds of append trip plus a halt entry, stopping 1 entry shy at
  `(3, 7)` and `(7, 3)`, 1 symbol shy at `(2, 12)`, and 2+ entries shy at
  `(4, 5)`/`(5, 4)`.
- **A changed intermediate model** is what moved `(14, 2)`: haskallcurry's
  machine keeps ais523's prefix-XOR register and runs a queue of single-cell
  bits in which both bits append, with a universality proof written for that
  system (`14x2.md` section 7.3 sets it against the three points where the
  attempts here stopped). The word queue is now a bridge in `lean/Utmost/`
  (bridge 5), so a machine with more symbols that simulates it needs only its
  own simulation proof.
- **A second changed model** moved `(13, 2)` that evening: the push of
  haskallcurry's parity queue adds `1 0 1` or `0 1 0 1` by the parity of
  the zeros in the queue, so the scanner counts on its way and carries
  nothing from the front, and the halt is the pop on the empty queue
  (`13x2.md`). Every table with a halt found here at `(7, 3)` and `(3, 7)`
  runs a system of the same kind, in which the two letters of the data
  differ by one cell of output (`strict-chase.md` section 6); this is the
  first such system with a universality proof. Its push splits into two
  half pushes of one sweep each, and with that `(3, 7)` and `(7, 3)` run its
  pop and its push in 21 entries (`T37PQ`, `FH73`); the halt would be the
  22nd (`13x2.md` section 6).
- **The same system on a table from here** moved `(4, 5)` the same day:
  haskallcurry took `T45a'`, the toggle-layout table of `grill/system-4x5.md`
  whose System Z could not be shown universal, swapped the digits its two
  appends write, and had the bit queue in 19 instructions and a halt
  (`4x5-machine.md`). The table had been right; the system was one swap
  away. `after-14x2.md` asks the same of the other cells: the bit queue is
  again one entry short at `(3, 7)` and `(7, 3)`, and tables that do have
  the halt exist there for systems whose universality is open.
- **Other paradigm directions:** changing the intermediate model rather than
  editing tag tables—for example, unary/modular-affine/FRACTRAN-like systems
  (given how compactly Madison's unary `3x+1` machines fit into `(4, 3)`,
  `(3, 4)`, `(7, 2)`, and `(2, 7)`), binary tag systems (e.g., Halava & Salo
  `arXiv:2612.09469` for PCP via binary tag), or finite-tape strongly
  universal 1D CAs.

Running candidate machines and encoders against hundreds of random systems
through `utmost` (or standalone Python scripts under `scripts/`) before
formalizing has caught subtle encoding edge cases early (such as the
single-control-symbol halting entry difference in Neary & Woods's `(5, 5)`).

## Index of notes

**Proved machines & baselines:**
- [`4x5-machine.md`](4x5-machine.md) — `haskallcurry`'s `(4, 5)` machine, its
  origin in `T45a'`, how it works, and the proof here.
- [`13x2.md`](13x2.md) — `haskallcurry`'s `(13, 2)` machine and its parity
  queue; where the state went, the size of the proof upstream, and the
  parity queue at `(7, 3)` and `(3, 7)`: tables for all of it but the halt,
  and a search for the halt at `(7, 3)`.
- [`14x2.md`](14x2.md) (section 7), [`binary14/`](binary14/) — `haskallcurry`'s
  `(14, 2)` machine, what it runs, and the notes of the three proof lanes.
- [`2x13.md`](2x13.md) — `haskallcurry`'s `(2, 13)` machine and Lean proof.
- [`2x14.md`](2x14.md) — ais523's `(2, 14)` machine and 4-link Grill Tag proof.
- [`3x8.md`](3x8.md) — Our `(3, 8)` machine (`G38`, spaced Grill Tag).
- [`8x3.md`](8x3.md) — Our `(8, 3)` machine (`INV`, reversed register + inverted queue).
- [`2x17.md`](2x17.md) — Our `(2, 17)` 2-tag machine (`R17`, paired-use families).
- [`2x18.md`](2x18.md) — Stage invariants of Rogozhin's `(2, 18)`.
- [`baselines.md`](baselines.md), [`notes.md`](notes.md) — Record-holder tables,
  bench findings, and literature notes.

**Attempts below the frontier & paradigm studies:**
- [`after-14x2.md`](after-14x2.md) — What the bit queue of the `(14, 2)` and
  the `(4, 5)` offers `(3, 7)`, `(7, 3)`, `(5, 4)`, `(13, 2)`, `(2, 12)`:
  seven tables with 20 instructions and a halt for systems not yet shown
  universal.
- [`after-2x13.md`](after-2x13.md) — Triage of what the `(2, 13)` blank-as-`q`
  trick and `(7, 2)` `3x+1` machine offer other cells.
- [`grill/`](grill/) — Grill Tag proof notes (`lean-*.md`) and recut logs
  (`recut-*.md`, `system-4x5.md`, `system-5x4.md`, `recut-2x12.md`, `recut-7x3.md`).
- [`3x8-tag.md`](3x8-tag.md), [`4x5.md`](4x5.md), [`14x2.md`](14x2.md)
  (sections 0 to 6), [`2x16.md`](2x16.md), [`design.md`](design.md) —
  Pre-Grill-Tag 2-tag, bi-tag, and nested-production queue explorations.
- [`echo2.md`](echo2.md) — Echo Tag at `n = 2` analysis.
- [`paradigms/README.md`](paradigms/README.md) — Semi-weak vs. standard
  obstructions and unfollowed paradigm leads.
- [`scripts/README.md`](scripts/README.md) — Python invariant checks and
  scratch interpreters.
