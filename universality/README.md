# Standard Universality Frontier (Upper Staircase)

Goal: push the **standard universal** boundary down-left by constructing
strictly smaller single-tape deterministic UTMs (finite input on a blank tape,
explicit `.halt` transition) and proving universality in Lean 4.

## Formal target (`lean/Utmost/Universality.lean`)

A cell `(m, n)` flips to `U★` when a Lean module under `lean/Universality/`
provides:

1. A concrete machine `U : Utmost.TM m n` (emitted via `utmost lean` and
   pinned to its standard text string).
2. A zero-`sorry` Lean proof of `Utmost.IsStandardUTM U`: a computable encoder
   from arbitrary binary Turing machines `M : TM m' 2` and finite input tapes
   `t : Tape 2` into finite initial tapes `encode M t : Tape n` and start state
   `q0 : Fin m`, such that:
   `Halts U (.running q0 (encode M t)) ↔ Halts M (.running q_init t)`.

The reusable bridge exists for 2-tag systems. `lean/Utmost/CockeMinsky.lean`
translates a binary machine, a start state and a finite tape into a 2-tag
system over `2 + 44 m` symbols and a start word, and proves
`halts_tagSystem_iff`: the system halts on the word exactly when the machine
halts. The translation lands in a normal form (`TwoTag.Normal`: the last
symbol is the only halting symbol, no production is empty, no word on the run
is shorter than two). `TwoTagUTMWitness.toStandardOfNormal` in
`lean/Utmost/TagUniversality.lean` then turns "`U` simulates 2-tag systems in
normal form, through a computable finite encoding" into
`StandardUTMWitness U`. So a universality proof for a machine in Rogozhin's
family only has to simulate tag systems.

The Neary–Woods machines simulate bi-tag systems, and the same bridge exists
for those. `lean/Utmost/BiTag.lean` has the model, following
`src/universal/bitag.rs`. `lean/Utmost/TagToBiTag.lean` translates a 2-tag
system over `k` symbols into a bi-tag system over `k + 1` data and `k + 2`
control symbols, and with Cocke–Minsky a binary machine with `m` states into
one over `3 + 44 m` and `4 + 44 m`; `halts_machineSystem_iff` is the halting
equivalence. The translation lands in `BiTag.Normal`: the last control symbol
is the only halting one and is not the only control symbol, and the word is a
configuration (exactly one control symbol) of at least three symbols.
`BiTagUTMWitness.toStandardOfNormal` in `lean/Utmost/BiTagUniversality.lean`
turns "`U` simulates bi-tag systems in normal form" into
`StandardUTMWitness U`.

A third bridge is for Grill Tag (`lean/Utmost/GrillTag.lean`,
`GrillTagUniversality.lean`): a machine with a `GrillTagUTMWitness`, which
says that from one start state it halts on the tape of a program and word
exactly when the program empties the word, is a `UniformUTMWitness` by
`toUniform`. Under it are the translations from 2-tag systems to Genera Tag
(`TagToGenera.lean`) and from Genera Tag to Grill Tag (`GeneraToGrill.lean`).

A fourth asks for less (`lean/Utmost/GrillTagSpaced.lean`): a
`SpacedGrillWitness` is right only on words in which every `1` is followed
by a `0` and on programs whose weight is a power of two. The translation
meets both (`GeneraToGrill/Pad.lean`), so `SpacedGrillWitness.toUniform`
makes such a machine universal too. A machine on this bridge needs neither
to invert the word nor to pad the program; `(3, 8)` is the first. `(8, 3)`
is the second, and uses only the condition on programs.

The first machine proved this way is Kudlek and Rogozhin's `(3, 9)`:
`lean/Universality/M3N9.lean` gives `M3N9.witness : StandardUTMWitness
M3N9.machine`. Its proof follows the machine's three stages (count the code of
the first symbol, copy the production it selects, restore), each as a sweep
invariant over `lean/Utmost/Sweep.lean`.

The first against the bi-tag bridge is Neary and Woods's `(5, 5)`:
`lean/Universality/M5N5.lean` gives `M5N5.uniformWitness : UniformUTMWitness
M5N5.machine`. Its cycle is count, print, restore, over the same sweep
lemmas. What the other three machines of that paper share with it (the layout
of the encoded system, the numbering of its entries, and the step from cycles
to halting) is in `lean/Utmost/NearyWoods.lean`; `notes.md` says what was
learned.

## Highest-leverage targets

The refereed antichain has stood since 2009. Two machines sit below
Rogozhin's `(2, 18)`: ais523's `(2, 14)` of 2023, on a different
architecture (Grill Tag, a restricted cyclic tag system), posted on Stack
Exchange and proved here in Lean on 2026-12-25 ([`2x14.md`](2x14.md)); and
`(2, 17)`, found here the same day on Rogozhin's design, before we knew of
the first. And on 2026-12-25 a recut of ais523's machine for three states
gave `(3, 8)`, found and proved here ([`3x8.md`](3x8.md)): the first move
of the three-state record since 2002. A second recut the same evening, for
three symbols, gave `(8, 3)` ([`8x3.md`](8x3.md)), below Neary and Woods's
`(9, 3)` of 2009. On 2026-12-26 the two-state corner moved again, and not
by us: haskallcurry's `(2, 13)` is ais523's machine with the register's `q`
as the blank, published with a Lean proof and proved here a second time the
same day ([`2x13.md`](2x13.md)). The antichain now:

| Current record | Product `m·n` | Year & method | Priority targets |
|---|---:|---|---|
| `(2, 13)` | 26 | haskallcurry 2026 (Grill Tag, ais523's machine with the register's `q` as the blank; proved here 2026-12-26, `2x13.md`); before it `(2, 14)`, ais523 2023 (`2x14.md`); on 2-tag systems `(2, 17)`, this repository, and `(2, 18)`, Rogozhin 1996 | **`(2, 12)`** (all 26 entries of the `(2, 13)` are used; one symbol short, `grill/recut-2x12.md`) |
| `(15, 2)` | 30 | Neary & Woods 2009 (bi-tag) | **`(14, 2)` … `(11, 2)`** (binary flagship) |
| `(3, 8)` | 24 | this repository, 2026-12-25 (Grill Tag on spaced words, `3x8.md`); before it `(3, 9)`, Kudlek & Rogozhin 2002 (2-tag) | **`(3, 7)`** (one entry short on this design: the halt) |
| `(8, 3)` | 24 | this repository, 2026-12-25 (Grill Tag, register swept away from the word, `8x3.md`); before it `(9, 3)`, Neary & Woods 2009 (bi-tag) | **`(7, 3)`** (one entry short, the halt: `after-2x13.md`, `grill/recut-7x3.md`) |
| `(5, 5)` | 25 | Neary & Woods 2009 (bi-tag, 22 instr) | **`(5, 4)`** (product 20) |
| `(4, 6)` | 24 | Rogozhin 1996 (2-tag, 22 instr) | **`(4, 5)`** (product 20) |
| `(6, 4)` | 24 | Neary & Woods 2009 (bi-tag) | **`(5, 4)`** (product 20) |

## Strategy notes

- **Co-design the intermediate model with the TM sweep.** Every historical jump
  came from switching the simulated model (direct → 2-tag → bi-tag). Promising
  modern candidates:
  - Variants of **bi-tag** or **binary tag** systems. Halava & Salo,
    `arXiv:2612.09469` (2026-12-06), "The Post Correspondence Problem with Four
    Pairs", announce a new simulation of cyclic tag systems by binary tag
    systems, formalised in Lean. The paper is about PCP, not about small
    universal machines; only its abstract has been read here.
  - **Finite-tape cyclic tag** (looping a finite program segment instead of
    requiring a semi-weak infinite periodic background).
  - **Tiny 2-counter / unary-arithmetic / FRACTRAN-like** machines exploiting
    how compactly small TMs perform modular-affine sweeps.
  - **Strongly universal 1D cellular automata** (no periodic ether needed).
- **Test ruthlessly in Rust before touching Lean.** Every candidate UTM +
  encoder must pass a broad battery of halting and non-halting test programs
  via `utmost` before formalization begins.

See [`baselines.md`](baselines.md) for the exact transition tables of the
current record holders and what each has been checked against, and
[`notes.md`](notes.md) for the literature check, what the bench found, and
where the known constructions have slack.

- [`2x13.md`](2x13.md) — haskallcurry's `(2, 13)` machine (2026): the
  table, the three changes from ais523's `(2, 14)`, what our own attempt at
  the cell lacked, and what was checked here.
- [`after-2x13.md`](after-2x13.md) — what the `(2, 13)` trick and the
  `(7, 2)` `3x+1` machine offer the other cells: no slot at `(3, 7)`,
  `(7, 3)`, `(4, 5)`, `(5, 4)`; `(7, 3)` one entry short by a table from
  another repository; the lead at `(2, 12)`.
- [`3x8.md`](3x8.md) — the `(3, 8)` machine: the table, how it works, why
  it is universal, what has checked it.
- [`8x3.md`](8x3.md) — the `(8, 3)` machine, in the same form.

Attempts below the frontier on 2-tag and bi-tag systems, none of which found
a machine (2026-12-25); each records its designs and the exact point where
each breaks:

- [`3x8-tag.md`](3x8-tag.md) — `(3, 8)` before the machine above: seven designs. Four right-going passes cross
  the same cells, and with three states the restore and one carry want the
  same state.
- [`4x5.md`](4x5.md) — `(4, 5)` and `(5, 4)`: eleven designs, and a
  16-instruction `(4, 5)` skeleton that does everything except print a
  terminator. A second pass (sections A to H) asks what the cheap tables
  compute instead: the skeleton's own system is decidable, the class where
  every marker is a separator is too weak (a wall that nothing passes), and
  two questions stay open (units that are markers, with real constants; the
  single-multiplier map for coprime `u > h ≥ 2`).
- [`design.md`](design.md) — the question across cells: restricting the class
  of systems to the image of our own translation frees no entry in any
  frontier table; a new intermediate system (nested-production queue
  systems, `src/universal/nested.rs`, universal by a tested reduction that is
  not proved) removes the per-production stop and the restore, and the
  saving is spent again on finding the data front; and a queue system has to
  print terminators (section 3.7).
- [`14x2.md`](14x2.md) — `(14, 2)`: an attempt that found no machine. The job
  of each of the 29 instructions of `(15, 2)`, five state merges that fail, and
  a hand argument for why none is spare; the same look at `(9, 3)` and
  `(5, 5)`.
- [`2x16.md`](2x16.md) — `(2, 16)`: an attempt from the `(2, 17)` machine
  that found no machine. A 16-symbol table with 29 instructions is exact on
  single-cell outputs and cannot grow its word; the note has the three
  ways a second output cell fails to fit, and what was not tried.
- [`2x14.md`](2x14.md) — ais523's `(2, 14)` machine (2023), which this
  repository did not find and its literature search missed: what it rests
  on, the links that were run here, the Lean proof, and what its
  architecture offers the other cells. [`grill/`](grill/) has the notes of
  the proof's three links and of the attempts to recut the machine for
  other cells.
- [`2x17.md`](2x17.md) — the `(2, 17)` machine: the designs that failed, the
  family-program encoding that works, and what the Lean proof covers.
- [`2x18.md`](2x18.md) — the stage invariants of Rogozhin's `(2, 18)`, for a
  proof or for a `(2, 17)` attempt.
- [`paradigms/`](paradigms/README.md) — a reasoning pass over new paradigms
  that found no machine. The semi-weak machines of Woods and Neary sit below
  the frontier in every column; the note has why a finite tape bounds them, a
  hand argument that the two free entries of their `(4, 5)` cannot make it
  standard, a layout with the program to the right of the data (an accepted
  appendant is absorbed in place and the program rotates, so nothing is
  restored) with the point where it breaks, and seven avenues that were
  assigned and not explored.

The common obstacle in all three: locating the front of the data after a
clean return, and carrying the bit "unit or terminator" to the end of the
tape. Scripts are in [`scripts/`](scripts/).

## Literature check for `(2, 17)` (2026-12-25)

A web search run through Gemini on 2026-12-25 found no standard universal
machine with 2 states and fewer than 18 symbols, and no other improvement to
the `(states, symbols)` staircase since 2009. It reported opening the
Wikipedia and bbchallenge wiki pages on universal Turing machines (revisions
of 2026-12-15 and 2026-11-20, both still listing `(2, 18)`), Neary and
Woods's 2011 survey (arXiv:1110.2230), and the contents of three
repositories of machine-produced mathematics. The pages were not opened
here, and a negative search cannot rule out work that is not indexed.

Two related lines it reported, also not opened here:

- Lean 4 formalisations of all seven classic machines, `(2, 18)` among them,
  as simulations of tag or bi-tag systems (T. Yokoyama's
  `small-machine-zoo` repository, 2026-12-17), with the reduction from
  Turing machines to those systems left outside Lean.
- Two unrefereed preprints by M. Schroeder (2026-09 and 2026-10) lowering
  the number of instructions of a standard universal machine from 22 to 21
  and 20, at `(5, 5)`, with Lean developments. The `(2, 17)` machine here
  has 33 instructions, so it does not bear on that count.

