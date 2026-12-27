# Current state and open docket

Single authority for `utmost`'s live frontier antichains, formal verification
status, and ordered next targets. `README.md` carries the public table and repo
map; direction-specific notes live in `decidability/` and `universality/`.

Last updated: 2026-12-26.

## Frontier summary

### Decidable antichain (lower staircase — arbitrary finite inputs)

- **Literature proven:** `(1, n)` (Hermann 1968), `(m, 1)` (trivial), `(2, 2)`
  (Pavlotskaya 1973; Kudlek 1996), `(3, 2)` (Pavlotskaya 1978).
- **Literature claimed (unpublished proof):** `(2, 3)` with a halting transition
  (Pavlotskaya 1973). Proved here on 2026-12-25, below.
- **Lean-verified in this repo:** `(2, 3)` (2026-12-25):
  `Decidability.M2N3.decidedBy : DecidedBy Decidability.M2N3.decide`
  (`lean/Decidability/M2N3.lean`); the decider's axioms are `propext` and
  `Quot.sound`, the theorem's those and `Classical.choice`. Of the 230,599
  symmetry orbits with a halting instruction, 139,471 pass by two families
  (`frontier` 74,376, `never-left` 65,095), 91,117 by a closed set and a rank
  (91,006 in 1,813 chunks, 111 too heavy for one check and cut into pieces),
  and 11 by a theorem of their own (`decidability/data/2x3-proved-*.tsv`).
  The table is 71 MB of emitted Lean in 2,037 files, not committed; the
  certificates are (`decidability/data/2x3-certs.txt.gz`). Built by
  `lake build M2N3` on jobe (Lean 4.32.2, x86-64 Linux): 2,667 jobs, no
  warning, 11.5 CPU-hours of kernel time, 80 minutes of wall time at nine
  processes. No proof of this cell had been published; this one has been
  checked by the kernel and read by nobody.
  `(3, 2)` (2026-12-25):
  `Decidability.M3N2.decidedBy : DecidedBy Decidability.M3N2.decide`
  (`lean/Decidability/M3N2.lean`), same axioms. 153,929 orbits: 145,667 by
  six families (`frontier` 66,705, `reducible` 69,432, `absorb` 592,
  `first-visit` 1,976, `window-cell` 654, `window-1` 6,308) and 8,262 by a
  closed set and a rank. 5.6 MB of emitted Lean, certificates in
  `decidability/data/3x2-certs.txt.gz`; `lake build M3N2`, 471 jobs, no
  warning, 2 CPU-hours. The result is Pavlotskaya's (1978).
  Both tables are outside the default `lake build`, as Lake targets of
  their own, emitted by the commands in `lean/README.md`. That reading of
  the "`lake build` is the bar" rule was Claude's call on 2026-12-25, made
  while a9 was away; `AGENTS.md` records it.
  `(2, 2)` (2026-12-25):
  `Decidability.M2N2.decidedBy : DecidedBy Decidability.M2N2.decide`
  (`lean/Decidability/M2N2.lean`), axioms `propext` and `Quot.sound`. The
  proof is a table: the kernel evaluates one row for each of the `9^4 = 6561`
  machine codes, and a row passes if the machine has no halting transition,
  or a symmetry takes it to a smaller code, or its closed set and rank check
  (625 certificates, emitted by `utmost rank 2 2 --lean …`). The assembly,
  `lean/Utmost/Cell.lean`, is generic in the class. Also the two families
  outside the table, `(1, n)` for every `n` (`Utmost.OneState.decidedBy`) and `(m, 1)` for every
  `m` (`Utmost.OneSymbol.decidedBy`), each with an axiom-free computable
  decider (2026-12-25; the one-state proof uses `Classical.choice`, in proofs
  only). The one-state argument was worked out here, not taken from Hermann:
  a half-tape answers the head by counting how often it hands it back, and
  the blank half-tape's count is read off a walk over the symbols
  (`decidability/one-state.md`). `OneState.decide_restrict` carries it to any
  machine from a state that is never left. Single machines: the six slow
  `(2, 3)` machines, each decided on every state and finite tape
  (`lean/Decidability/M2N3Slow.lean`).

### Standard universal antichain (upper staircase — finite input on blank tape)

- **Found and Lean-verified in this repo:** `(3, 8)` (2026-12-25). The
  machine
  `0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB`
  (22 instructions, one halt, one entry never read) is a standard universal
  machine: `Utmost.M3N8.uniformWitness : UniformUTMWitness M3N8.machine`
  and `M3N8.witness` (`lean/Universality/M3N8.lean`; axioms `propext`,
  `Quot.sound`, no `Classical.choice`; the encoder is computable). It
  replaces `(3, 9)` (Kudlek and Rogozhin 2002) on the antichain: the first
  move of the three-state record since then, and the first cell this
  repository has moved below everything known. `universality/3x8.md` is the
  account.

  It is a recut of ais523's `(2, 14)` (next item) for three states: his
  program register and Grill Tag, with two changes to what the machine is
  asked to do. A translated word is spaced (every 1 is followed by a 0),
  so the machine keeps one cell for the pair `1 0` and never inverts; and
  run 1 of a translated program is never read on a 1, so the translation
  lengthens it until the program's weight is a power of two and the machine
  never pads. `Utmost/GrillTagSpaced.lean` states the weaker job
  (`SpacedGrillWitness`), `Utmost/GeneraToGrill/Pad.lean` proves the two
  facts (`spaced_word`, `halts_iff_pad`), and
  `Utmost/GrillTagUniversality.lean` composes them
  (`SpacedGrillWitness.toUniform`), so a second machine of this kind needs
  its own simulation proof and nothing else.

  How it was found: a9 asked for recuts of the `(2, 14)` for other cells. A
  lane on four and five states found no machine but worked out the
  three-state register, why padding is forced, and that translated programs
  have unread runs. A lane on three states used those, was told that a
  machine right on programs of power-of-two size would count, and found the
  pairing of `1 0` itself. Both were Claude agents; the proof was two more,
  one for the machine and one for the bridge, twelve and ten minutes.

  What has checked it: the Lean kernel (the default `lake build`, 135 jobs,
  no warning, on the Mac and again from scratch in a fresh clone of commit
  `9b25e2c` on jobe, x86-64 Linux, 8 CPU-minutes, where
  `#print axioms Utmost.M3N8.witness` gives `propext` and `Quot.sound`).
  Before the proof, the lane's test (615 systems, 800 more
  once), a test written separately from the table string and the Lean model
  (1,000 random systems, 126,000 dequeues, every halt at the halting
  entry), and the two facts on six translated programs. The Lean encoder
  gives the tapes and step counts of that separate simulator on the four
  examples the kernel evaluates. No end-to-end run from a Turing machine is
  possible: for the one-state machine that halts at once the register is
  2²⁷ cells. No person has read the proof.

- **Found and Lean-verified in this repo:** `(8, 3)` (2026-12-25). The
  machine
  `0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH`
  (23 instructions and one halt, every entry used) is a standard universal
  machine: `Utmost.M8N3.uniformWitness : UniformUTMWitness M8N3.machine`
  and `M8N3.witness` (`lean/Universality/M8N3.lean`; axioms `propext`,
  `Quot.sound`, no `Classical.choice`; the encoder is computable). It
  replaces `(9, 3)` (Neary and Woods 2009) on the antichain.
  `universality/8x3.md` is the account.

  It is the second recut of the day and stands on the first: ais523's
  register and Grill Tag, programs of power-of-two weight with no padding,
  and a late 0 in the queue. Its own part is the layout. The register is
  swept away from the word, so the cells already read are zeros at the end
  where the sweep starts and cost no entry; the queue is Grill Tag's own,
  one cell for each cell, with the bits inverted, so that the entry that
  turns the separator into garbage also writes the first cell of a pair.
  It is right on every word (`M8N3.halts_iff`), so of the two conditions
  of `SpacedGrillWitness` it needs only the one on programs.

  How it was found: the lane on few symbols had been stopped by a
  safeguard in the afternoon with one count (12 states); a9 asked for it
  again after `(3, 8)`. The second agent recounted under the two changes,
  ran a nine-state design on the reversed layout of the first
  four-and-five-state lane, and found the inversion while looking for the
  one entry it was over: 38 minutes. The proof was another agent, ten
  minutes, 873 lines, on the pattern of `M3N8`.

  What has checked it: the Lean kernel (the default `lake build`, 138
  jobs, no warning, on the Mac and again from scratch in a fresh clone of
  commit `89f79e3` on jobe, x86-64 Linux, 8 CPU-minutes, where
  `#print axioms Utmost.M8N3.witness` gives `propext` and `Quot.sound`).
  Before the proof, the lane's tests, rerun (618
  systems and 8 long programs; all 8,757 systems of weight up to 8 on
  words of up to 5 cells; 120 systems on the Rust engine from another
  start), and a test written separately from the table string and the
  definition of Grill Tag (4,372 systems, 167,000 moves, every entry
  reached, the halt only at `(E0, _)`; three tables with one entry changed
  all fail it). The Lean encoder gives the tapes and step counts of that
  separate simulator on the five examples the kernel evaluates. A search
  through Gemini reports nothing earlier in the cell (below). No person
  has read the proof.

- **Lean-verified in this repo, machine by haskallcurry:** `(2, 13)`
  (2026-12-26). The machine
  `cRBaLB3LA2RA6RA7RA8LA9LA7RA6RA1LAcLAbLA_1LA7RB2LA2RB2LB2RA4LB5LB7RB6RB---0RAbRB`
  (symbols `q o < > i I a A x X e p P`, `q` the blank; 25 instructions and
  one halt, every entry used) is a standard universal machine:
  `Utmost.M2N13.uniformWitness : UniformUTMWitness M2N13.machine` and
  `M2N13.witness` (`lean/Universality/M2N13.lean`; axioms `propext`,
  `Quot.sound`; the encoder is computable). It is on the antichain in place
  of `(2, 14)`. `universality/2x13.md` is the account.

  The machine is from the GitHub repository `haskallcurry/UTMs` (commits
  dated 2026-12-27 +0200), which gives it with a proof in Lean 4 and
  Mathlib; a9 pointed at it on 2026-12-26. It is ais523's `(2, 14)` with one
  symbol saved. The blank is the register's `q`, so the entry that pays an
  owed `P` also turns the head at the left end, which grows by a cell at
  every visit and needs no mark; that frees `e`, which becomes the mark
  behind a word at rest and carries the halt; and `(B, q)`, dead before, is
  the far end of a word being extended. This is the entry `D6` lacked on
  2026-12-25 (docket item 4): the note of that lane names a register without
  the dead `(1, e)` as a place to look, and it was not followed.

  What has checked it: the Lean kernel, on a proof that is not theirs (the
  default `lake build`, 141 jobs, no warning, on the Mac). It is the proof
  of `M2N14.lean` carried over with one new lemma for the left end
  (`M2N13.reflect`), written by a Claude agent in nine minutes; the register
  file is used as it stands. Before the proof, a test written from the
  table and the tape layout: 600 random systems, 15,755 comparisons of the
  word with a Grill Tag reference, 380 halts each at the step the reference
  empties, all 26 entries reached, and the source's example at its stated
  2,488 steps. The kernel evaluates six small runs to their exact halting
  step. A fresh clone at commit `1f4d48e` on jobe (x86-64 Linux, Lean
  4.32.2) builds from scratch, 141 jobs, no warning, 8.6 CPU-minutes, and
  prints the same axioms. Not done: their project was not built here, so
  this says nothing about whether their proof checks. No person has read
  the proof.

- **Lean-verified in this repo, machine and argument by ais523:** `(2, 14)`
  (2026-12-25). The machine
  `1LA0LB3LA2RA6RA7RA8LA9LA7RA6RAaRBcLAbLAcRB_---7RA2LA2RB2LB2RA4LB5LB7RB6RB---dRAbRB---`
  (25 instructions and one halt) is a standard universal machine:
  `Utmost.M2N14.uniformWitness : UniformUTMWitness M2N14.machine` and
  `M2N14.witness` (`lean/Universality/M2N14.lean`; axioms `propext`,
  `Quot.sound`, no `Classical.choice` anywhere; the encoder is computable).
  It was on the antichain for a day, three symbols below `(2, 17)`, until
  `(2, 13)` (above).

  The machine is ais523's, posted 2023-09-27 as an answer on Code Golf Stack
  Exchange (<https://codegolf.stackexchange.com/a/265539>); a9 pointed at it
  on 2026-12-25, after the search of that day had missed it. It simulates
  Grill Tag, cyclic tag with appendants `0`, `010`, `01010`, …, halting on
  the empty word. The argument that Grill Tag is universal is ais523's too
  (<https://esolangs.org/wiki/Grill_Tag>), through an intermediate system,
  Genera Tag. As far as we know none of it had been refereed or formalised.
  The Lean proof follows it in four links:

  1. binary machines to 2-tag systems (`Utmost/CockeMinsky.lean`, here
     since 2026-12-24);
  2. 2-tag systems to Genera Tag with positions modulo 2 and productions of
     length two (`Utmost/TagToGenera.lean`: `halts_cockeMinsky`,
     `normal_cockeMinsky`). The wiki has a few sentences for this step; the
     construction (a binary tree per production, read over `depth`
     generations) and the invariant that a pass of a Cocke–Minsky word
     reads at most one halting symbol were worked out here;
  3. Genera Tag to Grill Tag (`Utmost/GeneraToGrill.lean`: `halts_iff`),
     with the wiki's numbers. One slip in its prose (`a − 2` for `a − 4`)
     does not affect the construction;
  4. Grill Tag to the machine (`Universality/M2N14.lean`: `grillWitness`),
     with the encoding of the answer.

  `Utmost/GrillTagUniversality.lean` composes 1 to 3
  (`GrillTag.halts_ofMachine`) and turns any machine that simulates Grill
  Tag from one start state into a `UniformUTMWitness`
  (`GrillTagUTMWitness.toUniform`), so a second machine on this
  architecture needs link 4 alone.

  What has checked it: the Lean kernel (the default `lake build`, 130 jobs,
  no warning, on the Mac and again from scratch in a fresh clone of commit
  `1cfa1cc` on jobe, x86-64 Linux, 8 CPU-minutes). Each link was also tested by running it before it was
  proved, with code written from the prose and not from the author's: the
  machine against a Grill Tag reference on 400 random systems, the Genera
  Tag compilation on 170, the tag translation on 1,500 random systems and
  43 Cocke–Minsky ones. The kernel evaluates small cases of links 3 and 4
  (the wiki's example halts at step 7,959). No run from a Turing machine
  end to end is possible: for the one-state machine that halts at once the
  program has 91,336 runs, the word 182,672 bits and the register 2²⁸
  cells. No person has read the proof. `universality/2x14.md` and
  `universality/grill/lean-*.md` are the notes.

  `(2, 17)` keeps its proof and its mark and is no longer minimal: it is the
  smallest two-state machine known on 2-tag systems.
- **Literature proven:** `(15, 2)`, `(9, 3)`, `(6, 4)`, `(5, 5)` (Neary & Woods
  2009, bi-tag), `(4, 6)` (Rogozhin 1996, 2-tag, 22 instructions), `(3, 9)`
  (Kudlek & Rogozhin 2002, 2-tag), `(2, 18)` (Rogozhin 1996, 2-tag).
- **Found and Lean-verified in this repo:** `(2, 17)` (2026-12-25). The machine
  `gLAgLA4RA1RA3LA7RA9RA5LA5RA8LA8LB2LBdRAeLAfRB---0RA_2LB0RB0RB4RB1LBaRA7RB6LB9RB6LB5RAdRBdRBcLBgRBgLAbLB`
  is a standard universal machine: `Utmost.M2N17.uniformWitness :
  UniformUTMWitness M2N17.machine` and `M2N17.witness`
  (`lean/Universality/M2N17.lean`; axioms `propext`, `Quot.sound`; the encoder
  is computable). It is Rogozhin's `(2, 18)` machine without the symbol `b3`:
  33 instructions and one halt. Without `b3` each use of a production leaves
  its terminator's far cell toggled, and a count cannot cross a toggled
  terminator. The table is not repaired; the encoding is. Several addresses
  share one terminator (a family), and every 2-tag system in normal form is
  compiled (`M2N17.compile`) to a program in which a family below the top one
  is read twice in a row or not at all, so that its terminator is always
  restored before a count has to cross it. `transformSpec` proves the
  compiled program makes only such steps and halts exactly when the tag
  system does; `machineSpec` proves the machine halts on a program's tape
  exactly when the program does. The cost is that every tag step leaves a few
  inert symbols in the word, so the word grows with the length of the run.

  What has checked it: the Lean kernel (a build from scratch in a fresh
  clone, then again on `main`), and one end-to-end test independent of the
  proof's author, thirteen small tag systems in normal form through the Lean
  encoder and a separate simulator (eight halting ones halt at the halting
  entry after 0.5 to 6.2 million steps; five that cycle do not halt in
  3 × 10⁹ steps). No person has read the proof. `universality/2x17.md` is the
  design log, including the designs that failed. A literature search through
  Gemini the same day found no two-state standard universal machine below
  18 symbols (`universality/README.md`, "Literature check"); its pages were
  not opened here. It was wrong: see `(2, 14)` above.

  A second search through Gemini on the evening of 2026-12-25 was pointed at
  the places the first one missed (esolangs.org with the backlinks of Grill
  Tag and Genera Tag, the Stack Exchange question of the `(2, 14)` answer,
  the bbchallenge wiki and forum, ais523's site, arXiv and Zenodo 2023 to
  2026). It reports no standard universal machine at or below `(3, 8)`,
  `(2, 13)`, `(4, 5)` or `(5, 4)`, and no recut of the Grill Tag machine
  for more states other than a mechanical conversion to `(107, 2)`
  (Salpynx, esolangs, 2024). Its pages were again not opened here, so this
  is a report, not a check. Three things it turned up that this repository
  did not know of and has not read: a `(5, 5)` machine with 20 instructions
  by Michael Schroeder, checked in Lean 4 (Zenodo, October 2026), which
  concerns instruction counts and not cells; a universal 2-tag system with
  six symbols by wraitii (esolangs `UT6`, November 2026); and a cross-post
  of the `(2, 14)` on cstheory.stackexchange.com (answer 53371).

  A third search the same evening, for the `(8, 3)` candidate, asked for
  any standard universal machine with three symbols and eight states or
  fewer, and again for `(14, 2)`, `(5, 4)` and `(4, 5)` and below. It
  reports none, and that the bbchallenge wiki (edited 2026-11-20) and
  Wikipedia still list `(9, 3)`. One thing to know: Watanabe (1972)
  mentions a `(7, 3)` machine with 21 rules whose details Neary and Woods
  could not find; their survey (arXiv 1110.2230, footnote 3) takes it to be
  semi-weakly universal, like his `(5, 4)`. The pages were not opened
  here: a report, not a check.
- **Lean-verified in this repo:** `(3, 9)` (2026-12-24). Kudlek and
  Rogozhin's machine
  `8LA8LA7RA4RA3LA4RA2LB1LC0RA_2LB0RB0RB5LC5LB4RB7RB8LB7RB_6LC1RC---8RA5LC3RC1RA1LC5LB`
  is a standard universal machine: `Utmost.M3N9.witness :
  StandardUTMWitness M3N9.machine`, and with its one start state also
  `UniformUTMWitness` (`lean/Universality/M3N9.lean`; axioms `propext`,
  `Quot.sound`; the encoder is computable). The proof goes through 2-tag
  systems: binary Turing machine halting reduces to 2-tag system halting
  (`lean/Utmost/CockeMinsky.lean`), a machine that simulates 2-tag systems in
  normal form is a standard universal machine
  (`lean/Utmost/TagUniversality.lean`), and `M3N9.halts_iff` is that
  simulation. It needs the normal form: the machine does not finish when the
  word shrinks to the halting symbol alone.

  `(5, 5)` (2026-12-25). Neary and Woods's machine
  `2LA3LA0RB1LA1LA_1LC3RB0RB3RA3RB_2LC4RE2RC1LC1LE_2LC3RD0RD---1LB_---4RC4RA---1LD`
  is a standard universal machine: `Utmost.M5N5.uniformWitness :
  UniformUTMWitness M5N5.machine` and `M5N5.witness`
  (`lean/Universality/M5N5.lean`; axioms `propext`, `Quot.sound`; the encoder
  is computable). The proof goes through bi-tag systems
  (`lean/Utmost/TagToBiTag.lean`, `BiTagUniversality.lean`), and
  `M5N5.halts_iff` is the simulation of a system in `BiTag.Normal`.
  `lean/Utmost/NearyWoods.lean` holds what the four Neary–Woods machines
  share (the layout of the encoded system, runs closed by a marker,
  `halts_iff_of_cycles`). The Lean encoder gives every entry four `δ`; the
  Rust encoder writes the paper's halting entry whole, one `δ` more, when the
  halting symbol is the only control symbol, and that is why the bench saw
  the machine miss the halt there (the difference was checked by running
  copies of both encoders on nine words; the Lean side is proved). For two or
  more control symbols the two encoders agree with the paper.

### Known Collatz-hard strata inside the gap

- **Collatz-like (general inputs):** minimal antichain `(5, 2)`, `(3, 3)`,
  `(2, 4)` (Michel 1993/2004/2014). Every cell in the gap **except `(4, 2)`**
  dominates one of these three.
- **Exact `3x+1` never-halting:** minimal antichain `(10, 2)`, `(5, 3)`,
  `(3, 4)`, `(2, 8)` (Baiocchi; Margenstern; Michel 2014). All four now
  hold or lie above a halting machine (below), and no cell carries this
  mark alone.
- **Exact `3x+1` halting on `2 ↔ 1`:** minimal antichain `(7, 2)`, `(4, 3)`,
  `(3, 4)`, `(2, 7)`, all four Madison's and all proved here on
  2026-12-26. Until that day it was Michel's (2014): `(13, 2)`, `(6, 3)`,
  `(5, 4)`, with `(4, 6)` and `(3, 10)` outside the gap. The cells of the
  gap with no exact `3x+1` machine known are `(5, 2)`, `(6, 2)`, `(3, 3)`,
  `(2, 4)`, `(2, 5)`, `(2, 6)` and `(4, 2)`.
- **`(4, 3)`, `(3, 4)`, `(2, 7)`, Madison's, proved here (2026-12-26).**
  `1LD0RB0RZ_2RC1RC0RB_2LA0RC1LC_1LA1LB1RB`,
  `0RA0RB1LB1RC_3RC2RC1LA---_1LC2RC0LA0RZ` and
  `5RB2RB6LA4LB0RA0RZ---_1LA3RB0RA1LB1LA1RB5RB`. Madison (@madis_sins)
  wrote on X that day that she had machines at `(4, 3)`, `(3, 4)` and
  `(2, 7)` and had not put them up; a9 relayed the post and the three
  tables, with no encoding, start or proof. Each is a theorem
  `halts_iff_collatz : 1 ≤ n → (HaltsFrom machine qA (Tape.ofList
  (replicate n I)) ↔ ∃ k, iter collatz k n = 1)`, the start of her
  `(7, 2)`, in `lean/Decidability/Collatz/M4N3.lean`, `M3N4.lean` and
  `M2N7.lean`; axioms `propext`, `Quot.sound`; in the default build (149
  jobs, no warning, on the Mac). `(4, 3)` and `(2, 7)` go from `c` to
  `C!`, and `(3, 4)`, `(3, 5)`, `(3, 6)` from `C` to `C!`.

  How they work was found here, first by running them from blocks of each
  symbol in each state (only `A` on the first cell of a block of ones
  gives halting times that rise and fall like stopping times), then by
  hand from the tables: `decidability/collatz-unary.md`. Both are unary.
  `(3, 4)` holds `v - 1` as a block of twos; a sweep takes two twos and
  gives one 1 (halving) or, three sweeps at a time, three (tripling), the
  parity being which of two alternating states reaches the left end and
  the count to three a symbol there. `(4, 3)` holds `v - 2` as blank cells
  between a lone 1 and the head. The halt in both is an entry that also
  has another job, meeting an empty block. `(2, 7)` holds `v` itself as
  the block of ones, moves a separator through it one cell a bounce, and
  halts another way: at `v = 1` a 5 is left stranded against the block,
  and 86 steps later, when the block next grows leftward, `A` steps onto
  it. The three proofs went through on the rules as written in that file
  (8.5, 8 and 11 minutes); two of them also show that the one spare entry
  is never read (`halts_iff_collatz_of_agrees`: `(B, 3)` at `(3, 4)`,
  `(A, 6)` at `(2, 7)`), and `(4, 3)` reads all twelve. The kernel
  evaluates the step counts for `n = 1 … 9` in each. No person has read
  the proofs.

  The four machines found here that morning (next item) all lie above
  these. The lane's reasons that `(3, 4)`, `(4, 3)` and `(2, 7)` held
  nothing were about machines that write the number in binary or ternary,
  and were wrong for unary ones.

  One probe below them (`decidability/collatz/near27.py`, 8 s): the
  `(2, 7)` table without its seventh symbol, with `(A, 2)` and up to two
  more entries free, 622,080 tables; none takes every block `v = 2 … 9` to
  the block `T(v)`. That covers only six-symbol tables close to hers that
  show each value as a plain block. How she found the machines is not
  known here.
- **`(5, 3)`, `(4, 4)`, `(3, 7)`, `(2, 8)`, found and proved here
  (2026-12-26), in the morning, before Madison's three above were known
  here.** Nine cells went from `C` to `C!`: `(5, 3)`, `(4, 4)`,
  `(4, 5)`, `(3, 7)` and `(2, 8)` to `(2, 12)`. No cell leaves the gap.

  | cell | table | start for `n` | halt |
  |---|---|---|---|
  | `(5, 3)` | `---0LC0LA_0RE1LB2LC_2RE2LB1LD_1LC1LC2LD_0LA1RE2RE` | `A` on the last digit of `n - 1` in binary | `(A, blank)` |
  | `(4, 4)` | `---0RA0RC2RB_2LD1RB1RC2RB_0LD2RC3RB3RC_0RA1LD2LD3LD` | `A` on the first digit of `n - 1` in ternary | `(A, blank)` |
  | `(3, 7)` | `---1RA2LA1RC5RB3LA4LA_3LA---2RB2RC5RB------_0LA---5RC6RB6RC------` | `A` on a wall, then `n - 1` in ternary | `(A, blank)` |
  | `(2, 8)` | `3LA1RA5RA5RB6RA2LA3LA4LA_0LB---6RB7RA7RB2LB3LA4LA` | `A` on a marker, then `n - 1` in ternary, one digit at least | `(B, marker)` |

  Each has a theorem `halts_iff_collatz : 1 ≤ n → (HaltsFrom machine qA
  (startTape n) ↔ ∃ k, iter collatz k n = 1)` in
  `lean/Decidability/Collatz/M5N3.lean`, `M4N4.lean`, `M3N7.lean`,
  `M2N8.lean` (the ternary three share `Ternary.lean`), with `startTape`
  computable; axioms `propext`, `Quot.sound`; in the default build (146
  jobs, no warning, on the Mac; no build from scratch elsewhere).

  The idea they share: hold `m = n - 1`. Then `m` odd goes to `(m - 1) / 2`
  and `m` even to `3 (m / 2) + 1`, and `n = 1` is the number with no digit
  left, which a machine sees without a test of its own. In ternary one
  sweep to the right halves with the remainder in the state; in binary the
  work is at the low end, one step for an odd `m` and a tripling sweep with
  the carry in the state for an even one. Design notes and what did not
  fit: `decidability/collatz-small.md`.

  How they came about: a design lane (a Claude agent, 42 minutes) asked for
  halting `3x+1` machines below the antichain, after the `(7, 2)` machine
  showed that the halt can be cheap. Checked before the proofs by the
  lane's test (every `n ≤ 3000` and seven large starts) and by one written
  separately from the table strings (every `n ≤ 1500` and five large
  starts): the rest configurations of each run are the orbit of `n` in
  order, and the halt comes right after the last and at the stated entry.
  Then two proof lanes, 10 and 13 minutes; each machine literal is the
  emitter's, and the kernel evaluates the step counts for `n = 1 … 9` and
  27. The `(5, 3)` proof found that one entry, `(B, blank)`, is never read:
  the theorem holds for any table that agrees elsewhere
  (`halts_iff_collatz_of_agrees`). `(4, 4)` has one such entry and `(3, 7)`
  six.

  Not found: `(3, 4)` to `(3, 6)`, `(4, 3)`, `(2, 7)`, `(6, 2)`; the reasons
  in the notes are by hand. `(3, 6)` stops one entry short. Not done: no
  search for earlier machines in these cells; the reading of Michel's
  machines in the notes is from memory. No person has read the proofs.
- **`(7, 2)`, proved here (2026-12-26).** The machine
  `1LE0RB_1RF1RC_1LD0RC_0LE0RA_1LA1LB_0RZ1RG_1LC0RG`, started in `A` on the
  first cell of a block of `n ≥ 1` ones on a blank tape, halts exactly when
  the `3x+1` orbit of `n` reaches 1:
  `Decidability.Collatz.M7N2.halts_iff_collatz`
  (`lean/Decidability/Collatz/M7N2.lean`, in the default build; axioms
  `propext`, `Quot.sound`). It was posted on X by Madison (@madis_sins,
  2026-12-17) as "collatz is in 7 states", reported there as found by Gemini
  with an SMT solver, with no encoding, start state or proof; a9 pointed at
  it on 2026-12-26. The posts were read through Grok and not opened here.
  The machine holds a value as a left block plus twice a right block, in
  three forms; an even value is halved two cells at a time, and an odd one
  trades two cells of the left block for three of the right in a loop that
  moves one cell left each round (`decidability/collatz-7x2.md`). Before the
  proof: a plain run from every `n ≤ 400`, 7.2 × 10⁹ steps, each passing
  through the predicted single blocks and halting at the block of one.
  So `(7, 2)`, `(8, 2)` and `(9, 2)` go from `c` to `C!` and `(10, 2)`,
  `(11, 2)` and `(12, 2)` from `C` to `C!`. No cell leaves the gap; `(5, 2)`
  and `(6, 2)` keep `c`. Michel's machines write numbers in binary and this
  one in unary, which the flag does not ask about. The build from scratch
  on jobe at commit `1f4d48e` (under `(2, 13)` above) covers this theorem
  and prints the same axioms. No person has read the proof.

## Ordered docket

**Plan going forward** (a9, 2026-12-25; supersedes the earlier note below):
three coordinated tracks for future sessions, pairing the nearly finished
`(4, 2)` push with new universality paradigms rather than further surgery on
existing 2-tag / bi-tag tables (which have nearly no instruction slack left;
see `universality/2x16.md`, `3x8-tag.md`, `4x5.md`, `14x2.md`):

1. **Close out `(4, 2)` triage (decidable vs. Collatz-like):** formalize
   `Utmost/Trail.lean` and triage the remaining ≤ 1,250 uncertified core
   machines together with the 9 open docket machines (6 zigzags,
   `CounterC.FrontierHalts`, and the glider; decidability item 3 below).
   Either outcome settles an open frontier question: a Lean proof of `(4, 2)`
   decidability (first new decidable cell since Pavlotskaya 1978), or a
   genuine Collatz-like `(4, 2)` machine with a reachable halt.
2. **Co-design a new intermediate model for `(4, 5)` / `(5, 4)` and
   `(3, 8)`** (`(3, 8)` was closed on 2026-12-25 by the Grill Tag recut, on
   exactly this idea: a system chosen for what a tiny table does cheaply)**:** break the product-24 / 22-instruction floor (into product 20,
   ≤ 19 instructions) or close `(3, 8)` by designing an intermediate model
   around what tiny tables do cheaply, rather than carrying explicit
   terminators and restores. Concrete leads already on the bench:
   - the 16-instruction `(4, 5)` skeleton and the open terminator-free /
     coprime single-multiplier leads in `universality/4x5.md`;
   - the 23-entry `(3, 8)` near-miss and the fixed-length "ring of numbers"
     (2-counter) lead in `universality/3x8-tag.md`;
   - finite-tape binary tag or cyclic tag simulations (e.g., Halava & Salo,
     `arXiv:2612.09469`).
3. **Explore new universality paradigms beyond Rogozhin 2-tag and
   Neary–Woods bi-tag:** pushing past `(2, 17)` or `(15, 2)` hits structural
   role walls in those architectures (`2x16.md` §5, `14x2.md`). Look for
   genuinely different finite-tape architectures — non-restoring sweeps,
   2-counter / unary-register / FRACTRAN-like modular-affine machines, or
   finite-tape strongly universal 1D CA / tag hybrids — that avoid paying
   five symbol forms per letter class at `m = 2`.

4. **The Grill Tag architecture in other cells** (added 2026-12-25).
   `(2, 14)` is proved (above). Its architecture (a program register under
   prefix XOR, no pointer, no restore, no terminators, the command carried
   in the state) is a candidate for tracks 2 and 3: a machine that simulates
   Grill Tag from one start state is universal by
   `GrillTagUTMWitness.toUniform`, so a recut needs a table, an encoder and
   one simulation proof. Attempts at three states, at four and five, and at
   two and three symbols were started the same day; their notes are
   `universality/grill/recut-*.md`. Where they stand:

   - **Three symbols: `(8, 3)`, proved the same evening** (the antichain
     section above). As it stood when found: `INV`,
     `0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH`,
     symbols `_ 0 1`, states `L0 L1 R0 R1 E0 E1 A W`; 23 instructions and
     the halt `(E0, _)`, every entry used
     (`universality/grill/recut-few-symbols.md`, sections 2 to 7; the second
     attempt at this lane, which a9 asked for). `(9, 3)` (Neary and Woods
     2009) is the smallest known. The tape is `_ GER 0^k _ c unread _`: the
     register is swept leftward, and consumed cells become leading zeros of
     the sweep. It keeps Grill Tag's own queue and one more 0, with the
     bits inverted, one tape cell per cell; a run `n` is the commands
     `0^n 1`; command 0 appends a pair `1 0` if the current cell is a 1, and
     command 1 moves on to the next cell and appends the late 0 if the cell
     was a 1. So it uses the first of the two changes only (no padding): it
     is right on every word, and on programs whose command string has
     length `2^m`, which gives a `SpacedGrillWitness` and with it
     universality by the bridge already proved. What has been run: the
     lane's tests (618 systems and 8 long programs; all 8,757 systems of
     weight up to 8 on words of up to 5 cells; 120 systems on the Rust
     engine from another start), rerun by the coordinator; and a test
     written independently by the coordinator from the table string and
     the definition of Grill Tag (4,372 systems, registers of 1 to 64
     cells, 167,000 moves compared, every entry reached, the halt only at
     `(E0, _)`; three tables with one entry changed all fail it). The lane found no route to
     `(7, 3)` (three entries over) and estimates 16 to 18 states for two
     symbols.
   - **Where the architecture stands at the end of 2026-12-25.** Two cells
     moved, `(3, 8)` and `(8, 3)`. The others it was tried on are short by
     a few entries each, on tested tables: `(3, 7)` by one (the halt),
     `(2, 13)` by one (the halt again; the cell has since been reached by
     another's machine, 2026-12-26, in the antichain section), `(7, 3)` by
     three (by one since 2026-12-26, below), `(4, 5)` and
     `(5, 4)` by two or more after three lanes. The lanes' accounts agree
     on why: a grill has odd length, so a machine needs two kinds of
     append, and the halt needs an entry of its own. Three of them ended on
     the same lead, none followed: change the system and not the machine.
     Tables that fill their cell exactly run something close to Grill Tag
     (appendants `(0 1)^n` with no separator, which is a counter; unary
     appendants; a read 1 that changes the next cell instead of appending
     the delimiter), and whether any such system is universal is not
     known. One thing left that is only a proof: the two `(4, 6)` machines
     of the first lane need exactly the programs `SpacedGrillWitness`
     supplies, so `(4, 6)`, which is `U` by Rogozhin and not kernel-checked,
     could be made `U★` by one machine proof. That checks a known cell and
     moves none.
   - **Seven states and three symbols (2026-12-26): one entry short, no
     machine.** `universality/after-2x13.md` section 3 and
     `universality/grill/recut-7x3.md`. A commit in `haskallcurry/UTMs`
     that its author reverted five minutes later gave a seven-state table
     adapted from our `(8, 3)`, with no halt and no claim of one (its claim
     is about entering a cycle):
     `0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_0LF1RD2LG_2LG0RC0LA_0LA1LG2LG`.
     It folds the append state of `INV` into `R0`, which leaves the queue
     over the far blank as it leaves the register over the separator, and
     spends the halt entry on the step back. Tested here twice (600 random
     systems each, by the coordinator and by the lane): the queue is Grill
     Tag's word and one more 0 after every run, and all 21 entries are used
     before the word empties. So this layout lacks exactly the halt, where
     `8x3.md` counted three entries. A design lane then looked for the
     entry (91 minutes) and found none. What it adds: the halt needs no
     look, since nothing in normal operation reads the cells left of the
     register and the head runs out there once the word is empty, so one
     entry unused before the word empties, anywhere in the table, would
     do; and a count by hand that no such entry exists on this tape code
     (register and exits 12, two events at the far end 2, the current cell
     4, the way back 3). No table within one change of the fold, or two
     among its 11 free entries, passes (17,220 and 832,095 tables on 14
     small systems, 6.5 minutes; a check of the count, not a proof). A
     20-instruction table with a halt exists and runs a counter. The
     lane's leads: a register whose appending crosser is not a command
     carrier, or a queue code that `L0` can cross.
   - **Two states and twelve symbols (2026-12-26): one symbol short, no
     machine.** `universality/grill/recut-2x12.md`, a design lane of 140
     minutes. Every Grill Tag design it could build needs 26 entries, which
     is the `(2, 13)`, and twelve symbols give 24. By hand: the register
     takes 5, the letters 12, the marks 4, and the 3 left must hold the far
     end, the halt and whatever starts a crossing in state 0; both letter
     schemes of `recut-2-states.md` need 5. The letters cost 12 because
     the far end has to tell two arrivals apart and the state is all a
     trip carries. The device proposed in `after-2x13.md` section 4 fails:
     the arrival in state 0 leaves a register cell in the word, which
     turns back every later crossing. Run: the bench on the `(2, 13)` (300
     random systems against Grill Tag, 18,348 dequeues, 26 entries used;
     rerun by the coordinator, 25 s), and three probes. A by-product, `J`:
     `2RB2LA1LA4RA3LA4RA5LA4RB6LA7LA---_aLA0RA1RB4RB---5LA9RB8RB------9RB`,
     11 symbols, 18 instructions and a reachable halt, whose queue is
     `(0 1)^N`, a length and nothing else; not a candidate. Leads: the
     register's own symbols as the 1-letter (letters at 6 entries in place
     of 12; the obstacle is that state 0 never passes a register cell), or
     a system with one kind of arrival at the far end, where `J`'s
     skeleton has five entries to spare at twelve symbols.
   - **Four and five states with the devices of `(8, 3)`: no machine.**
     `universality/grill/recut-4-5-inv.md`, the third lane on these cells.
     `P55` at `(5, 5)`, 23 instructions and a halt, agrees with Grill Tag
     on 615 systems and three long programs (rerun); it is right on every
     word, with the queue in its own two symbols and no separator. `D45`
     is `P55` without its fifth state: all 20 entries of `(4, 5)`, no
     halt, and a different system (a 1 at run `n` appends `(0 1)^n`). On
     this layout four states have one crosser where a grill needs two, and
     `(5, 4)` has one spare symbol for two cell values; both arguments are
     by hand.
   - **Two states with the two changes: no machine below 14 symbols.**
     `universality/grill/recut-2-states.md`. `D1`, the `(2, 14)` with skip
     tag and no padding, passes 613 systems (rerun) and is still 14
     symbols. `D6` at 13 symbols agrees with the queue at every read on 206
     systems but has no reachable halt: it uses all 25 entries a two-state
     register leaves live and needs a 26th. Two leads are in the notes.
     One of them, a register without its dead entry, is how the `(2, 13)`
     of haskallcurry does it (2026-12-26, `universality/2x13.md`).
   - **Four and five states with the two changes: 22 entries again.**
     `universality/grill/recut-4-5-skip.md`. `S55` at `(5, 5)`, 22 entries,
     agrees with Grill Tag on 616 systems (rerun); `T45b` fills all 20
     entries of `(4, 5)` and lacks the state that appends the 0 ending each
     grill. `(5, 4)` was argued by hand only.
   - **Four and five states by a change of system (2026-12-26): no
     machine.** `universality/grill/system-4x5.md` and `system-5x4.md`,
     two lanes that asked what the tables that fit the cells run. At
     `(4, 5)`, `T45a'` (19 instructions and a halt) runs a system of its
     own, System Z: every symbol of the word, with each 1 followed by a
     shadow 0, is repeated as many times as the run it meets. It agrees
     with a reference on 409 systems. Z is not shown universal; what
     stands in the way is a volume law (what is appended over a stretch
     of the program does not depend on what was read). At `(5, 4)`, `G74`
     is Grill Tag on four symbols at `(7, 4)` with 23 instructions (400
     systems), and the two tables that fit lack both crossers (`Z18`) or
     run a counter (`PF20`). The account puts Grill Tag on four symbols
     at 24 entries, the same as on three. All rerun by the coordinator.
   - **Four and five states: no machine in `(4, 5)` or `(5, 4)`.** The lane
     built and tested four machines on the architecture, all in cells that
     are universal already: `(4, 7)` with 27 entries and `(5, 6)` with 23,
     which take every program and word, and two at `(4, 6)` with 23 entries
     that take programs whose command string has length `2^m`. Each agrees
     with a Grill Tag reference at every dequeue on 400 random systems
     (rerun by the coordinator). Its accounting puts a complete machine at
     22 entries or more; the target cells have 20. Three things it found
     forced: a second kind of trip (a grill has odd length), padding to a
     power of two (any such sweep has orbits of length `2^m`), and for the
     padding a third gate form or a phase cell.
   - **A route past the padding, not proved.** In a program compiled from
     Genera Tag many runs are never read on a 1 (a probe on six systems; it
     is what the wiki's construction says of the odd runs below 17). Such a
     run can take any length, which pads the command string. So a machine
     without padding would still be universal through a bridge that proves
     one run dead: a change to `GeneraToGrill`, not to the machine. It
     matters most for `(3, 8)`, which has 24 entries where the two `(4, 6)`
     machines use 23. Done the same evening (`GeneraToGrill/Pad.lean`). As
     scoped: the proof of
     `GeneraToGrill.halts_iff` reads the program through three families of
     lemmas only (`runAt_even`, `runAt_shift`, and `runAt_R`, `runAt_L`,
     `runAt_E` at listed odd offsets from 17 up), and none of them mentions
     run 1. A variant of `runs` with run 1 as a free parameter would need
     those lemmas restated and nothing else, and a witness for programs of
     command length `2^m` in place of `GrillTagUTMWitness`.
   - **Few symbols, first attempt: ended early, no machine.** The agent was
     stopped by an API safeguard. Its one number: about 12 states and 34
     entries for the natural three-symbol design, against 8 and 24. The
     second attempt is the `(8, 3)` candidate above.
   - **Three states: `(3, 8)`, proved the same evening** (the antichain
     section above). As it stood when found: `G38`,
     `0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB`,
     symbols `_ 0 1 s t S T W`, start state `A` on the blank left of the
     register; 22 instructions, the halt `(A, W)`, and one entry `(C, _)`
     that is never read (`universality/grill/recut-3-states.md`, second
     attempt; the first wrote nothing). It has no padding and no inversion.
     Its language is "skip tag": a `1` on the tape stands for the pair
     `1 0`, which is sound because in every word Grill Tag appends a `1` is
     followed by a `0`; a run `n` is the command string `0^n 1`. So it is
     right on spaced words and on programs whose command string has length
     `2^m`, which is what `SpacedGrillWitness`
     (`lean/Utmost/GrillTagSpaced.lean`) states, and it is universal only
     through the two facts about compiled programs that the structure's
     comment names. What has been run: the lane's test (615 systems, and 800
     more once), a test written independently by the coordinator from the
     table string and the Lean model (1,000 random systems, 126,000
     dequeues compared, the halt always at `(A, W)`), and a check on six
     compiled programs that the word is spaced and that run 1 lengthened by
     1, 5 or 1,000 gives the same run to the end. Also on record: `G39` at `(3, 9)`, 26 entries,
     every program and word; and `(3, 7)` fails this way by one entry, the
     halt.

The writeup below says a search found no published standard universal
machine under 18 symbols and that `(2, 17)` lowers the two-state record. Both
are wrong since `(2, 14)` and need a9's wording; neither the `.tex` nor the
published page has been changed.

Writeup of the `(2, 17)` discovery and `(2, 3)` proof:
`writeups/frontier.tex` / `writeups/frontier.pdf` (published via
`papers/utmost` at `a9l.im/blog/small-turing-machine-frontier`).

*(Earlier session-end note, 2026-12-25: "let's target the universality
frontier, so (4,5) and (5,4) too" — absorbed into track 2 above, with
`(4, 2)` resumed in track 1.)*

### Decidability (`decidability/`)

Measured 2026-12-24 (`decidability/survey.md`): orbits with a halt transition
under state relabeling, symbol relabeling and reflection, and how many of them
have a start configuration up to the given span that is neither seen to halt
nor shown never to halt (state-graph reachability, cycles, translated cycles,
closed regular sets). This is a survey of small inputs, not a proof about any
class.

| Class | Orbits with a halt | Max span | Open machines |
|---|---:|---:|---:|
| `(2, 2)` | 625 | 10 | 0 |
| `(3, 2)` | 153,929 | 10 | 0 |
| `(2, 3)` | 230,599 | 8 | 0 |
| `(4, 2)` | 55,958,553 | 8 | 44, all since settled by searched side automata (`decidability/data/4x2_open_span8_search.tsv`) |
| `(4, 2)` | 55,958,553 | 10 | 153 (`decidability/data/4x2_open_span10.tsv`) |

The surveys are not being widened: they size a class and point at its hard
machines, and prove nothing about it.

Lean, one machine at a time (`decidability/certificates.md`):

- `Utmost.Mitm.not_halts_of_check`: a closed regular set certificate that
  passes a boolean check contains no halting configuration.
- `Utmost.machineDecidedBy_of_rank`: such a set, with a lexicographic rank
  that passes a second boolean check, decides the machine. The decider
  simulates until the machine halts or enters the set. The set need not be
  all the non-halting configurations, which matters because for four of the
  six slow `(2, 3)` machines the halting set is not regular.
- `lean/Decidability/M2N3Slow.lean`: the six slow `(2, 3)` machines, decided.
- `Utmost.decidedBy_of_representatives`: a class is decided once its symmetry
  orbit representatives are.

- `Utmost.Cell.decidedBy_of_covered`: a class is decided once every machine
  code passes a row check, done by the kernel in chunks. `(2, 2)` is the
  first class to have every row.

1. **First cell, `(2, 2)` (done):** see above. The same table for `(2, 3)` or
   `(3, 2)` was estimated from samples at 8 to 9 CPU-hours of kernel
   time and about 100 MB of emitted Lean (`decidability/README.md`), and in a
   400-orbit sample of `(2, 3)` one machine in about 600 got no closed set at
   the default effort. So the table alone was not the route to those cells;
   it is what is left after the structural arguments.
2. **Close the asterisk, `(2, 3)` (done 2026-12-25, and `(3, 2)` with it;
   the summary is above, and what follows is how it went):** a case split by machine structure with
   one general argument per family, and per-machine certificates only for
   what is left (`decidability/targets/2x3-structure.md`, 2026-12-25). Of the
   230,599 orbits with a halting instruction, two families are theorems in
   Lean and cover 139,471: never two left moves in a row, or never two right
   (`Frontier.machineDecidedBy_either`, any `m` and `n`), and one state that
   cannot reach the other (`NeverLeft.machineDecidedBy`, two states). Four
   of the five further arguments are now theorems too, for any `m` and `n`,
   covering 75,208 more: bounded crossings give a time bound
   (`Crossing.machineDecidedBy`), with the one-cell test and the window test
   as its instances (`Window.machineDecidedBy`), turns only on first visits
   (`FirstVisit.machineDecidedBy`), and blank seas that absorb the head
   (`Absorb.machineDecidedBy`). Their deciders are free of choice; the window
   deciders simulate with a fuel too large to run out in practice, so they
   decide only in principle on machines that do not halt. The Lean tests
   agree with the counting scripts on every machine compared (compiled and
   run natively; not a theorem). The fifth argument (1,177 orbits) is not
   formalised. The residue is 14,743 orbits with no general argument
   (`decidability/structure/residue.txt`): the default search finds a closed
   set and rank for 12,965 of the 13,000 it was run on and no rank for 35
   (`decidability/structure/`), and 1,743 are unsearched. `Utmost.Family` is
   the form in which a family enters a class table.

   The cell is assembled and lacks 33 machines (2026-12-25).
   `Decidability.M2N3.decidedBy : DecidedBy Decidability.M2N3.decide`
   (`lean/Decidability/M2N3.lean`) is stated over an emitted table that is
   not in the repository, as a Lake target of its own (`lake build M2N3`,
   outside the default build; commands in `lean/README.md`). A row of the
   table passes if the machine has no halting transition (374,400 of the
   604,999 least codes), is accepted by a family (139,471, by `Frontier` and
   `NeverLeft`), has a closed set and rank (91,095: the whole search was
   run), or has a decider and theorem of its own filed under its code
   (`Cell.Proved`; none yet). The default and raised searches left 33
   machines with none of these (`decidability/data/2x3-no-certificate.tsv`).
   22 of them now have a certificate over a closed set whose side automata
   are refined by a small labelling automaton (a window of cells next to
   the head, a parity, or the machine's own round count):
   `decidability/data/2x3-certs-docket.txt`, each checked in the kernel on
   its own. The two machines for which no closed set was known have one each now
   (`decidability/data/2x3-certs-noset.txt`): each non-halting set is an
   escape over blanks on one side and a single cycler, and the closed set
   pins one half-tape exactly. The three binary walk-and-sweep counters have certificates too, with
   levels built from the round count and the rest found by a linear program
   (`decidability/docket2x3/counters.py`). The quadratic-time machine `1LB1LA---_2LA0RB1RB` is decided by a
   three-part certificate (`lean/Decidability/M2N3/Quadratic1.lean`): the
   round starts are an exempt set, settled by an induction on a potential
   that falls every round, and the rank covers the rest. The three zigzags are decided too: `---2LB1RB_1LB2RB0RA` by a
   three-part certificate whose exempt set, the visits to the frontier, is
   settled by a count that never rises and falls at each visit
   (`lean/Utmost/Descent.lean`, `Decidability/M2N3/ZigzagOne.lean`), and
   `1LB0LB---_2LA1RB0RB` and `1LB---0LB_2LA2RB0RB` by their margins, the
   family written for `(4, 2)` the same night: the test of
   `lean/Utmost/Typed.lean`, which the kernel evaluates on each, finds a
   table of margin words for each side (`Decidability/M2N3/Confined.lean`;
   their theorems use `Classical.choice`, their deciders do not; the decider
   is `Typed.decide`, which answers at once, and not `Margin.decide`, whose
   step bound is exponential in the longest word allowed). The last two,
   `1LA2LB0RA_1RA1LA---` and `1LA2LB0RA_1RA2LA---`, which shift the tape a
   cell each round, are three-part certificates as well: the round starts
   are exempt and settled by two inductions on the tape
   (`Decidability/M2N3/Shift1.lean`, `Shift2.lean`). The eleven machines
   decided after the table's chunks were laid out are filed as theorems
   (`decidability/data/2x3-proved-*.tsv`), so that only the ten chunks
   holding them had to be checked again. Kernel memory grows with the size of
   a certificate (about 3 GB and 10 to 14 GB per million units of the
   emitter's weight), so 8 certificates of weight 1.5 to 16 million need
   their check split into pieces before a 61 GB machine can run it. The one-state theorem and
   `NeverLeft.decide` no longer mention `Classical.choice`. The full kernel
   check took 11.5 CPU-hours, against an estimate of 7 to 8.
3. **First new decidable cell, `(4, 2)` (open):** the lone open cell in the
   gap with no known Collatz-like machine. The class is too large for a
   table alone (55,958,553 orbits), so the route is structural: families
   first, certificates for what they leave. The case tree is
   `decidability/targets/4x2-structure.md`; the state on 2026-12-25:

   - **One theorem and a core.** `Decidability.M4N2.decidedBy_of_core`
     (`lean/Decidability/M4N2/Core.lean`): `(4, 2)` is decided once `(3, 2)`
     is, which it now is, and every machine of a Lean-defined core is. The
     core is the machines whose states all reach each other, with a halting
     transition, that eighteen tests reject. Under it is
     `decidedBy_of_irreducible` (`lean/Utmost/Reduce.lean`, any `m` and
     `n`), which reduces a class to the class with one state fewer and its
     own strongly connected machines. The decider's axioms are `propext`
     and `Quot.sound`.
   - **The eighteen routes**, each a family proved in Lean for any number
     of states (`lean/Utmost/`), tests and deciders free of
     `Classical.choice`, in the order of the theorem: one-sided, fenced,
     one-ink, pushdown, sustained-3 (the five of the case tree; formalising
     them closed a gap in the hand argument for `Pushdown` and corrected
     the one for `OneInk`), dead-halt-20 (no sequence of 20 instructions
     ends on the halting entry, so the machine halts within 20 steps or
     never), frontier, absorb, first-visit, one-turn (a single left
     instruction, unless it is the loop `δ(q, 0) = (1, L, q)` in a state
     whose other instruction writes a blank; an argument worked out here,
     not taken from Pavlotskaya, and one case short of her theorem), typed
     (the cells beyond the input fall into finitely many types that fix how
     the margin answers the head), carry (one side finite and the other a
     row of blocks of one to three cells in which a request is handed on in
     a bounded number of ways), sweep (a block visited with two cuts that
     carry the same crossing sequence, on one side), four windows, and
     typed again with wider bounds (256 margin words, 64 cells, 16,384
     steps, where the first has 64, 32 and 4,096).
     `one-turn`, `carry` and `sweep` became Lean theorems and routes on
     2026-12-25; formalising `carry` repaired a gap in its hand argument,
     and `sweep` needed a finite certificate where the hand argument
     assumed an endless run. Each Lean test agrees with the counting tool's
     on every orbit of `(3, 2)` and on tens of thousands of `(4, 2)`
     tables. `margin` (`lean/Utmost/Margin.lean`) was a route and is not
     one now: its theorem stands, but its decider runs for more than 2^64
     steps on any input, and `typed` takes every machine it took.
   - **The count** (`lake exe cores 4 2`, the Lean tests compiled). 82.1%
     of the orbits are not strongly connected. Of the 10 million that are,
     the five routes of the tree leave 2,553,502; the first eleven leave
     202,989; `carry` takes 104,734 and `sweep` 11,434, which leaves
     86,821; the windows take none of a sample of 9,182, and the wide
     `typed` takes 1,012. So the Lean core is **at most 85,809** orbits. It
     was about 1.17 million with twelve tests and at most 207,619 with
     fifteen. The three-state core, by the same routes, is exactly 67 (it
     was 275), and `(3, 2)` is decided in any case.
   - **What the 85,809 are**: the 86,821 the first seventeen routes leave,
     less the 1,012 of the wide `typed`. The 86,821 are the counting
     tool's own core of 114,161 less
     what `dead-halt-20` and `sweep` take of it, which leaves 86,715, and
     106 machines with a single left instruction, the loop on a blank whose
     turn writes a blank; by a hand analysis those are deterministic
     pushdown systems (section 3.6 of the note, not proved), and all 106
     have a certificate from the search below, so the class does not need
     that case. Every machine
     of the tool's hand family `Carry` is taken. From a sample of the
     tool's core, about 60% are counters whose requests travel differently
     over a blank and over a one, and about a sixth are sweepers and
     multipliers with deep visits.
   - **Certificates for the core** (`decidability/targets/4x2-docket.md`).
     The search at 5 s a machine, run over the whole core on 2026-12-25
     (11.6 CPU-hours), gives a closed set and a rank to 80,871 of the
     86,821 the first seventeen routes leave, each checked by the Rust
     checker and none yet by the kernel; 5,950 have none (5,407 cut off at
     5 s, 522 with a closed set and no rank, 21 with no closed set). Of
     the 85,809 of the core that is 79,973 with a certificate and 5,836
     without. The store is 160 MB and is not in the
     repository yet. A longer search takes more: of 4,000 machines drawn
     from the tool's core, 3,859 get a closed set and a rank at 30 s. Of the 141 that do not, 128 now
     have a certificate in the same format
     (`decidability/data/4x2-certs-docket.txt.gz`, all read and checked by
     the Rust checker, seven by the kernel): 25 from a longer search, 99
     from a labelling of the closed set chosen from a menu (one to three
     cells next to the head, or run lengths modulo 2, 3 or 4) or a closed
     set rebuilt from the machine's cyclers, 4 from an analysis. 13 have
     none: 8 zigzags, 3 counters, a bouncer and a long glider, none of them
     with a free loop or an irregular halting time as far as they were run.
     Scaled to the core that is about 4,000 machines without an automatic
     certificate, of which the recipe certifies 88% and leaves 200 to 700,
     by kind mostly zigzags and counters. The sample cannot exclude a kind
     rarer than about 90 machines.
   - **The thirteen, 2026-12-25: four decided, nine open.** Two counters
     and two zigzags are decided in Lean
     (`lean/Decidability/M4N2/Docket/CounterA.lean`, `CounterB.lean`,
     `Zigzag1.lean`, `Zigzag8.lean`; deciders at `propext` and
     `Quot.sound`, each agreeing with plain runs on every tape of up to
     seven or eight cells). The counters went by a rank with one whole
     state exempt and an induction on the half-tape that state's pass reads
     once; one zigzag was in `typed` all along with 77 margin words where
     the route allows 64, and the other took a hand proof of 450 lines on
     a new lemma (`lean/Utmost/Local.lean`: a closed set that does not look
     at one side lets that side be taken blank). Open: six zigzags, whose
     trail is a stack of block lengths and not a finite state; the third
     counter, reduced in Lean to one hypothesis (`CounterC.FrontierHalts`:
     it halts from `C` on a blank with blanks to the right), with a
     potential that falls at every visit in 5 million of them and is not
     well-founded; the bouncer; the glider.
   - **A family found on the way, not in Lean: the trail.** Follow the
     machine as a walk over one side and type the tape it leaves behind,
     as `typed` does, but only for the trails the walk makes, with no
     closed set and no rank (`decidability/docket4x2/trail.py`, soundness
     argued by hand, 0 mismatches against runs on 600,000 starts). The
     prototype finds a table for 1,921 of 2,000 machines drawn from the
     core, for 258 of 320 drawn from the 5,950 without a certificate, for
     83 of the 125 docket machines in the core, and for three of the
     thirteen (both counters and the bouncer; no zigzag). Wider bounds for
     `typed`, which the same agent noticed, are the eighteenth route.
   - **The triage, 2026-12-25.** Of the 5,836 core machines without a
     certificate from the 5 s search, the trail prototype (120 types, 3 s
     a side) finds a table for 4,586 and none for 1,250
     (`decidability/data/4x2-core-uncertified.tsv`: one line a machine, a
     `-` on both sides for the 1,250). So the machines that neither a
     quick certificate nor the trail reaches are at most 1,250, before the
     longer search and the recipes of the docket are tried on them; the
     six open zigzags, the third counter and the glider are among them,
     and the bouncer is not.
   - **Where work stopped, 2026-12-25** (a pause, nothing abandoned). (1)
     The trail family in Lean (`lean/Utmost/Trail.lean`: a test, a
     decider, the theorem, a certificate form as `Typed.Cert` has, the
     bouncer as a sample): briefed, not started. (2) The six open
     zigzags in three pairs (4 and 2, 5 and 3, 6 and 7), the hypothesis
     `CounterC.FrontierHalts`, and the glider: briefed, nothing written.
     (3) The class table: branch `enumeration-4x2-wip` on the remote
     (`worktree-agent-ad4ea1847316a3097` locally), three
     commits past the merged enumeration (rows that carry typings and
     tables, certificates and theorems usable for any machine of an
     orbit, groups of chunks, a table with holes) and a last commit that
     is work in progress and was not built. (4) On jobe, the 30 s
     certificate search over the 5,950 was still running; its results
     will be `rank30s.log`, `rank30s.tsv` and `certs30s.txt` beside the
     5 s ones in `~/utmost-scratch/core42/`, and it removes its own
     booking when it ends.
   - **The hardest machines known are all decided.** Of the 34 machines
     the surveys found hardest, 26 have a plain closed set and rank
     (`lean/Decidability/M4N2/Special.lean`, `SpecialLabelled.lean`), three
     have a rank with exempt configurations (`M4N2Free.lean`: they always
     halt after a number of rounds given by a 2-adic or 3-adic valuation,
     and no rank of the plain kind exists), and the last five, #5, #11,
     #18, #32 and #36, have the same with an induction on a half-tape
     (`lean/Decidability/M4N2/Hard/`). So do the four machines found since
     with a free loop (`M4N2FreeMore.free4_decided`, `Hard/Free5..7`); two
     of them halt from every configuration. Theorems and deciders are at
     `propext` and `Quot.sound`, and each of the last eight deciders agrees
     with a plain run on every tape of at most eight cells. No general
     lemma came of the eight: they share a skeleton and each block rule
     (`k ↦ 3k + 1`, `u ↦ 4u/3`, `n ↦ 3n/2`, a binary counter run to its end)
     is the machine's own (section 24 of the note).
   - **What stands between this and the cell.** (a) The 85,809:
     certificates for most, kernel-checked, and for the few hundred the
     recipe leaves a family for each kind or proofs of their own. (b) The enumeration: `Core` is a predicate, so a proof for
     every core machine has to show that every such machine is covered.
     That piece exists since 2026-12-25 (`lean/Utmost/Enumerate.lean`,
     `Enum.decided_of_covered`, any `m` and `n`): the kernel walks one
     least normal form for every orbit of irreducible machines with a
     halting transition, skipping the rest by proof, and for each
     evaluates the one test a hint names, a route or a certificate. It is
     proved out on `(3, 2)`, which is decided a second time through the
     route theorem (`Decidability.M3N2.ByCore.decidedBy : DecidedBy
     (Decidability.M4N2.decide3 c3)`, built by `lake build M3N2Core`: 193
     jobs, 23 CPU-minutes against 1.95 CPU-hours for the table, 0.6 MB of
     emitted Lean against 5.6 MB). The walk reaches 34,904 tables of
     `(3, 2)` and 9,991,252 of `(4, 2)`, the orbit counts found by other
     means. For `(4, 2)` the measured costs give about 180 to 210
     CPU-hours of kernel time as it stands and 60 to 90 once a `typed` row
     carries its typing instead of searching for it; what has to change at
     that scale (rows that carry typings, chunks in groups, heavy
     certificates checked in pieces, certificates for the walk's
     representatives) is listed in
     `decidability/targets/4x2-enumeration.md`. (c)
     The audit: the reduction's decider takes the smaller class's theorem
     as an argument (it searches for the exit from a closed set of states,
     and the theorem is what says the search ends), so a `(4, 2)` decider
     built on the `(3, 2)` table lists that theorem's axioms,
     `Classical.choice` among them. The search is
     `Rank.runUntil` in `decideExit` (`lean/Utmost/Reduce.lean`), which
     runs the cut-off machine until it leaves and takes the proof that it
     does as an argument; there is no step bound to give it instead,
     because a decider returns a boolean. Either the proofs of the smaller
     class lose the axiom, or the audit for this cell is three lines in
     place of one: `Decidability.M4N2.decide`, the `(3, 2)` decider and
     the core decider each at `propext` and `Quot.sound`, the choice
     entering only through the argument of type `DecidedBy d3`, a proof.
     Claude's reading (2026-12-25) is that the second meets the rule as
     written ("only in proofs, never in computable deciders") and that it
     is a9's to say; nothing depends on it until the core is decided. (d) Running time: every decider is computable, and `typed` and
     `carry` answer quickly; `sweep` and `one-turn` run a system up to a
     bound that grows fast with the width of the tape (section 22 of the
     note).
   - **Observations kept from the survey.** The conjecture that four
     states leave no room for a second multiplying class is false as
     stated: `---0LB_1RB1RC_1LA1RD_0LB0LD`, entering `1^n` on its left in
     state `A`, comes back with `1^(5n/3-1)`, `1^((5n+1)/3)` or
     `1^((5n-1)/3)` by `n mod 3` (checked for `n` up to 60). Its halting
     entry cannot be reached after two steps, so it says nothing about the
     halting problem of the class; no machine was seen with two multiplying
     classes and a reachable halt. No machine a margin table decides can
     have a free loop (by hand). Whether any machine has two residue
     classes that both restart without input is still open; the fenced
     candidates are down to 1,381, none of which shows an exchange on a
     probe.

### Standard universality (`universality/`)

1. **Shared Lean universality bridge (done for 2-tag systems):**
   `CockeMinsky.halts_tagSystem_iff` reduces halting of any binary `TM m' 2`
   to halting of a 2-tag system in normal form, and
   `TwoTagUTMWitness.toStandardOfNormal` turns a machine that simulates such
   systems into a `StandardUTMWitness`. The same exists for bi-tag systems,
   which the four Neary–Woods machines simulate:
   `TagToBiTag.halts_machineSystem_iff` reduces binary machine halting to
   bi-tag halting (through the 2-tag normal form, two queue steps per tag
   step), and `BiTagUTMWitness.toStandardOfNormal` composes it
   (`lean/Utmost/BiTag.lean`, `TagToBiTag.lean`, `BiTagUniversality.lean`).
   Its class `BiTag.Normal` asks for at least two control symbols and a word
   of at least three symbols; the bench shows the four machines fail outside
   it, and that they succeed inside it is tested, not proved.
1a. **First kernel-checked universal machine (done, `(3, 9)`):** see above.
   `(2, 18)` is the other frontier machine that takes the same normal form;
   `(4, 6)` accepts only a restricted class of tag systems whose reduction its
   paper omits. `lean/Utmost/Sweep.lean` has the sweep lemmas such a proof
   reuses.
2. **Highest-slack target — `(2, n)` column:** Rogozhin's `(2, 18)` (1996,
   2-tag) sits at state-symbol product 36 vs. 24 at `(4, 6)` and `(6, 4)`.
   `(2, 17)` is done (above). An attempt at `(2, 16)` from that machine
   (2026-12-25, `universality/2x16.md`) found no machine and proved
   nothing. Dropping its seventeenth symbol leaves a 16-symbol table with 29
   instructions that does every cycle right on single-cell outputs (300
   random cases), and is not universal: each read deletes two symbols and
   appends one. Buying a second output cell with the two free entries and
   no symbol fails three ways, each run or argued by hand: the trigger cell
   needs a form of its own or shares one and then works once; the return
   over the program and over the word read the same symbol and must write
   different ones; and any static cell that says "go on" or "stop" is
   restored as a plain cell. That is an argument about this architecture
   (a zigzag count in one state, trips in the other, a mark by a round
   trip), not a lower bound for the cell. Left as guesses: count marks that
   are never undone, a hand-over carried by the word, one-family programs.
3. **Binary column — `(m, 2)`:** beat Neary & Woods's `(15, 2)` (2009, bi-tag,
   product 30) toward `(14, 2)` and below. A first attempt (2026-12-25,
   `universality/14x2.md`) found no `(14, 2)` machine and proved nothing:
   every one of the 29 instructions is used in an ordinary cycle, and no
   discipline on the encoded system makes one dead, which is where this
   differs from `(2, 18) → (2, 17)`. Five merges of states were run and
   fail; the obstruction is argued by hand (the decode needs four leaves,
   and the halt is pinned to the one entry no ordinary configuration
   reaches). The same look at `(9, 3)` and `(5, 5)` found every instruction
   used there too. A by-product, tested on four patterns and not proved:
   the `(15, 2)` table simulates 2-tag systems directly when separators are
   one cell, so its proof could go through `TwoTag`.
   A second attempt (2026-12-26, `universality/grill/recut-2-symbols.md`),
   on Grill Tag with the devices of `(8, 3)`: no machine below 15 states.
   The register needs a marker and a value for every bit (no pair of cells
   can be kept out of it, `14x2.md` 6.1), so sweep, carry and return each
   walk in pairs, ten states before the word is touched. A table of 17
   states and 34 entries, all used, agrees with Grill Tag on 608 systems
   (`scripts/grill/recut-2sym/c1.py`); it is in a cell that is universal
   already. A token program in place of the register counts to 15 at
   best. Left as a guess: a system made for binary cells, in which the
   front letter is the last cell of a sweep toward the word.
   That guess was followed the same day (section 8 there) and gave no
   system. Taken literally it is a prefix XOR over the whole tape with a
   rule for when a cell joins, Pascal's triangle mod 2 on a wedge: a
   consumed letter that stays in the register integrates the command
   stream, so the program never comes round. The XOR at the front letter
   that the guess wanted is already what the letter system does, since it
   is Grill Tag written in differences. A 14-state table does run 1-Echo
   Tag, whose word cannot grow; Echo Tag at `n = 2` is not proved
   universal (esolangs.org, read 2026-12-26). Grill Tag on the chassis of
   `(15, 2)`, with a pointer kept in marks, counts to 18: the walk that
   keeps the marks and the walk that clears them at the end of the
   program are two walks. Three ways to hold a cyclic program in two
   symbols are now costed (register in pairs 17, marks with a pointer 18,
   indexed entries 15), and `(15, 2)` stands.
   Echo Tag at `n = 2` was then taken as a question of its own
   (`universality/echo2.md`): no proof and no construction. On the
   halved queue it is cyclic tag with every production two bits long,
   and a Genera Tag system at every scale; the case of Genera Tag proved
   here cannot be embedded with fewer than three generations to a
   generation, and any table of `k` symbols costs about `log k` more,
   since a block carrying information less than doubles and a position
   code moves a bounded distance a generation. Against the program
   `1001` every queue is static memory, which gives a second route (a
   one-way cellular automaton, checked cell by cell). By the count of
   `recut-2-symbols.md` 8.2 a machine for 2-Echo Tag is 16 states, so a
   proof would not by itself move the column.
4. **Knees of the staircase:** `(3, 9) → (3, 8)` (done 2026-12-25 on the
   Grill Tag architecture, see the antichain section; what follows on
   `(3, 8)` is the earlier work on 2-tag systems),
   `(9, 3) → (8, 3)` (done the same evening on the same architecture), and
   breaking the product-24 / 22-instruction floor with
   `(4, 5)` or `(5, 4)` (product 20). A third attempt at `(3, 8)` (2026-12-25,
   `universality/3x8-tag.md`, T1 to T9) found no machine and proved nothing. The
   `(2, 17)` move does not apply to `(3, 9)`: no symbol there is used only
   to restore. A new core does the count, both carries and the dispatch in
   16 entries on six symbols, against 24 in `(3, 9)` (one cycle run on 2,775
   random programs), but all three states are then spent on passes that
   write on every marker, and the way back to the data front needs a fourth.
   A 23-entry table on eight symbols does a whole cycle when one cell is
   placed by hand each cycle (run on 2,887 random tapes); nothing in the
   machine can supply that cell, since every entry on the blank moves left.
   The note ends with the three things any one of which would make it a
   machine.
