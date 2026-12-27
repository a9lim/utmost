# Utmost — Lean 4 formalization

Standalone Lean 4 kernel foundation for `utmost` (no Mathlib, zero `sorry`).
Every theorem may depend at most on the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`; executable deciders (`DecidedBy`) and
UTM encoders (`StandardUTMWitness` / `UniformUTMWitness`) must be computable
(no `noncomputable`, no `Classical.choice` in the witness functions).

## Layout

- `Utmost/TM.lean` — Authoritative single-tape deterministic Turing machine
  model (`Dir`, `Action`, `TM m n`, finite-support zipper `Tape n`, `Config`,
  executable `step` and `run`).
- `Utmost/Halting.lean` — `Halts`, `HaltsFrom`, `HaltsBlank`, composition
  lemmas (`run_halted`, `run_add`), and `not_halts_of_no_halt_trans`.
- `Utmost/Decidability.lean` — `DecidedBy`, `MachineDecidedBy`, and the
  computable `hasHaltTransB` filter for machines with no halting transition.
- `Utmost/Symmetry.lean` — The symmetries `S_m × S_{n-1} × Z_2` of a class:
  state relabeling (`TM.permStates`), symbol relabeling that fixes the blank
  (`TM.permSymbols`), reflection (`TM.reflect`), and their bundle `Symmetry`.
  Each commutes with `step` and `run`, preserves `HaltsFrom`, and carries a
  decider to a decider; `decidedBy_of_representatives` reduces a class to
  orbit representatives.
- `Utmost/Closed.lean` — The two generic halves of a per-machine decision:
  `not_halts_of_invariant` (a step-closed set with no halted configuration)
  and `halts_of_measure` (a well-founded measure that every step lowers).
- `Utmost/Mitm.lean` — Closed regular set certificates: two side automata and
  a marked set of classes, the boolean `Mitm.check`, and its soundness
  `Mitm.not_halts_of_check`. `Mitm.ofTables` is the literal form
  `utmost closed … --lean` emits.
- `Utmost/Rank.lean` — The other half of a per-machine decision: a list of
  `Level`s (weighted automata over a certificate's side automata, with natural
  number matrices) compared lexicographically, the boolean `Rank.check`, and
  `machineDecidedBy_of_rank`: a checked closed set and a checked rank decide
  the machine, by `Rank.decide`, which simulates until the machine halts or
  enters the set. `Level.ofPacked` is the literal form `utmost rank … --lean`
  emits. For a certificate too heavy for one kernel computation both checks
  come in pieces: `Mitm.rightOn`/`leftOn` and `Rank.rightOn`/`leftOn` are the
  checks on a range of pairs of a left state and a right state,
  `Mitm.check_of_pieces` and `Rank.check_of_pieces` put the pieces of a
  partition together, and `Mitm.ofPacked` and `Level.ofPackedRows` are
  literal forms whose reads leave little behind in the kernel's memory.
- `Utmost/Exempt.lean` — A third part for the same certificate, for machines
  with no rank outside any closed set: a set of classes the rank is excused
  from, with a proof supplied per machine that each of its configurations
  halts or enters the closed set. `machineDecidedBy_of_rank_exempt` is the
  assembly and `Rank.decideOfReaches` the decider. `Mitm.marksOfBits` is the
  literal form `utmost rank … --exempt … --lean` emits.
- `Utmost/Blanks.lean` — Tapes that hold the same cells and differ in how many
  blanks their lists spell out (`SameCells`, `Tape.Same`) halt together
  (`haltsFrom_congr`). This is how a statement about a class of a certificate
  becomes one about an explicit tape.
- `Utmost/Cell.lean` — From one machine to a class. Machines are numbered by
  their tables (`TM.code`, `TM.ofCode`); a row of a class table (`Cell.Row`)
  holds if a symmetry lowers the machine's code, or it has no halting
  transition, or a structural family accepts it (`Utmost.Family`;
  `Cell.anyFamily` joins a list of them), or its certificate checks, or a
  decider with a theorem of its own is filed under its code (`Cell.Proved`).
  `Cell.decide` is the decider of the class and `Cell.decidedBy_of_covered`
  its correctness, from kernel checks of the rows in chunks. A chunk names
  the codes of its machines that pass by a theorem and not the theorems, and
  `Cell.filedB` ties those codes to the list of deciders once for the table,
  so that a new theorem leaves every other chunk's check as it was. A chunk is
  checked by one walk of the tree of tables, digit by digit (`Cell.sweep`),
  which leaves a subtree as soon as its first digits show that a symmetry
  lowers every machine in it (`Cell.prunable`). This is what every decidable
  cell reuses.
- `Utmost/Universality.lean` — `Type`-level computable universality witnesses
  (`UniformUTMWitness`, `StandardUTMWitness`) reducing arbitrary finite-tape
  binary Turing machine halting to `U`.
- `Utmost/Simulation.lean` — Many-steps-to-one simulation between two step
  functions: `halts_iff_of_simulation` gives halting equivalence from a
  relation under which each source step is matched by at least one target
  step and halting is matched eventually. `run_eq_iter` and `halts_iff_iter`
  connect it to `run` and `Halts`.
- `Utmost/Sweep.lean` — Following a machine across a stretch of tape: the two
  views `Tape.atR` and `Tape.atL` of the zipper, one lemma per kind of step,
  `run_sweepR` and `run_sweepL` for a run of steps in one state and direction
  (`TM.loops`, `TM.write`), and `Reaches` for chaining them
  (`Reaches.iter_pos_of_ne` turns a chain that ends somewhere else into a
  positive step count). Stated for any `TM m n`.
- `Utmost/Pigeonhole.lean` — `exists_repeat`: among the first `n + 1` values of
  a sequence in `Fin n`, two are equal. No dependencies.
- `Utmost/Position.lean` — The same machines with the head at an integer
  position: `PConf` (a state, a position, a function from `Int` to symbols),
  `PConf.next`, `PConf.iter`, and `HaltsAt M c T` (the run from `c` first
  reaches a halting instruction after `T` steps). `PConf.ofTape` reads a
  zipper as such a configuration, and `PConf.halting_of_run` and
  `PConf.run_of_halting` carry halting between the two models. Also
  reflection (`PConf.reflect`), translation (`PConf.next_shift`), and
  `HaltsAt.no_repeat`: a halting run is never in one configuration twice. For
  arguments about where the head is, which the zipper hides.
- `Utmost/Crossing.lean` — The crossing lemma, for any `m` and `n`: if every
  boundary is crossed at most `C` times in every halting run
  (`Crossing.Bounded M C`), halting is decided by running the machine for a
  number of steps computed from `C` and the tape (`Crossing.decide`,
  `Crossing.machineDecidedBy`). `Crossing.bounded_of_lcross` reduces the
  hypothesis to crossings in one direction, and `Crossing.machineDecidedBy_on`
  allows a bound that depends on the tape. The proof compares the time the
  head spends right of two boundaries with the same crossing sequence
  (`pump`); it does not cut the tape.
- `Utmost/Window.lean` — A test for the hypothesis of the crossing lemma that
  the kernel can run on a machine: `Window.winTest M a b`, for a window of `a`
  cells left of a boundary and `b + 1` right of it, and
  `Window.family a b : Family m n`, the machines for which it or its mirror
  image passes. `Window.cell` is the one-cell test and `Window.radius K` the
  window of `K` cells each side. The test computes a number for every node of
  the window and then checks them (`Window.check`); only the check is proved
  to mean anything (`Window.bounded`).
- `Utmost/TwoTag.lean` — The intermediate model for universality proofs:
  2-tag systems `TwoTag α` (`prod : α → Option (List α)`, `none` for a halting
  symbol) with `step`, `run`, `isHalted`, `Halts`. Also the pass lemmas
  (`Steps.pass_even`, `Steps.pass_odd`) for reading a whole word,
  `TwoTag.relabel` for moving a system to `Fin k`, and the normal form
  `TwoTag.Normal` (last symbol the only halting symbol, no empty production,
  no word shorter than two on the run).
- `Utmost/CockeMinsky.lean` — The computable translation of a binary Turing
  machine `M : TM m 2`, start state `q` and tape `t` into
  `tagSystem M : TwoTag (Fin (2 + 44 m))` and `tagWord M q t`, with
  `halts_tagSystem_iff : (tagSystem M).Halts (tagWord M q t) ↔ HaltsFrom M q t`
  and `normal_tagSystem`.
- `Utmost/TagUniversality.lean` — The bridge a universality proof consumes:
  `TwoTagUTMWitness U C` (a computable encoder under which `U` halts exactly
  when a 2-tag system of the class `C` does) and
  `TwoTagUTMWitness.toStandardOfNormal`, which turns a witness for systems in
  normal form into `StandardUTMWitness U`. `UniformTwoTagUTMWitness` is the
  fixed-start-state version.
- `Utmost/BiTag.lean` — The intermediate model of Neary and Woods's four
  machines: bi-tag systems `BiTag α ε` over data symbols `α` and control
  symbols `ε` (`prod : ε → Option (α → BiTag.Prod α ε)`, `none` for a halting
  control symbol), with `step`, `run`, `isHalted`, `Halts`, following
  `src/universal/bitag.rs`. A word is halted when a halting control symbol is
  at its front; a word that is not a configuration is stuck and never halts.
  Also `Steps.ctl`, the reading of a bi-tag system as a machine with a queue,
  `BiTag.relabel`, and the normal form `BiTag.Normal` (last control symbol the
  only halting one and not the only control symbol, the word a configuration
  of at least three symbols), which every step keeps (`Normal.step`).
- `Utmost/TagToBiTag.lean` — The computable translation of a 2-tag system
  `S : TwoTag (Fin k)` into `biTagSystem S : BiTag (Fin (k + 1)) (Fin (k + 2))`
  and `biTagWord w`, with `halts_biTagSystem_iff` for systems whose
  productions have at most four symbols on runs that never get short, and
  `normal_biTagSystem`. Composed with Cocke–Minsky: `machineSystem M`,
  `machineWord M q t`,
  `halts_machineSystem_iff : (machineSystem M).Halts (machineWord M q t) ↔ HaltsFrom M q t`
  and `normal_machineSystem`. This is not Neary and Woods's route through
  clockwise Turing machines; the file says why.
- `Utmost/BiTagUniversality.lean` — The same bridge for bi-tag systems:
  `BiTagUTMWitness U C` and `BiTagUTMWitness.toStandardOfNormal`, which turns
  a witness for bi-tag systems in normal form into `StandardUTMWitness U`.
  `UniformBiTagUTMWitness` is the fixed-start-state version.
- `Utmost/NearyWoods.lean` — What a proof for any of Neary and Woods's four
  machines shares. The tape layout of their Equation (4) as a row of `e * a`
  entries numbered from the word outwards (`entry`: the production of the
  data symbol `r` for `r < a`, and `P(e_j, a_i)` for `r = a + j * a + i`;
  `table`, `table_split`), so that the run of cells at the front of the word
  names its entry by one number in both cases. `runs`, runs of one symbol
  each closed by a marker. And `halts_iff_of_cycles`: a machine whose cycle
  moves a data symbol to the back, replaces a control symbol and the data
  symbol behind it by their production, and halts on a halting control
  symbol, halts exactly when the system in normal form does.
- `Utmost/FirstVisit.lean` — `FirstVisit.family : Family m n`: the machines
  that can turn from right to left only on a non-blank cell the head has not
  been on before (`FirstVisit.Fresh`, test `freshB`), and their mirror images.
  On a tape with `k` cells right of the head such a machine crosses every
  boundary leftward at most `k + 1` times (`FirstVisit.lcross_le`), and
  `Crossing.machineDecidedBy_on` gives the decider.
- `Utmost/Absorb.lean` — `Absorb.family : Family m n`: the machines whose
  head never comes back once it steps off the cells the tape was given on
  (`Absorb.Soaks M` and the same of the mirror image, test `soaksB`). A
  halting run on a tape of `h` cells takes fewer than `m · h · n ^ h + m`
  steps (`Absorb.time_lt`), and the decider runs the machine that long.
- `Utmost/OneSided.lean` — `OneSided.family : Family m n`: the machines no
  cycle of whose state graph moves the head left on balance, and their mirror
  images (case B1 of `decidability/targets/4x2-structure.md`). The hypothesis
  is a potential on the states (`OneSided.Drift M h`); with one bounded by
  `B` the head is never more than `B` cells left of a cell it was on
  (`never_far`), so every boundary is crossed leftward at most
  `m · (2B + 1) · n ^ (2B + 1)` times before a halt (`lcross_le`), and
  `Crossing.machineDecidedBy` gives the decider. The test `noLeftB` computes a
  candidate potential by relaxation and checks it; only the check is proved
  to mean anything. `lcross_confined` counts the crossings of a boundary in a
  stretch of a run during which the head stays on `w` cells.
- `Utmost/Sustained.lean` — `Sustained.family d : Family m n`, for any depth
  `d`: the machines no cycle of which, among those a run can follow over
  cells it has already visited, moves the head left on balance, and their
  mirror images (case B5 of `decidability/targets/4x2-structure.md`, which
  counts depth 3). A window is the last `d` instructions of a run
  (`windows`, `allowed`, `known`), the hypothesis a potential on windows
  (`Sustained.Pot`). Over a stretch in which the leftmost visited cell does
  not change, the head ends at most `B + d` cells left of where it began
  (`sustain_of_pot`), and from that every boundary is crossed leftward at
  most `2 · m · w · n ^ w` times, `w = 2 (B + d) + 1` (`lcross_le`). The test
  `sustainB M d` relaxes a candidate potential and checks it; only the check
  is proved to mean anything.
- `Utmost/Fenced.lean` — `Fenced.family : Family m n`: the machines whose
  visits to the blank tape beyond the cells they were given do not come back
  or leave that tape blank, on both sides (cases `BlankKept` and `Fenced`, B2
  of `decidability/targets/4x2-structure.md`; `Utmost/Absorb.lean` is the
  case in which no visit comes back). The test `fenceB` follows every state a
  move outward leads to over blank cells (`walk`), and takes a walk that has
  not ended only with a certificate that it never will (`cert`,
  `never_of_cert`). At every time the head is on the given cells the rest of
  the tape is blank (`Good`, `progress`), there are at most `m · h · n ^ h`
  such times in a halting run, and a visit lasts at most `m (m + 3) + 1`
  steps, which bounds the run (`Fenced.time_lt`); the decider runs the
  machine that long.
- `Utmost/Margin.lean` — `Margin.family : Family m n`: the machines for
  which the cells beyond the cells a tape is given on hold, whenever the head
  is not among them, one of finitely many words (case B7 of
  `decidability/targets/4x2-structure.md`, section 10; `Fenced` is the case of
  the empty word alone). A visit beyond is followed on a zipper (`vrun`), and
  `Rep P c q t` ties a configuration to the zipper it holds from the cell `P`
  outward. `Closed M K D ws` (boolean `checkB`): the visit of each word of
  `ws` in each entering state halts within `K` steps, comes back within `K`
  steps with a word of `ws`, or has a certificate `loopB` that it never ends:
  a stretch after which the zipper is the same from a cell at least as far
  out (`never_of_loop`). At every time the head is on the given cells the
  margins hold words of the lists (`Good`, `progress`), which bounds a
  halting run by `(K + 1) · (m · h' · n ^ h' + 1)` steps, `h' = h + 2 D`
  (`time_lt_of_good`); the decider runs the machine that long. The test
  `test W D K` searches for the lists and certificates as
  `examples/structure.rs` does (`find`, not proved) and checks them; only the
  check is proved to mean anything.
- `Utmost/Typed.lean` — `Typed.family : Family m n`: the machines each of
  whose margins holds one of finitely many words, as in `Margin`, or words of
  finitely many types that fix how they answer the head (section 11 of
  `decidability/targets/4x2-structure.md`). A typing is a `Table`: the type
  of a word from its first cell and the type of the rest, the states that
  may enter each type, and the answers. `Consistent` (boolean `consB`) is
  check 1 and `lemma1` what it gives: a visit to a typed word that ends, ends
  as the table says. `Grounded` (boolean `groundB`) is check 2 and `lemma2`
  what both give: such a visit ends unless the table says `never`. A `Side`
  is a margin known through finitely many states with right answers;
  `typedSide` and `marginSide` make one from a typing and from a table of
  `Margin`. `decided_of_sides`: with a side on the left and on the right the
  machine is decided by following a finite system (`arun`) for as many steps
  as it has states. `testC` checks a table or typing given for each side
  (`Cert`), and `decided_of_certs` is the theorem; `familyWith find` is a
  family for any way `find` of getting them. `find` ports the search of
  `examples/structure.rs` and is not proved.
- `Utmost/Pushdown.lean` — `Pushdown.family : Family m n`: the machines every
  left move of which writes a blank, and their mirror images (case B4 of
  `decidability/targets/4x2-structure.md`). The tape left of the head is a
  stack. `ex` follows the machine from a cell until the head moves left of
  it, with the right side given as a number of blank cells and how much of
  the input is still beyond them; `ex_sound`, `ex_complete` and `ex_fuel`
  (fuel `m · n · (a + j + 1)²` is enough) make it a summary of the cell.
  `down` pops the left half of the tape and `bottom` the blank cells below
  it, at most `m · (|S0| + 1)` of them (`bottom_bound`). The decider
  (`Pushdown.decideLeft`) follows the stack; it does not run the machine for
  a number of steps.
- `Utmost/OneInk.lean` — `OneInk.family : Family m n`: the machines every
  instruction of which writes the same symbol (case B3 of
  `decidability/targets/4x2-structure.md`). The visited cells are one block
  of that symbol. `walk` follows the head inside it and `res_add` is the
  traversal lemma: with at least `m - 1` cells of ink ahead, `m!` more
  change nothing. `hop` goes from one step off the ink to the next, similar
  exits (`ESim`: same state, symbol and input left, ink equal or at least
  `m` and congruent modulo `m!`) have similar successors (`hop_sim`), and a
  halting run has fewer than `m + 2 m n (|L| + 1)(|R| + 1) · m!` exits
  (`go_bound`). The decider (`OneInk.decideInk`) follows the exits.
- `Utmost/DeadHalt.lean` — `DeadHalt.family k : Family m n`: the machines
  that cannot read a halting entry once they have executed `k` instructions
  (section 23.4 of `decidability/targets/4x2-structure.md`). `reach` follows
  every sequence of `k` instructions from any state on a zipper of cells of
  which only those the sequence wrote are known; `deadB k M` says none ends
  where a halting entry can be read. `reach_of_run` is the step from a run on
  a tape to the zipper, `no_late_halt` that the last `k` steps of a longer
  run are such a sequence, and `machineDecidedBy` that running `k` steps
  decides the machine. The test and the decider depend on no axiom, the
  theorem on `propext` and `Quot.sound`.
- `Utmost/Paste.lean` — Cut and paste at a crossing sequence, for any
  machine (Lemma P of section 23.3 of the note, which takes it from the
  literature). `cs M S t c` is the list of states in which the run from `c`
  changes side at a cut in its first `t` steps. `paste`: two runs that start
  on one side of a cut and have the same crossing sequence there paste into
  a run, the tape of the first on that side and of the second on the other;
  the paste has, at any cut lying on one side, the crossing sequence of the
  run that side came from. `pump_run`: a run with the same crossing sequence
  at two cuts is still a run when the cells between them are repeated any
  number of times, and `pump_halting`: if it ended on a halting instruction
  it still does. On `PConf`; no family rests on it yet.
- `Utmost/Threshold.lean` — A finite control with a counter that it tests
  only below a threshold `H` and raises by at most `D` a step (`Tame`): the
  decision behind Lemma S2 of section 23.3 of the note, without the machine.
  `halts_within`: a run that halts does so within
  `N · (L₀ + J + H + N · D + 1)` steps, for `N` control states, the counter
  `L₀` at the start and at most `J` after a step from below the threshold.
  `no_halt_of_rise` is the note's event (c); `stretch_le` is the step the
  note's limit argument does not give, a bound on the counter of a halting
  run. No machine is connected to it yet.
- `Utmost/Route.lean` — A `Route` is a test on the table and a decider with
  no proof attached, so that a class decider built from routes depends on no
  axiom the proofs of the families use. `Route.first` answers by the first
  route that accepts a machine, `Route.Core L M` says that `M` is
  irreducible, has a halting transition and is accepted by no route of `L`,
  and `Route.decidedBy_of_core` decides a class from the class one state
  smaller and a decider for that core.
- `Utmost/CellRoute.lean` — The decider of a class table over routes:
  `Cell.decideRoutes` is `Cell.decide` with a list of routes where that takes
  a family, `Route.Matches L fs` says the routes are the families of a list
  in its order, and `Cell.decide_eq_decideRoutes` and `Cell.decidedBy_routes`
  carry the decider and the class theorem over. A class names
  `decideRoutes` as its decider, so that `#print axioms` on it shows none of
  the families' proofs, and its table is still checked against the family.
  It is a module of its own because the chunks of a table import
  `Utmost/Cell.lean`, and Lake checks them again when that changes.
- `Decidability.lean` — Root import for proved decidable cells (`Decidability/M2N3.lean`, `M4N2.lean`, …).
- `Decidability/Samples.lean` — Four emitted non-halting certificates checked
  by `decide +kernel`. They exercise the format; no cell rests on them.
- `Decidability/WindowSamples.lean` — The window test run in the kernel on
  three `(2, 3)` machines: the one-cell window, radius 1 and radius 2. No cell
  rests on it.
- `Decidability/StructureSamples.lean` — The tests of `Utmost.FirstVisit` and
  `Utmost.Absorb` run in the kernel on one `(2, 3)` machine each, and the
  decider of the second on a start that halts and on the blank tape. No cell
  rests on it.
- `Decidability/FamilySamples.lean` — The tests of `Utmost.OneSided`,
  `Utmost.Sustained` (depth 3), `Utmost.Fenced`, `Utmost.Pushdown` and
  `Utmost.OneInk` run in the kernel on one `(4, 2)` machine each, and the
  one-ink decider on the blank tape. No cell rests on it.
- `Decidability/MarginSamples.lean` — The test of `Utmost.Margin` run in the
  kernel on three `(4, 2)` machines, with tables of 4, 19 and 63 words. No
  cell rests on it.
- `Decidability/TypedSamples.lean` — The test of `Utmost.Typed` run in the
  kernel on three `(4, 2)` machines, with typings of 2, 7 and 10 types, and
  for the first the check alone on a typing written out. No cell rests on it.
- `Decidability/M2N3Slow.lean` — The six `(2, 3)` machines whose halting time
  is exponential in the input, each with `slowN_decided : MachineDecidedBy …`
  from a closed set and a rank. Not the cell: that needs every machine.
- `Decidability/M4N2Free.lean` — Three `(4, 2)` machines whose loops need no
  input and that no closed set and rank decide, each with
  `mK_decided : MachineDecidedBy …` from a closed set, an exempt set and a
  rank outside both. The halting of the exempt sets is proved from the
  machines' macro rules. Not the cell.
- `Decidability/OneSymbol.lean` — `OneSymbol.decidedBy`: every class `(m, 1)` is
  decidable, by following the states for `m` steps.
- `Decidability/OneState.lean` — `OneState.decidedBy`: every class `(1, n)` is
  decidable (Hermann 1968). The decider computes how each half of the tape
  answers being entered again and again and takes the half that keeps the head
  first; `decidability/one-state.md` has the argument. `OneState.decide_restrict`
  applies it to a state of any machine that no transition leaves. Neither
  class is in the frontier table.
- `Decidability/M2N2.lean` — The class `(2, 2)`: `Decidability.M2N2.decide` and
  `Decidability.M2N2.decidedBy : DecidedBy decide`. Its table,
  `Decidability/M2N2/Table.lean` and the modules under `Decidability/M2N2/Table/`,
  is emitted by
  `utmost rank 2 2 --lean Decidability.M2N2.Table --lean-root lean --file-chunks 2`
  and is not edited by hand.
- `Decidability/M2N3/Families.lean` — `Decidability.M2N3.families`, the
  structural families the `(2, 3)` table is checked against, and their union
  `Decidability.M2N3.family`. Adding a family is one more entry of that list
  and one more entry of `FAMILIES` in `src/family.rs`.
- `Decidability/M2N3.lean` — The class `(2, 3)`: `Decidability.M2N3.decide`
  and `Decidability.M2N3.decidedBy : DecidedBy decide`, over the table
  `Generated.M2N3.Table`. It is not imported by `Decidability.lean` and not
  part of the default build; see "The class (2, 3)" below.
- `Decidability/M3N2/Families.lean` — `Decidability.M3N2.named`, every
  structural family stated for `(3, 2)` with its name and the measured cost
  of its test, and `Decidability.M3N2.family`, the union of the six the
  table is checked against (the two widest windows cost more than the
  certificates of their machines and are left out).
- `Decidability/M3N2/Routes.lean` — `Decidability.M3N2.routes`, the tests and
  deciders of the table's six families with no proof attached, and
  `routes_match`, which says they are those families in their order.
- `Decidability/M3N2.lean` — The class `(3, 2)`: `Decidability.M3N2.decide`,
  stated over `routes` (`Cell.decideRoutes`) so that its axioms are `propext`
  and `Quot.sound`; `Decidability.M3N2.decidedBy : DecidedBy decide` from the
  table `Generated.M3N2.Table`, which is checked against `family`
  (`Cell.decidedBy_routes`); and `four_of_irreducible`, which hands that
  theorem to `M4N2.decidedBy_of_three`. Not imported by `Decidability.lean`
  and not part of the default build; see "The class (3, 2)" below.
- `Routes.lean` — The executable `routes`: for each machine on standard input
  it prints the first family of `Decidability.M3N2.named` that accepts it, by
  running the Lean tests compiled. The emitter reads its output in place of a
  Rust copy of each test. Not a default target.
- `Decidability/M4N2/Core.lean` — The class `(4, 2)` down to its core.
  `Decidability.M4N2.routes` lists eighteen families that are a test on the
  table, for two symbols, in the order that costs the kernel least
  (one-sided, fenced, one-ink, pushdown, sustained at depth 3, dead-halt at
  depth 20, frontier, absorb, first-visit, one-turn, typed, carry, sweep,
  four windows, and typed with wider bounds), `Decidability.M4N2.Core M` is
  what they and the reduction
  leave, and
  `decidedBy_of_core : DecidedBy d3 → (∀ M, Core M → MachineDecidedBy M (c4 M)) → DecidedBy (decide d3 h3 c4)`.
  `decidedBy_of_cores` assumes the three-state core in place of `(3, 2)`.
  The decider depends on `propext` and `Quot.sound` only. `lake exe cores 4 2`
  (`Cores.lean`) runs the tests of the routes compiled, for counting the
  core: at most 85,809 orbits of `(4, 2)` and exactly 67 of `(3, 2)`
  (section 22 of `decidability/targets/4x2-structure.md`).
- `Utmost/OneTurn.lean`, `Utmost/Carry.lean`, `Utmost/Sweeper.lean` — Three
  families that are routes of that theorem since 2026-12-25: a single left
  instruction, unless it is the loop on a blank writing a 1 in a state
  whose other instruction writes a blank (two symbols; the loop case is
  `Utmost/TurnLoop.lean`); a row of blocks of one to three cells that hands
  a request on in boundedly many ways; a block swept with two cuts carrying
  the same crossing sequence.
  Each has `machineDecidedBy`, a test and a decider free of
  `Classical.choice`, and samples under `Decidability/`
  (`OneTurnSamples.lean`, `CarrySamples.lean`, `SweeperSamples.lean`).
- `Decidability/M4N2/Hard/` — Eight `(4, 2)` machines decided one by one,
  each `decided : MachineDecidedBy machine decider` at `propext` and
  `Quot.sound`: #5, #11, #18, #32, #36 of the list of hardest machines and
  three with a free loop.
- `Utmost/Local.lean` — A closed set given as any Boolean predicate, with
  a proof that every run halts or enters it, decides the machine by
  simulation (`machineDecidedBy_of_stop`); and if the set does not look at
  one side of the head, the proof may take that side blank
  (`reaches_of_blank_right`, `reaches_of_blank_left`).
- `Decidability/M4N2/Docket/` — Machines of the `(4, 2)` core that no
  certificate recipe reached, each with `decided : MachineDecidedBy machine
  decider`: `CounterA`, `CounterB`, `Zigzag1`, `Zigzag8`. `CounterC` is a
  reduction only: decided if the machine halts from one state on a blank
  with blanks to its right (`FrontierHalts`, open).
- `Utmost/Enumerate.lean` — The enumeration a class theorem with a core
  needs: a walk over one least normal form for every orbit of irreducible
  machines with a halting transition, with a proof that it misses none
  (`Enum.decided_of_covered`, any `m` and `n`). A chunk of the walk carries
  one hint a table, a route's place or "certificate", and the kernel
  evaluates that one test. `Decidability/M4N2/CheckRoutes.lean` is the list
  of routes the hints refer to (the routes of the class theorem and a few
  cheaper depths of two of them); `Enum.lean` is the executable that plans
  and emits the chunks (`lake exe enum`).
- `Decidability/M3N2/ByCore.lean` — The class `(3, 2)` a second time,
  through the route theorem: `ByCore.decidedBy : DecidedBy
  (Decidability.M4N2.decide3 c3)`. Not in the default build: `lake build
  M3N2Core` builds it on emitted chunks (`Generated/M3N2Core`, not in the
  repository), three minutes on eight threads; the commands that emit them
  are in section 7 of `decidability/targets/4x2-enumeration.md`. Decider at
  `propext` and `Quot.sound`, theorem adding `Classical.choice`.
- `Decidability/Collatz/M7N2.lean` — not a decidability result: a machine
  with 7 states and 2 symbols whose halting problem on unary inputs is the
  `3x+1` problem (posted by Madison, 2026-12-17; proved here 2026-12-26).
  `Decidability.Collatz.M7N2.halts_iff_collatz`: from state `A` on the
  leftmost cell of `1^n`, `n ≥ 1`, the machine halts if and only if
  `iter collatz k n = 1` for some `k`, with `collatz v = v / 2` for even `v`
  and `3 v + 1` for odd `v`. The proof names three forms of configuration
  (`cS`, `cE`, `cA`), proves the rule that takes each to the next value of
  the shortcut map `T` (`S_even`, `S_odd`, `A_halve`, `E_odd`, `E_even`) and
  the halt at `cS 1` (`S_one`), and puts them together with
  `halts_iff_of_simulation` (`halts_iff`), then passes from `T` to `collatz`
  (`reaches_one_iff`). Imported by `Decidability.lean` so that the default
  build checks it; it is what the table's `C!` at `(7, 2)` rests on. Axioms:
  `propext`, `Quot.sound`.
- `Decidability/Collatz/M5N3.lean`, `M4N4.lean`, `M3N7.lean`, `M2N8.lean`
  — four more machines of the same kind, found here on 2026-12-26, each
  with `halts_iff_collatz : 1 ≤ n → (HaltsFrom machine qA (startTape n) ↔
  ∃ k, iter collatz k n = 1)` for a computable `startTape`. They hold
  `n - 1` in binary (`M5N3`, head on the last digit, a tripling sweep with
  the carry in the state: `carry_sweep`) or in ternary (the other three, a
  halving sweep with the remainder in the state). `Collatz/Ternary.lean`
  has what the ternary three share: digit lists and their value, the
  halving transducer and its identity, one round as arithmetic
  (`val_next`), the sweep and the walk back for any machine and symbol
  coding, and `halts_iff_of_rounds`. `M5N3` also proves its theorem for
  every table that agrees with the machine outside one entry it never
  reads (`halts_iff_collatz_of_agrees`). The map `collatz` and the passage
  from the shortcut map are those of `M7N2`. Axioms: `propext`,
  `Quot.sound`.
- `Decidability/Collatz/M4N3.lean`, `M3N4.lean`, `M2N7.lean` — Madison's
  unary machines at `(4, 3)`, `(3, 4)` and `(2, 7)`, with the start and
  the headline of `M7N2` (`A` on the first cell of `n` ones). `M3N4`: forms `cS` (the
  block of ones) and `cR` (`m` twos with `C` to their right, value
  `m + 1`), a `walk` whose arriving state is the parity, and `odd_loop` /
  `even_loop` for halving and tripling; also proved for every table that
  agrees with the machine outside `(B, 3)`. `M4N3`: forms `cS` and `cQ`
  (`z` blank cells between a lone 1 and the head, value `z + 2`), one
  lemma per rule of `decidability/collatz-unary.md`, and a `Rep` with a
  case for "the value is 1 and the machine has halted". `M2N7`: one form
  `cS` (the block of ones, every value of the orbit), a `bounce` lemma,
  three halving cases, `triple_loop` for the leftward growth, and
  `halts_stray` for the halt on a stranded 5, for every list left of it;
  also proved for every table that agrees outside `(A, 6)`. Axioms:
  `propext`, `Quot.sound`.
- `Universality.lean` — Root import for proved standard UTM cells (`Universality/M2N17.lean`, `M14N2.lean`, …).
- `Universality/M2N14.lean` — ais523's machine with 2 states and 14 symbols
  (2023): `M2N14.uniformWitness : UniformUTMWitness M2N14.machine` (and
  `M2N14.witness`). The machine simulates Grill Tag (`M2N14.grillWitness`;
  `M2N14/Register.lean` for the program register under prefix XOR,
  `M2N14/Machine.lean` for the phases), and Grill Tag simulates binary
  machines through `Utmost/CockeMinsky.lean`, `Utmost/TagToGenera.lean` and
  `Utmost/GeneraToGrill.lean`, composed in
  `Utmost/GrillTagUniversality.lean`. `Utmost/GrillTag.lean` and
  `Utmost/GeneraTag.lean` are the two models.
- `Universality/M2N13.lean` — haskallcurry's machine with 2 states and 13
  symbols (2026): `M2N13.uniformWitness : UniformUTMWitness M2N13.machine`
  (and `M2N13.witness`). It is ais523's machine with the register's `q` as
  the blank, and the proof is that of `M2N14` carried over: it simulates
  Grill Tag (`M2N13.halts_iff`, `M2N13.grillWitness`), with
  `M2N14/Register.lean` used as it stands and `M2N13/Machine.lean` for the
  phases. The one new phase is the left end (`reflect`): blank tape past
  `p^t P P` is read as a `q`, which adds a `p` and turns the head round. The
  kernel evaluates six small runs to their halting step. Their own proof, in
  Lean with Mathlib, is a separate project and was not built here. Axioms:
  `propext`, `Quot.sound`.
- `Universality/M3N8.lean` — a machine with 3 states and 8 symbols, found
  here on 2026-12-25: `M3N8.uniformWitness : UniformUTMWitness M3N8.machine`
  (and `M3N8.witness`). It simulates Grill Tag on spaced words and on
  programs whose weight is a power of two (`M3N8.spacedWitness`, of the form
  `SpacedGrillWitness` in `Utmost/GrillTagSpaced.lean`; `M3N8/Skip.lean` for
  the command string and the word it keeps, `M3N8/Machine.lean` for the
  register pass, the four trips and a run), with the register lemmas of
  `M2N14/Register.lean`. The translation meets both conditions:
  `Utmost/GeneraToGrill/Pad.lean` (`halts_iff_pad`, `spaced_word`), composed
  in `Utmost/GrillTagUniversality.lean` (`SpacedGrillWitness.toUniform`).
- `Universality/M8N3.lean` — a machine with 8 states and 3 symbols, found
  here on 2026-12-25: `M8N3.uniformWitness : UniformUTMWitness M8N3.machine`
  (and `M8N3.witness`). It simulates Grill Tag on every word and on
  programs whose weight is a power of two (`M8N3.halts_iff`, and through it
  `M8N3.spacedWitness`); `M8N3/Program.lean` has the command string,
  `M8N3/Machine.lean` the leftward register pass, the commands and a run.
  It uses the register lemmas of `M2N14/Register.lean` and the register
  size of `M3N8/Skip.lean`, and the same bridge as `M3N8`.
- `Universality/M3N9.lean` — Kudlek and Rogozhin's machine with 3 states and
  9 symbols is a standard universal Turing machine:
  `M3N9.uniformWitness : UniformUTMWitness M3N9.machine` (and `M3N9.witness`,
  the same as a `StandardUTMWitness`). The machine simulates 2-tag systems in
  normal form (`M3N9.halts_iff`), one cycle of three stages per tag step
  (`M3N9.cycleCore`); the module comment gives the code and the invariant of
  each stage. Axioms: `propext`, `Quot.sound`.
- `Universality/M5N5.lean` — Neary and Woods's machine with 5 states and
  5 symbols is a standard universal Turing machine:
  `M5N5.uniformWitness : UniformUTMWitness M5N5.machine` (and `M5N5.witness`).
  The machine simulates bi-tag systems in normal form (`M5N5.halts_iff`), one
  cycle of three stages per step of the system (`M5N5.cycleCore`: count off
  the run at the front of the word, print the entry the count reaches,
  restore); the module comment gives the code and the invariant of each
  stage. Axioms: `propext`, `Quot.sound`.

## Building

```bash
cd lean && lake build
```

builds the default targets `Utmost`, `Decidability` and `Universality`.

## The class (2, 3)

`Decidability.M2N3.decidedBy` rests on a table of about 91,000 certificates:
69 MB of Lean and several CPU-hours of kernel time
([`../decidability/targets/2x3.md`](../decidability/targets/2x3.md) has the
measurements). So the table is emitted and not committed, and it has a Lake
target of its own, `M2N3`, which is not a default target. From the repository
root:

```bash
rm -rf lean/Generated/M2N3
cargo run --release -- rank 2 3 --families frontier,never-left --threads 24 \
    --certs decidability/data/2x3-certs-raised.txt \
    --certs decidability/data/2x3-certs-docket.txt \
    --proved decidability/data/2x3-proved.tsv \
    --proved decidability/data/2x3-proved-docket.tsv \
    --proved decidability/data/2x3-proved-quadratic.tsv \
    --proved decidability/data/2x3-proved-zigzag.tsv \
    --proved decidability/data/2x3-proved-shift.tsv \
    --certs-out target/2x3-certs.txt --out target/2x3-missing.tsv \
    --lean Generated.M2N3.Table --lean-root lean \
    --chunk-certs 64 --chunk-rows 371293 --chunk-weight 150000 \
    --split-weight 150000 --file-chunks 1 \
    --family-term Decidability.M2N3.family \
    --family-import Decidability.M2N3.Families
cd lean && lake build M2N3
```

The first command searches a closed set and a rank for every machine that no
family decides and that has neither a certificate in a `--certs` file nor a
theorem in a `--proved` file, and writes `lean/Generated/M2N3/Table.lean` and
the modules under `lean/Generated/M2N3/Table/` (`.gitignore` leaves
`lean/Generated/` out). `rm -rf lean/Generated/M2N3` comes first because the
emitter refuses to write next to part modules of an earlier layout. Every
machine of the class has one or the other since 2026-12-25, so the command
writes a table of the whole class.

The whole table was built that day on an x86-64 Linux machine with Lean
4.32.2: `lake build M2N3`, 2,667 jobs, no warning, 11.5 CPU-hours of kernel
time over the 2,610 emitted modules (80 minutes of wall time at nine
processes; the slowest module, a piece of a split certificate, took 312
seconds). `Decidability.M2N3.decide` depends on `propext` and `Quot.sound`,
and `Decidability.M2N3.decidedBy : DecidedBy Decidability.M2N3.decide` on
those and `Classical.choice`. The decider runs: evaluated by Lean's
interpreter on the two-state three-symbol busy beaver from the blank tape it
answers `true` and on `1LA2LB0RA_1RA1LA---` from the blank tape `false`,
each in a few seconds, most of it spent on the table. A decider that
passes the audit need not be fast: several families decide by running the
machine up to a bound that is exponential in the width of the input.

A machine decided after the table's chunks were laid out goes in as a
theorem, through a `--proved` file, even when what decides it is an ordinary
certificate: a certificate added through `--certs` can move the boundaries
of every later chunk, and each moved chunk is a module the kernel has to
check again, while a theorem changes only the chunk that holds the machine.
The five certificates found late (`decidability/data/2x3-certs-counters.txt`
and `2x3-certs-noset.txt`) are therefore filed as the modules
`Decidability/M2N3/Docket/*.lean`, each written from its certificate line by
`cargo run --release --example docket -- SPEC --line FILE --lean NAME`, 
`Decidability/M2N3/Quadratic1.lean` is a three-part certificate with a proof
of its own, `Decidability/M2N3/ZigzagOne.lean` a three-part certificate
whose exempt set is settled by a count that never rises
(`Utmost/Descent.lean`), `Decidability/M2N3/Shift1.lean` and `Shift2.lean` three-part certificates
whose exempt set is settled by induction on the tape, and
`Decidability/M2N3/Confined.lean` decides two machines by their margins:
the test of `Utmost/Typed.lean`, which the kernel evaluates on each, finds
and checks a table of margin words for each side. Their decider is
`Typed.decide` and not `Margin.decide`, which is sound too but runs for a
number of steps exponential in the longest word allowed and never returns
in practice.

Besides the few certificates found by hand or at a raised effort, which are
in the two `--certs` files, the search of this command finds 91,095, and
`--certs-out` stores them in `target/2x3-certs.txt` (51 MB): 5,368
CPU-seconds here, about 90 CPU-minutes, and ten minutes of wall time at best,
because four machines take five to six minutes each. The store of 2026-12-25,
from which the table the kernel has checked was emitted, is in the repository
as `decidability/data/2x3-certs.txt.gz` (7.6 MB). To emit from it without
searching, unpack it,

```bash
mkdir -p target && gunzip -c decidability/data/2x3-certs.txt.gz > target/2x3-certs.txt
```

and replace `--certs-out target/2x3-certs.txt` in the command by
`--certs target/2x3-certs.txt --no-search`; that takes seconds, and it writes
the same table file for file (checked on 2026-12-25 against an emission from
the store alone). The second command builds the
table and then `Decidability/M2N3.lean`, whose last two lines print the axioms
of the decider and of the theorem.

The kernel's memory for one `decide +kernel` grows with the weight of the
certificates it checks (`Entry::weight` in `src/cell.rs`), so the layout
bounds it. `--chunk-weight 150000` ends a chunk before its certificates
weigh more than that together, and `--file-chunks 1` gives every chunk a
module, hence a Lean process, of its own. `--split-weight 150000` takes each
certificate heavier than that out of the chunks, 105 of them, into modules of
its own under `lean/Generated/M2N3/Table/Split<code>/`: `Data` holds the
machine, the closed set and the levels, `Shape`, `Closed<k>`, `Right<k>` and
`Left<k>` hold the checks cut into pieces of at most about that weight, one
theorem a piece and eight pieces a module, and `Split<code>.lean` puts them
together into `decided : Utmost.MachineDecidedBy machine decider`, which the
table files in its `proved` list like any machine with a theorem of its own.
Measured on the two largest certificates (203 by 22 and 256 by 21 states), a
piece takes 3 to 15 CPU-seconds and 1.1 to 2.7 GB here; the largest certificate
checked whole was still growing past 23 GB on the build machine.

While some machine has neither a certificate nor a theorem, the first command
writes the certificates and the list `target/2x3-missing.tsv` and stops
without a table. With `--allow-missing` it emits the table all the same: each
chunk that holds such a machine says so in its comment and fails its check,
and every other chunk can be built.

A machine keeps its place in its chunk whether it has a certificate, a
theorem or nothing. A chunk lists the codes of its own machines that pass by
a theorem and does not mention the theorems: those are in
`Table/Proved.lean`, which only `Table.lean` imports, and `Table.filed`
checks once that every code a chunk lists has its decider there. Only
`Table.lean` quotes the command. So after one more line in
`decidability/data/2x3-proved.tsv` the emitter writes the same text for
every module but three, the chunk that holds the machine, `Table/Proved.lean`
and `Table.lean`, and Lake rebuilds those. A certificate added through
`--certs` also changes only its own chunk as long as the chunk stays within
`--chunk-weight`; past that the chunks after it are cut differently and are
checked again. To deliver a certificate without that risk, emit it as a
theorem (`utmost rank <SPEC> --lean NAME` writes the module) and file it in
the `--proved` file.

What goes where when the table changes:

- A certificate found by hand or at a raised effort: one line of
  `decidability/data/2x3-certs-raised.txt`, in the format `--certs-out`
  writes.
- A machine decided by a theorem of its own (any proof of
  `Utmost.MachineDecidedBy M d`): one line of
  `decidability/data/2x3-proved.tsv`, which names the machine, the decider,
  the theorem and its module. The module has to be one Lake can build, under
  `lean/Decidability/` say, and must not import the table.
- A new structural family: one more entry of `Decidability.M2N3.families` in
  `Decidability/M2N3/Families.lean`, one more entry of `FAMILIES` in
  `src/family.rs` with the same test, and its name in `--families`. If the two
  tests ever disagree the proof is not at risk: a machine the Rust test
  accepts and the Lean test does not is a row without a certificate, and its
  chunk fails.

## The class (3, 2)

`Decidability.M3N2.decidedBy` rests on a table of 8,262 certificates, and on
six structural families for the other 145,667 rows
([`../decidability/targets/3x2.md`](../decidability/targets/3x2.md) has the
counts and the measurements). Like the `(2, 3)` table it is emitted and not
committed, under a Lake target of its own, `M3N2`. From the repository root:

```bash
# 1. The rows: the least machine of every orbit with a halting transition.
cargo run --release -- rank 3 2 --no-search --out target/3x2-rows.tsv

# 2. The family that accepts each row, by the Lean tests themselves.
(cd lean && lake build routes &&
    .lake/build/bin/routes 3 2 < ../target/3x2-rows.tsv > ../target/3x2-routes.tsv)

# 3. Certificates for the rows no family of the table accepts, and the table.
R=target/3x2-routes.tsv
rm -rf lean/Generated/M3N2
cargo run --release -- rank 3 2 --threads 24 \
    --families "frontier,reducible@$R,absorb@$R,first-visit@$R,window-cell@$R,window-1@$R" \
    --certs decidability/data/3x2-certs-raised.txt \
    --certs decidability/data/3x2-certs-docket.txt \
    --certs-out target/3x2-certs.txt --out target/3x2-missing.tsv \
    --lean Generated.M3N2.Table --lean-root lean \
    --chunk-certs 64 --chunk-rows 371293 --chunk-weight 150000 --row-weight 40 \
    --split-weight 150000 --file-chunks 1 \
    --family-term Decidability.M3N2.family \
    --family-import Decidability.M3N2.Families

# 4. The kernel.
cd lean && lake build M3N2
```

Step 1 writes the 153,929 rows, one machine a line. Step 2 runs every family
of `Decidability.M3N2.named` on each, compiled, and writes for each machine
some family accepts a line with the machine, the family's name and the cost
of its test in microseconds (95 seconds here in one process; the input can be
cut into parts and the outputs concatenated). Step 3 takes the families from
that file: `NAME@FILE` is the family `NAME` as the lines of `FILE` give it, so
no test is written twice. The list has to be the families of
`Decidability.M3N2.family` in its order, with `frontier` from the emitter's
own copy. The lines of `window-2` and `window-3` in the file are not used:
those 5,655 machines get certificates, which cost the kernel less than the
wide windows. The search takes 3 CPU-minutes for the 8,262 machines, 5 of
them read from the two `--certs` files, and leaves no machine without a
certificate (`target/3x2-missing.tsv` is empty). The store of 2026-12-25,
from which the table the kernel has checked was emitted, is in the repository
as `decidability/data/3x2-certs.txt.gz`. To emit from it without searching,
unpack it,

```bash
mkdir -p target && gunzip -c decidability/data/3x2-certs.txt.gz > target/3x2-certs.txt
```

and replace `--certs-out target/3x2-certs.txt` in step 3 by
`--certs target/3x2-certs.txt --no-search`; that writes the same table file
for file. Step 4 builds the table and then
`Decidability/M3N2.lean`, whose last lines print the axioms of the decider
and of the theorem.

The layout is 401 chunks, each a module of its own, and 28 modules for the 4
certificates over the split weight, 5.5 MB in all. What differs from `(2, 3)`
is `--row-weight 40`. This class has few certificates among many rows, and a
chunk's weight in certificates says little about what the kernel does for it:
the walk over a chunk's codes costs about 2.5 ms for each table it reaches
(11 symmetries are tried at every node), each family test costs what its line
of `named` says, and a row with a certificate first fails all six tests,
0.1 s measured alone and about twice that inside a chunk. Without a bound on
that, a chunk of 64 light certificates
spread over 69,000 codes took 90 CPU-seconds and 24 GB here. So the emitter
counts all of it in the weight that `--chunk-weight` bounds: 40 for every
table the walk reaches (it walks the tree as `Cell.sweep` does), and for each
family read from a file the cost of its test on every row it is tried on,
twice that where it fails, at one unit for 50 microseconds. The comment of a
chunk gives both weights. Measured here on ten chunks drawn at random and the
one with the most certificates, each of weight near 150,000: 10 to 14
CPU-seconds and 3.0 to 3.5 GB each, whatever the mix of certificates, tests
and walk. The four split certificates build
in 67 CPU-seconds together, 4.1 GB at most. The table's total weight is
5.8 × 10⁷, which at the sample's 84 microseconds a unit is about 80
CPU-minutes on this machine; that total was a projection.

The whole table was built on 2026-12-25 on an x86-64 Linux machine with
Lean 4.32.2: `lake build M3N2`, 471 jobs, no warning, 1.95 CPU-hours of
kernel time over the 413 emitted modules, eight processes at a time.
`Decidability.M3N2.decide` depends on `propext` and `Quot.sound`, and
`Decidability.M3N2.decidedBy : DecidedBy Decidability.M3N2.decide` on those
and `Classical.choice`.

A machine that gets a certificate or a theorem later goes where it does for
`(2, 3)`: a line of `decidability/data/3x2-certs-raised.txt` or of a
`--proved` file. A family added to `Decidability.M3N2.family` goes into
`named` with its cost, and its name into `--families` as `NAME@$R` at the
same place in the list, after running step 2 again.
