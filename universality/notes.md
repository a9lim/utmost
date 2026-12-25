# Notes on the universal side

Working notes from the first pass on this frontier, 2026-12-24. Each claim is
marked by how it is known: **run** (checked by running code in this
repository), **read** (read in a source that was opened, not otherwise
checked), **search** (a search tool's summary, not opened), or **guess**.

## State of the art

- **The frontier has not moved since 2009** (search, plus the sources below).
  The seven cells are still `(15,2)`, `(9,3)`, `(6,4)`, `(5,5)` (Neary and
  Woods 2009), `(4,6)`, `(2,18)` (Rogozhin 1996) and `(3,9)` (Kudlek and
  Rogozhin 2002). A web search on 2026-12-24 found no claim of a standard
  universal machine in a smaller cell; BusyBeaverWiki's "Universal Turing
  Machine" page was reported as last edited 2026-11-20 with the same seven.
  That page was not opened here: fetching it with `curl` hits a bot trap.
- **Fewer instructions at `(5,5)`** (read). M. Schroeder posted two
  unrefereed, AI-assisted papers with Lean companions:
  a 21-instruction `(5,5)` machine (2026-09-25,
  <https://michaelschroeder.ai/research/U21/main.pdf>) and a 20-instruction one
  (2026-10-03, <https://michaelschroeder.ai/research/U20/U20_Paper.pdf>), both
  derived from Neary and Woods' `U(5,5)`. Neither moves a cell. The second
  paper's Section 12.2 asks whether 19 instructions, or 20 with state-symbol
  product 24, are possible. The papers were read; the Lean companions and the
  machines themselves were not checked or run here.
- **`arXiv:2612.09469` exists** (read, abstract page only:
  <https://arxiv.org/abs/2612.09469>). V. Halava and V. Salo, "The Post
  Correspondence Problem with Four Pairs", submitted 2026-12-06. The abstract
  says PCP is undecidable for four pairs, by a new simulation of cyclic tag
  systems by binary tag systems, formalised in Lean. It is a PCP paper; whether
  the new simulation helps with small universal machines is unexamined.
- **Decidability of `(2,3)` and `(4,2)`** (search). Nothing new was found for
  arbitrary finite inputs, and Pavlotskaya's `(2,3)` argument has not surfaced
  in a readable form. The blank-tape busy beaver values proved in Coq in 2024
  are a different statement.
- **Sources opened and used for the tables**: Neary and Woods 2009
  (<https://mural.maynoothuniversity.ie/id/eprint/12416/1/Woods_FourSmall_2009.pdf>),
  Kudlek and Rogozhin 2002
  (<https://cs.famaf.unc.edu.ar/~hoffmann/cc18/KR02.pdf>), and a scan of
  Rogozhin 1996
  (<https://raw.githubusercontent.com/Cerno-b/mtg-turing-machine/master/documentation/literature/1-s2.0-S0304397596000771-main.pdf>).
  The scan's text layer garbles every arrow, so its tables were read from
  rendered page images.

## What the bench found

`baselines.md` has the tables and what each passed. The points that matter
beyond "it works":

- All seven tables are right as transcribed (run). Each machine tracks its
  intermediate system production by production with the whole tape compared.
- No table has a dead instruction (run): the 60-system battery uses every
  non-halting entry of all seven. `(5,5)` has two halting entries that are
  never reached, `(D,3)` and `(E,3)`, and `(4,6)` has one, `(D,b<)`.
- Two machines misbehave at the edge of their class (run). `(9,3)` never
  finishes on a bi-tag word that is a single pair. `(3,9)` never finishes when
  the 2-tag word shrinks to the halting symbol alone. Neither case arises from
  a translated Turing machine, and the second is excluded by `NeverShort` in
  the Lean class `TwoTag.Normal`. A Lean proof for `(3,9)` has to use that
  hypothesis; the statement without it is false.
- `(2,18)` uses its cycle-opening transition `(B, c1<) → c2 L A` a second time,
  on the halting code, one step before it halts (run). A proof that treats
  that transition as "start of a cycle" needs the case split.
- `(4,6)` only takes Rogozhin's class `T2` (read), and the paper omits the
  proof that 2-tag systems reduce to it. That reduction is neither implemented
  nor tested here.
- The 2-tag machines never erase what they have read (run). The filler region
  grows by `N_r + N_s + 2` cells per production and every count crosses it
  again. That costs time, not table entries, but it makes end-to-end runs from
  Turing machines slow: Cocke–Minsky words hold the tape in unary.

## Where the constructions have slack

Everything in this section is a lead for designing a machine by hand, not a
result. The counts are arithmetic on the tables; the readings of them are
guesses.

**How far each record is from the next cell, in instructions.** A cell
`(m,n)` holds at most `mn − 1` instructions beside one halting entry.

| Target | Budget | Nearest known machine | Short by |
|---|---:|---|---:|
| `(4,5)`, `(5,4)` | 19 | Schroeder's 20-instruction `(5,5)` | 1 |
| `(2,17)` | 33 | `(2,18)`, 35 | 2 |
| `(14,2)` | 27 | `(15,2)`, 29 | 2 |
| `(3,8)` | 23 | `(3,9)`, 26 | 3 |
| `(8,3)` | 23 | `(9,3)`, 26 | 3 |
| `(4,5)`, `(5,4)` | 19 | `(4,6)` and Neary–Woods `(5,5)`, 22; `(6,4)`, 23 | 3 or 4 |

**`(4,5)` and `(5,4)` through the 20-instruction machine** (read, guess). In
that machine one state holds only two instructions and one symbol is read by
only two, so each of the two neighbouring cells is one instruction away by
count. The two-instruction state does the alternation that restores pairs of
cells; the question is whether the tape can carry that parity instead. The
author flags exactly this as open, so it has resisted at least one serious
attempt.

**`(2,17)` through `(2,18)`** (run for the table facts, guess for the rest).
Dropping one symbol removes its two entries, which is exactly the two
instructions `(2,17)` needs gone. The symbol `b3` is the natural candidate: it
is written by a single instruction, `(A, b2) → b3 L B`, and in state `B` its
entry is identical to that of `b1>`. The two differ only in state `A`
(`b3 → b1> L B` against `b1> → b R A`). So `b3` exists to tell `A` one thing.
If the second stage can be rearranged so that `A` never needs to be told, the
machine fits. Other pairs with identical entries in one of the two states:
`1< ~ 1` in `A`; `1 ~ 1>`, `b< ~ b1<` and `c ~ c>` in `B`.

**`(3,8)` through `(3,9)`** (run, guess). The alphabet is `{1, b, c}` times
`{plain, <, >}`, and dropping a symbol removes exactly the three instructions
needed. Pairs with identical entries in one state: `1< ~ 1` and `b ~ b>` in
`A`; `1 ~ 1>` and `c ~ c>` in `B`. The plain `c` is written by one instruction
only, `(C, 1<) → c L C`.

**Things the definition allows that no record uses** (read, guess).
`StandardUTMWitness` asks only that the machine halt exactly when the source
does, from a tape and start state computed from the source.

- No output has to be decodable. All seven machines restore the production
  code after every cycle and leave the final word readable. Restoration is
  needed while the run continues, but not on the way to the halt.
- The encoder may be any computable function and may target a class of its
  own. `TwoTagUTMWitness` takes a class `C` and only the Cocke–Minsky
  translations have to land in it. Those translations are far more regular
  than a general 2-tag system: productions have at most four symbols,
  configuration words alternate real symbols with a filler that is never read,
  and words never drop below two symbols (the last is proved in
  `CockeMinsky.normal_tagSystem`). The classical machines handle arbitrary
  productions.
  Neary and Woods got their four records by designing the intermediate model
  (bi-tag systems) around what a small machine does cheaply; the same move
  aimed at the translation's image, rather than at all 2-tag systems, is
  untried as far as the sources read here show.
- Halting is free-form. The records spend a production code and one or two
  entries on a halting symbol. Any configuration from which the machine
  reaches a halting entry would do.

## What was not done

- No search over machine space was run. One was planned (shaving the records
  by merging states or symbols, then solver-driven synthesis) and dropped when
  the project moved to reasoning and Lean over brute force. There is no
  candidate machine for any cell below the frontier.
- No Rust Cocke–Minsky translation; see the end of `baselines.md`.
- Schroeder's machines are not on the bench. The 20-instruction paper
  describes its machine through a queue of unary addresses with an unfinished
  tail rather than through bi-tag systems directly; putting it on the bench
  needs either that model or a compilation of bi-tag systems into it.

## For the Lean side

`(3,9)` is the table to formalise first against `TwoTagUTMWitness`.

- It takes `TwoTag.Normal` as it stands, so `toStandardOfNormal` applies with
  no further reduction. `(4,6)` would need the unproved `T2` lemma. The four
  Neary–Woods machines now have a bridge of their own (last section); which
  family makes the easier first proof has not been weighed again since.
- It has 26 instructions against 35 for `(2,18)`, and its three states roughly
  follow the three stages of a cycle (`A` counts, `B` copies, `C` restores; a
  few entries hand over between them), which keeps most sweep invariants per
  state.
- The source is a clean PDF that lists the rules used in every stage and works
  one example through; the encoder here reproduces that example's initial tape
  exactly.
- One start state (`C`) serves every system, so the uniform witness is within
  reach.

The invariant the bench checks at each cycle boundary, which is the natural
loop invariant: the machine is in `C` on the first `c` of `S`, and the tape is
`P · 1^r · S · c>` with `P` exactly the initial production code and
`S = (c 1^{N_a})*` the code of the current word. On the worked example a
cycle adds `N_r + N_s + 2` to `r`. The proof must use `NeverShort`.

`(2,18)` is the second choice. It also takes `Normal` directly and passed
everything thrown at it, including the one-symbol words, but it has more
instructions, two states multiplexing three stages, and a scanned source.

## The bi-tag bridge

Added the same day; **proved** here means kernel-checked in `lean/`.
`lean/Utmost/BiTag.lean`, `TagToBiTag.lean` and
`BiTagUniversality.lean` do for bi-tag systems what the 2-tag files do:
`halts_machineSystem_iff` reduces halting of a binary machine to halting of a
bi-tag system, `normal_machineSystem` puts the result in `BiTag.Normal`, and
`BiTagUTMWitness.toStandardOfNormal` turns a machine that simulates such
systems into a `StandardUTMWitness` (proved, with `propext` and `Quot.sound`
only).

**The route is not Neary and Woods's.** They go through clockwise Turing
machines because that costs polynomial time. Here only halting matters, and a
2-tag system turns into a bi-tag system in one short step once a bi-tag system
is read as a machine with a queue: the control symbol takes the data symbol at
the front and puts one or two at the back (`BiTag.Steps.ctl`). A 2-tag step
takes two from the front and puts a production at the back, so two queue steps
do it when the production has at most four symbols, which every Cocke–Minsky
production has (`length_out_le`). A queue step cannot put nothing, so a
one-symbol production leaves a junk data symbol that later readings skip. The
whole proof is one invariant, "the word without its junk is the tag word",
through three inductions over the junk in front (proved). The clockwise
chain would have needed a third model, an invariant for a circular tape with
two sentinels through plain, carrying and round-trip states, and a proof of
this repository's own change for machines that write the blank, which has only
been tested (guess, on the size of that proof). What the short route costs is
the exponential slowdown Cocke–Minsky already has, and a large system:
`3 + 44 m` data and `4 + 44 m` control symbols.

**The junk is why the tag run must never get short** (run). A bi-tag word
cannot shrink, so the system cannot see that only junk is left and skips it
for ever where the tag system has halted on a short word: `0 → 0` on `0 0`
does exactly that (`short_run_is_outside_the_class`). `halts_biTagSystem_iff`
takes `TwoTag.NeverShort` as a hypothesis, which Cocke–Minsky words meet
(proved), and the random test of `src/universal/tag_to_bitag.rs` draws such
runs again.

**What `BiTag.Normal` asks, and how each part is known.**

- The last control symbol is the only halting one: the encoders' convention
  (read).
- The word is a configuration, exactly one control symbol: Definition 3.1 of
  the paper encodes nothing else (read).
- At least three symbols: `(9,3)` fails on a pair (run; and read, its first
  cycle ends on the first `b` of the next symbol).
- A control symbol other than the halting one: all four fail without one, as
  encoded here (run; see `baselines.md`).

That the class is enough for the four machines is not proved. It is the class
the bench runs inside of (run): the random batteries, three-symbol words,
start words holding the halt symbol, and 2-tag systems put through the
translation. The class is closed under a step (`Normal.step`), so a machine
proof can carry it as part of its loop invariant, and it rules out stuck words
(`Normal.not_stuck`); both proved.

**Not covered.** 2-tag systems with a production of more than four symbols:
the queue reading would need extra turns of the word and marked symbols. No
translation in this repository produces one.

## The `(5, 5)` proof, and the three machines after it

Added 2026-12-25. `lean/Universality/M5N5.lean` proves Neary and Woods's
`U(5,5)` a standard universal machine against the bi-tag bridge (proved;
axioms `propext` and `Quot.sound`).

**The shape of the proof.** One lemma per stage on bare lists, then one cycle
on lists (`cycleCore`), then the system's code plugged in.

- Count: the same zigzag as `(3, 9)`, a marked zone that one state undoes on
  the way left and the other redoes on the way right.
- Print: the loop invariant is "head on the unread part of the entry in `u3`,
  everything to its right in `b` and `δ`". Each trip to the right end and
  back is two sweeps that cancel.
- Restore: a parity argument, so the lemma carries "every run is even" as a
  boolean `all`.

**What made it short** (proved, all of it in `lean/Utmost/NearyWoods.lean`).

- One number for an entry. The code of a control symbol has no separator
  after it, so `e_j a_i` at the front is one run, and its length is the
  length for a data symbol with `i` replaced by `a + j a + i`. Numbering the
  entries `r < e a` that way (`entry`, `table_split`) leaves one cycle lemma
  (`M5N5.cycleAt`) for both kinds of step.
- An entry described by what it prints. `M5N5.ctlKs` gives, for a production,
  the lengths of the runs of `b` it prints; the runs of `d` on the tape
  (`entryRuns`) and the code of the appended word (`print_ctl`) are both read
  off that, so the four shapes of a production (two or three symbols, halting
  or not) are four cases of one small function and never reach the machine
  lemmas.
- `halts_iff_of_cycles` takes the three facts about a cycle and returns the
  halting equivalence for a system in `BiTag.Normal`. It carries a state `s`
  and an invariant for whatever a machine keeps besides the word.

**What `(5, 5)` uses of `BiTag.Normal`** (proved): `halt_iff` and
`not_stuck`, and that there is a control symbol. `M5N5.cycleData`,
`cycleCtl` and `halting` are stated without the class, so they hold for
two-symbol words and for a system whose only control symbol is the halting
one. The second seems to contradict the bench, which sees all four machines
fail there; it does not. The Lean code gives every entry four `δ`, and the
`δ` of the paper's `H = c d δ` is the fourth `δ` of the leftmost `P(e, a)`
entry. With no such entry, `neary_woods.rs` writes `H` whole and so one `δ`
more than the halting symbol's run counts (read, from the encoder; for the
Lean side, proved). So that failure is the encoder's reading of Equation (4)
outside the case the paper defines, and for `(5, 5)` dropping the `δ` of `H`
when `h = 1` mends it (run, in a scratch copy of the two codes on nine words
with one to three data symbols: with the `δ` the machine misses the halt on
seven, without it it halts on all nine; `neary_woods.rs` was not changed).

**The Rust and Lean sides agree on a run** (run, and proved): `U(5,5)` halts
after exactly 5118 steps on `e₀ a₀ → a₀ e₁`, word `a₀ e₀ a₀`, in the Lean
kernel from the Lean encoder (`M5N5.Example`) and in `neary_woods.rs` from its
own (`u5x5_steps_match_the_lean_example`). The Lean encoder also reproduces
the paper's formulas on the paper's Example 2.1 (proved, `decide +kernel`).
The machine halts on that example after 50,600 steps (run in the kernel once,
about 30 s, so it is not kept in the build).

**For the other three** (read and guess, from the paper's tables; none of it
checked by running here).

- `(6, 4)` is the nearest. Its counting stage has the same table entries as
  `(5, 5)` on `g`, `b`, `δ` and `c` (Tables 9 and 13 of the paper agree), with
  `g` where `(5, 5)` has `d`, so `zigzag` and `stage1` should carry over
  nearly word for word. New there: eight `δ` to an entry; a `b` that closes
  the word; and the middle symbol of a three-symbol production, which is
  printed as an index into a second copy of the data entries inside `H` and
  costs a cycle of its own. The state `s` of `halts_iff_of_cycles` is where
  the flags for such symbols go (`mid` in `neary_woods.rs`), and it is not a
  step of the bi-tag system, so either the cycle lemma absorbs that extra
  cycle or the simulation relation needs a second kind of machine
  configuration.
- `(9, 3)` counts words `δ c⁺`, not cells `δ`, so a `δ` with no `c` after it
  is skipped; its entries are still four units each. It is the one machine
  that needs `three_le`.
- `(15, 2)` works on pairs of cells. `runs` over a pair type and a flattening
  map may be the way to keep the other lemmas' shape.

**Three things that cost time.**

- `omega` on a goal that is not arithmetic (an `∃`, here) closes it from a
  contradictory hypothesis by classical reasoning, and `Classical.choice`
  shows up in the axioms of everything downstream. `exact absurd h …` does
  not.
- `Reaches` allows zero steps and the simulation lemma wants at least one.
  `Reaches.iter_pos_of_ne` gets it from the two configurations being
  different, which for a cycle is the tape left of the head having grown.
- A kernel run costs about 0.2 to 0.5 ms a step at these tape lengths, and
  more as the tape grows. An example system wants to be as small as the class
  allows.
