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
  no further reduction. `(4,6)` would need the unproved `T2` lemma, and the
  four Neary–Woods machines need a bi-tag bridge that does not exist in Lean.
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
