# Rule 110 detectors: the detector side, finished

Started 2026-12-28. Lane: make the detector side of the Rule 110 route
complete, so that if `R110.Universal R110.eventD` lands (sibling lane,
`rule110-eventd.md`) every cell it can move is ready. Pieces: (1) `R110D36`
at `(3, 6)` in Lean (`halts_iff`, `witness`), with its 106 bare
mis-simulations handled; (2) `(4, 4)` with the extra symbol a `1` cell,
the search finished; (3) the other `(3, 6)` candidates' events.
Background: [`rule110-engine.md`](rule110-engine.md) §2–4.

Scripts: [`scripts/rule110/detectors/`](scripts/rule110/detectors/).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

### 1. `R110D36` at `(3, 6)`: how it works, and the pad

`R110D36 = 0RA3RA4RB1LA2LA0LB_2LA4RA4RC5LB4RC---_4LC4RA3RC3RA5RA3RB`,
symbol values `001010`: blank, `1`/`2` a cell at rest (`0`/`1`), `3`/`4`
a cell the pass has written (`0`/`1`), `5` a marked `0`.

**How it works [hand, traced by `trace.py`].**
- Pass: `A B C` on `1`/`2` are `R110F`'s pass, writing `3`/`4` (`A1 = 3RA`,
  `A2 = 4RB`, `B1 = 4RA`, `B2 = 4RC`, `C1 = 4RA`, `C2 = 3RC`).
- Walk home: `A` on `3`/`4` turns them back into `1`/`2` going left
  (`A3 = 1LA`, `A4 = 2LA`); `A0 = 0RA` turns at the left end. `A` is both
  the first pass state and the walker, which is how three states suffice.
- Row ends `0 1` (pass ends in `B`): `B0 = 2LA` writes the new wall at rest
  and walks home.
- Row ends `1 1` (pass ends in `C`): `C0 = 4LC` writes the new wall as `4`
  and reads `new_{b-1}`. A `3` (row ended `1 1 1`): `C3 = 3RA`, `A4 = 2LA`,
  home. A `4` (row ended `0 1 1`): `C4 = 5RA`, `A4 = 2LA`, `A5 = 0LB` blank
  that cell, a *hole*, and `B` stands left of it.
- The hole walks left over the run of `1`s: `B4 = 4RC`, `C0 = 4LC`,
  `C4 = 5RA`, `A4 = 2LA`, `A5 = 0LB` (five steps a cell; the cell the hole
  leaves is `2`).
- At the first `0` the hole stops: `B3 = 5LB` marks `0`s with `5` going
  left. At a `1` (`B4 = 4RC`), `C5 = 3RB` restores the nearest mark and `B`
  reads the next cell: another `5` halts (`B5 = ---`, two `0`s in front);
  the hole means one `0`, so `B0 = 2LA` fills it and `A` walks home.
- Past the left end of the row, `B0 = 2LA` writes a `2` on the blank, `A0`
  turns, `A2 = 4RB` and `B` reads the `5` it left: halt.

So the round on `x` halts iff `x` ends `0 1 1` and the run of `1`s ending
`next x` has two `0`s in front of it, or reaches the left end after at
least one `0`: with the pad, exactly `R110.eventD`. Without it, a run that
reaches the left end of the tape with no `0` in front (`next x` all `1`s,
only in the first rounds of rows a few cells wide) makes `B0` write a stray
`1` left of a hole: the 106 bare mis-simulations.

**The pad [ran].** `d36check.py` (its own simulator and Rule 110, the
statement `halts_iff` makes: rows `prefix ++ 1` with leading zeros kept,
tape `0 :: x`, round = an `A0` turn): every row of `N` cells ending in `1`,
30 rounds: `N = 14`: 6,154 halt in the first `eventD` round, 2,038 run
exactly with no event; `N = 16`: 24,584 and 8,184; no mis-simulation. The
pad is the one `R110D63` uses, so `R110D36`'s Lean statement is word for
word `R110D63`'s, on the same encoding `0 :: x`, and one
`Universal eventD` serves both cells.

**Lean [lean].** `lean/Universality/R110D36.lean`: `R110.D36.halts_iff`
(for every `Valid x`, the machine from `(false :: x).map rest` in `A`
halts iff `∃ k, eventD (iter next k x)`), the same statement as
`R110.D63.halts_iff`, and `R110.D36.witness : Universal eventD →
UniformUTMWitness D36.machine`. Axioms `[propext, Quot.sound]` for both.
Proof: `pass` (reads `1`/`2`, writes `3`/`4`), `home` (the converting walk
and turn), `round_b`, `round_c1`, `round_c0`, with `walk` (the hole, by
induction on the run, ending in `marks2` or `halt_end`), reusing
`D63.parts`, `D63.front_eq` and `D63.false_mem_outs` for the CA side.
`lake build Universality.R110D36`: 9 jobs, a second each; the module is
additive (imports `R110D63`, imported by `Universality.lean`). The table
literal is `utmost lean`'s output, diffed line for line.

### 3. The other `(3, 6)` candidates: what they halt on

The engine lane's 13 clean `(3, 6)` candidates at `001010`
(`clean36.txt` in its scratch: every 12-cell context exact behind ether,
every `D` in the hit battery caught, no `A`), all on `R110T35`'s pass and
walk (`A0..A4 = 0RA 3RA 4RB 1LA 2LA`). `evcmp.py` runs each from the
padded tape against `eventD`; `evfeat.py` tabulates the halting rounds
against the row's last cells and the next row's trailing run, which reads
each event off; `evtest.py` then checks the event exactly (padded, every
row of `N` cells ending in `1`, bare and behind 84 ether cells) **[ran]**.
Five events among the 13:

- **`eventD`** (3 machines): `R110D36`,
  `0RA3RA4RB1LA2LA0LC_2LA4RA4RC3RA5RA---_4LB4RA3RC5LC4RC3RB` (B and C's
  roles swapped) and `0RA3RA4RB1LA2LA3LC_2LA4RA4RC5LC2LB1LA_4LC4RA3RC5RA4RB---`.
  The last two show 36 left-end faults on bare 12-cell rows even padded;
  `R110D36` has none.
- **`run6`, the row ends with six or more `1`s** (2 machines,
  `0RA3RA4RB1LA2LA1LB_2LA4RA4RC---2LA5RC_0LC4RA3RC5LC4RB3RB` and the same
  with `A5 = 3LB`): exact, every 10-cell row bare and behind ether, 20
  rounds (321 + 326 halts in the first such round, 191 + 186 run on with
  none). This is the halt lane's depth-6 reading of a `D` (`A`s never put
  more than five `1`s at the wall), as a pure suffix condition.
- **`g3`, the row ends `1 0 1` and the next row's trailing run of `1`s has
  length `≡ 1 (mod 3)`** (`0RA3RA4RB1LA2LA0LB_0LC4RA4RC3RC4LB5LC_2LA4RA3RC---5RC4RC`):
  exact, 10-cell rows, 20 rounds. The walk marks the run three cells a
  cycle (`B4 = 4LB` out, `C4 = 5RC` back, `C5 = 4RC` unmarks), and halts
  when a cycle ends on the `0` in front (`C3`).
- `G1` (5 machines, e.g. `0RA3RA4RB1LA2LA0LB_0LC4RA4RC5LB4RC3RC_2LA4RA3RC---5RC3RB`):
  rows ending `0 0 1` whose next row ends `0 1 1` with a further condition
  in front; `G5` (`0RA3RA4RB1LA2LA3LC_4LC4RA4RC---2LA5RB_0LC4RA3RC5LC4RB3RA`):
  roughly "the trailing run of `1`s has length 4 or 6"; `G2`
  (`0RA3RA4RB1LA2LA0LB_0LB4RA4RC3LC4LB4RC_2LA4RA3RC3RC5RC---`): mixed, with
  227 bare faults. Not pinned down exactly [open, low value].

- `G5` pinned after all: **the row ends with a run of `1`s of even length
  `≥ 4`** (`evtest.py ... g5`, exact on every 10-cell row, bare and behind
  ether, 20 rounds: 272 + 284 halts, 240 + 228 none).

**What reaches the wall, per event [ran].** `evphys.py` (d63grid's and
d63long's tests, for the CA events, 1,400 ether cells on the left):

| event | D at W (1,400) | A trains (1,680) | D behind A's (960) | long rows (40 × 30,000 steps) |
|---|---|---|---|---|
| `eventD` | all fire | none | all fire | 30 never; none after `T/3` |
| `run6` | all, 2 steps before `eventD` | none | all | 30 never; none after `T/3` |
| `g3` | all, 14 or 26 steps after | none | all | 30 never; none after `T/3` |
| `g5` | all, 2 steps before | none | all | 30 never; none after `T/3` |

So every `(3, 6)` candidate's event is the same physical event, a `D`
reaching the W wall; none fires on anything an engine could make more
cheaply (only `A`, `D1`, `D2` reach the wall from the left, and none fires
on `A`s). What differs is the formal statement: `run6` ("the row ends
with six `1`s") is a pure depth-6 suffix condition, simpler than `eventD`
(an unbounded run in the next row). As CA predicates on arbitrary rows they
differ (`evrel.py`: on 14-cell rows, 3,055 of 8,192 have every `eventD`
exactly 2 steps after a `run6`; 798 show `eventD` with no `run6` in 60
steps, in transients), so `Universal run6` and `Universal eventD` are
different statements with the same intended construction. If the eventD
lane finds `run6` easier to prove for its rows, `(3, 6)` has a detector
for it (`R110R36 = 0RA3RA4RB1LA2LA1LB_2LA4RA4RC---2LA5RC_0LC4RA3RC5LC4RB3RB`
by simulation, exact on every 13-cell row too, 24 rounds, bare and behind
ether: 2,598 halts in the first `run6` round, 1,498 none; `(6, 3)` would
need its own). The passes lane found the same link by hand
(`rule110-passes.md`, branch `worktree-agent-ae6098846a5209be6`): a row
ends `1^6` iff the next ends `00001` iff the one after ends `00011`, and
"ends `00011`" implies `eventD`; at a W wall the first `eventD` is exactly
two steps after the first `run6`, which is what `evphys.py` shows.
`R110D36`'s `halts_iff` stays on `eventD`, the same statement as
`R110D63`'s, so one `Universal eventD` serves both.

### 2. `(4, 4)` with the extra symbol a `1` cell (`vals 0011`)

The engine lane's search (`../engine/detsearch.rs`, its battery
`b2_44_0011.txt`: 59 quiet rows, 87 hits) did not finish unrestricted in
20 minutes on 10 threads; its progress lines all read `ti 0`, so the tree
is wide on the very first quiet row, not deep in the battery.

- **Size [ran].** A Knuth estimator (random root-to-leaf probes,
  `ESTIMATE=k`, in a scratch copy) puts the unrestricted tree near
  `8 × 10^10` nodes; it reads about 3× low where checked (`6.4e7` against
  a true `2.1e8`, `2e9` against `6.8e9` at `0010`). Splitting by `D`'s
  entries: `D1` free costs ×50, `D0` free ×20 on top; `D2` free costs
  nothing. Reordering the battery (short three-round prefixes of every
  row first, or the longest rows first) does not shrink it.
- **`D1 ∈ {0LD, 1LD}` is forced [hand].** After the pass, a symbol-`1` cell
  (a `0` cell; the pass writes every `0` cell as `1`, the only non-blank
  symbol of value 0) can be crossed leftward only by `D` (`A1`, `B1`, `C1`
  move right). On a quiet row whose next row has `0 0` at least two cells
  from the left end (every battery row: ether's `000`), `D` steps left off
  the right `0` onto the left one, still symbol `1` (nothing has been left
  of it since the pass crossed it). In `A`, `B` or `C` that is a free entry
  dropping a pass state onto a cell symbol away from the left end, which
  the search prunes; so `D1` moves left into `D`, and the value rule makes
  it write `0` or `1`. Every surviving machine has one of the two.
- **`D0 = 0RA`, `D1 = 1LD`, all else free [ran]:** 210.7M nodes, 26,093
  surviving machines, **0 candidates** (363 s, 4 threads). This contains
  the engine lane's restricted run (`D2 = 2LD` there) and adds `D2 = 3LD`
  and the tables whose pass writes every `1` cell as `3`, where `D2` is
  free for the right end.
- `detsearch2.rs` (this lane's copy) skips the hit runs of a leaf with no
  free entry left, which cannot be a candidate; on the engine lane's
  restricted run it reproduces 26,288,846 nodes, 22,030 survivors (14,289
  with every entry used), 0 candidates, in 215 s on 2 threads.

- **`D1 = 1LD`, `D0 ≠ 0RA`, all else free [ran]** (`SKIP=D0=0RA`, a
  `detsearch2` option that drops a searched branch): 4,385,246,957 nodes,
  3,264 surviving machines (2,246 using every entry), **0 candidates**
  (376 s, 4 threads). These are real alternatives, not junk: `D0 = 1LA`,
  `A0 = 0RA` turns by growing a pad of `0` cells on the left every round.
  With the `D0 = 0RA` run: **every machine with `D1 = 1LD` is closed**,
  4.6G nodes, 29,357 survivors, 0 candidates.
- **`D1 = 0LD` [open].** It blanks every `0` cell on the first walk (the
  first visit to a `0` cell after the pass is `D` moving left). After
  that, the pass of the next round stops at the first blank for good: a
  free entry can never drop `A`, `B` or `C` back onto a cell symbol away
  from the left end, and `D` cannot change a `1`/`2` cell's value. So
  such a machine has to run Rule 110 for the rest of the round on blanks
  and `3`s through `A0 B0 C0 A3 B3 C3`, with `B0` and `C0` also turning at
  the true right end, padding with `1`s to the right to look past runs of
  blanks. I could not rule that out by hand. The estimator puts this
  subtree at about `2 × 10^10` nodes (it read 2× low on `D1 = 1LD`: 2.3e9
  against 4.6e9), so about 4–8 × 10^10, 1–2 CPU-hours at the 1.2e7
  nodes/s of 4 threads here. Every estimator probe in it dies in round 1
  of the first quiet row. That is more than the Mac's share tonight, and
  jobe was at load 58 on 24 cores at 01:10. Command:
  `detsearch2 battery_44_0011.txt 8 "............_............_............_...0LD......"`.
- **`D1 = 0LD` [ran on jobe, 2026-12-29].** The same command at nice 12 on
  8 threads: 21,204,014,286 nodes, **0 leaves, 0 candidates**, in 678 s
  (`~/scratch/utmost-det44/out.txt`). With the `D1 = 1LD` runs above and the
  hand argument that `D1 ∈ {0LD, 1LD}`, **no `(4, 4)` table with the extra
  symbol a `1` cell detects `eventD`** with `R110F`'s pass, so `(4, 4)` is
  closed both ways (`vals 0010` is in `rule110-engine.md`).

