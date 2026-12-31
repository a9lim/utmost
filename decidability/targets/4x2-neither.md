# (4, 2): the N group, holes where neither side's walk gets past V (2026-12-28)

The 142 machines labelled `N` in `../data/4x2-holes-groups.tsv`: both sides
fail the walk family's V (more than 64 tails, a visit that does not end, or
a cycle in the visit cell graph). This lane surveys them by shape (bouncers,
counters, long transients, halting from everywhere), keeps a Collatz watch on
their macro maps, and builds what takes them.

Scratch (probes) is in the session scratchpad, `lane-n/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

### 1. A first survey of the 142 [ran]

`sim.c` (scratch): a C simulator from arbitrary configurations with a sound
translated-cycler check (two right records beyond the input in the same
state whose cells from the lowest cell visited between them to the record
agree, shifted; the mirror for the left). Per machine, 200 random
configurations at each of L = 8, 16, 32, 64, 128 cells (random state, head
on a random cell), 2,000,000 steps, and every configuration of 10 cells
(head on each cell, 200,000 steps). Unresolved runs are classed by how the
time of the n-th record grows with n (exponent near 2: a bouncer; above 3: a
counter).

| class | machines | what it means |
|---|---|---|
| every run halted | 25 | candidates for the decider `true` |
| halts or translated cycler, nothing else | 36 | every run resolved, mostly quickly (max halt time at L = 128 a few hundred to 94,000) |
| some run a bouncer (records quadratic) | 67 | the unresolved runs never halt by look: bouncers from the blank tape or near it |
| some run a counter (records exponential) | 11 | binary-counter-like, several with halting times near 10^6 from 32 cells |
| unresolved only in the exhaustive run | 3 | slow translated cyclers or long transients |

The 25 that halted everywhere include the 17-machine cluster of
`4x2-blocks.md` section 3 (`---?LB_1RC?LB_1LD0RB_?LA0LC`, 11 of them here)
and `---1LB_1LC0LC_0RD1LB_0RA1RD`, whose halting time from 128 random cells
reaches 1.19 million steps, the one that grows fastest.

### 2. What the rank search does on them [ran]

`utmost rank` on three of them (40 s each): on `---1LB_1RC1LB_1LD0RB_1LA0LC`
(halts everywhere) the closed set is empty and its side automata have one
state each, so the rank has only its own matrices to read the tape with; it
stops after one free level with 13 of 14 class transitions left. On the
two-sided bouncer `1LB---_0RC0LC_0LA0RD_1RB---` (from the blank tape
`(100)^k` grows at both ends, every random word of 64 cells or more halts) 23
levels and 36 transitions left; on the translated-cycler machine
`---0LB_0LC1LD_1RC1RD_1LA0RC` the closed set has 109 x 31 side states and
27,032 classes and the search runs out of time with 9,374 transitions left.
So a better rank search over the same closed sets is not an obvious win.

### 3. The rank search was short of side automata: `--refine` [ran, kernel]

For a machine that halts everywhere the closed set is empty, and the side
automata the rank search reads the tape with are the closed set's: one state
each. Handing the search a pattern to take the product with gives it more:
`utmost rank ---1LB_1RC1LB_1LD0RB_1LA0LC --exempt 'A:[0](10)*'` finds a rank
in 0.28 s (16 levels, dimensions up to 3) over 2 x 4 side states, where
without it the search gives up. (`A` on `0` halts for this machine, so the
exempted set is configurations that halt at once; it is the product
automata that matter.)

So `utmost rank` now takes `--refine PATTERN`: the closed set over the
product of its side automata and the pattern's, with nothing more marked,
so what comes out is an ordinary closed set and rank, with no hypothesis.
With `--certs-out FILE` a single machine's certificate is appended in the
format `--certs` reads, which is what the class run's `certs=` takes.

- `---1LB_1RC1LB_1LD0RB_1LA0LC --refine 'A:[0](10)*'`: 16 levels, 0.18 s.
  `--lean` into a scratch module: `lake env lean` checks it in 1.2 s, and
  `machine_decided` rests on `[propext, Quot.sound]`.
- Patterns that do not help it: `A:.*[.](10)*`, `A:(01)*[.]` (no rank).
  `A:1*(01)*[0](10)*` and `A:(1|01)*[0](1|10)*` also give ranks.

### 4. The pipeline, and a sweep over the 142 [ran, kernel]

- `decidability/docket4x2/refine.py`: `--blocks` (periodic blocks of period
  1 to 4 seen at the turns of long sweeps, commonest first), `--search`
  (patterns likeliest first: each common block as seen, on the right
  `A:[0](u)*` and on the left `A:(u)*[0]`, then other rotations, a standard
  list, both sides at once), `--emit` (`utmost rank 4 2 --certs FILE
  --split-out PROVED --lean Generated.M4N2Refine --lean-root lean`, then
  `lean/RefineBatch.lean` importing every split module). Lake target
  `RefineBatch`.
- The first three certificates through it: `lake build RefineBatch` (33
  jobs, 7 s wall), and `#print axioms` on the three `decided` theorems
  gives `[propext, Quot.sound]`.
- A time limit makes the search depend on the load: on a loaded jobe (load
  24 on 24 cores) with 15 s a pattern, two machines that passed on the Mac
  at 20 s (`---0LB_1LC1LB_0RD1RD_1LA1RC` with `A:(1)*[0]`,
  `---0LB_1LC0RC_1RB0LD_1LA1RD` with `A:(110)*[0]`) failed. The sweep now
  bounds each try by solver conflicts (`--conflicts 250000`, time limit
  900 s), so what it finds does not depend on the machine it runs on.
- Successes so far all come at the first or second pattern, the commonest
  block as seen (`10`, `1`, `01`, `110`).
- `utmost rank --closed PATTERN...` (new): the closed set given as a union
  of patterns in place of the searched ones, for machines whose learnt
  closed set is much larger than the behaviour needs. On the two-sided
  bouncer `---0LB_1LC0RB_1RD0LD_1LA0RC` (`(10)^k` growing at both ends) the
  learnt set has 45 x 16 side states and 5,760 classes, and the rank search
  stops with 931 transitions left whatever `--max-span` is. Its bouncer
  needs parity: from `A:(10)^a[1]...` the next `A` is at `(10)^(a-2)`, and
  `B:1[0](01)^k` (a = 1) halts, so a closed set written with `(10)*` alone
  is not closed (`closecheck.py`, scratch, finds the leak).

### 5. Closed sets from generalized runs, and gap patterns [ran, kernel]

- `ctl.py` (now `decidability/docket4x2/ctl.py`) writes a closed set as a
  union of patterns from the machine's own runs. Each half-tape of a
  configuration is cut as `pre u^k suf`, `u` the primitive block of period
  1 to 4 repeated most; configurations are grouped by state, head symbol,
  the two shapes and the exponents modulo `M`, and the exponents of a group
  become `u^m (u^M)*`. The union is tested for closure on every instance
  with half-tapes of at most 8 cells, trying `M` = 1, 2, 3, 4, 6, 12 in turn.
  Seeds are chosen greedily: the first start of at most 5 cells that after
  3000 steps neither halts nor sits in the set so far.
- The residue split is what makes it close. On the `(10)^k` two-sided
  bouncer `---0LB_1LC0RB_1RD0LD_1LA0RC` the union at `M = 1` leaks
  (`C:[1]1(01)^k` goes to `D:[0]01(01)^k`, outside it); at `M = 2` it closes
  with 36 patterns over 6 x 6 side states, one seed (`C:[0]`), and the rank
  search finds a rank at once (25 levels, 0.3 s). The learnt closed set of
  the same machine has 45 x 16 side states, and over it the search stops
  with about 930 transitions left at any `--max-span`.
- Random starts (14 cells, 100 to 400 of them) enter these sets or halt, for
  the three machines checked, so where no rank is found the set is not
  missing configurations; the rank family over those side automata is what
  falls short.
- Gap patterns: `---1LB_1RC0LC_0LA0RD_1RB0LD` is a bouncer that eats a run of
  zeros on its left once a sweep (`1 0^k [bouncer]`, halting when it
  reaches the `1`). Over its generalized closed set (63 patterns, 5 x 5) no
  rank, and none with `A:10*[0]` or `A:10*1.*[0]`; with `A:.*1[0]0*1` a rank
  (34 levels). The sweep's pattern list now carries such gap patterns
  (`A:10*[0]`, `A:[0]0*1`, `A:.*1[0]0*1`, `A:10*[0]0*1`, `A:10*1.*[0]`,
  `A:[0].*10*1`, `A:.*11.*[0]`, `A:[0].*11.*`) after none and before the
  `K1`-style block patterns (`ctlsweep.py`).
- Larger solver shapes do not help where the search stops early:
  `---1LB_1RC1RD_1LB0RB_0LA1LD` over its generalized set and `A:.*1[0]0*1`
  stops at 24 levels with 131 transitions left whether the shapes are the
  default or reach `5:1`, `3:3`, `2:4`, and with 3M conflicts allowed it
  uses 0.26M. The search ends because no level of those shapes is strict on
  any of the 131, not for lack of budget.
- Refining an all-halting machine by the patterns of its slowest run
  (generalized, 228 patterns) gives 123 x 78 side states and nothing in 90 s;
  marker patterns (`A:.*11.*[0]` and the like) give 3 x 2 to 9 x 2 and no
  rank. For `---0LB_1LA1LC_1RD0LC_1LA0RC` (halts from everywhere, slowest 352
  steps at span 12) the run is `10111 (01)^a [turn] (01)^b` with `a` falling
  by one a cycle; a rank needs to count the cells between two markers, which
  these side automata do not separate.
- The cluster `---.LB_1RC..._1LD0RB_.LA0L.` (12 left after the sweeps) with
  `A:[0](10)*` and `A:[0](01)*` over the learnt set: two ranks
  (`---1LB_1RC1LB_1LD0RB_0LA0LC`, `---1LB_1RC1RB_1LD0RB_1LA0LC`).
- 13 certificates so far (`decidability/data/4x2-refine-certs.txt`), all
  kernel-checked: `lake build RefineBatch` (103 jobs, 63 s wall on the M5
  Max), and `#print axioms` on all 13 `decided` theorems gives
  `[propext, Quot.sound]`.
### 6. The rank search of e20d855 finds what today's misses [ran, kernel]

- The side job's six tables (4x2-enumeration.md §8: certified by the old
  5 s core search, not by today's at 120 s), found by orbit key (all 24
  state renamings and the mirror) against `4x2-core-open.tsv`:
  `0LB---_1RC1LB_0LB1RD_0RA0RC`, `0LB---_1RC1LB_0LB1RD_1RA0RC`,
  `1LB---_1LC1RB_0RB1LD_1LA0LC` (three N counters),
  `1LB---_0RC0LB_0RD1RD_1LA1RC` (group A), `1LB---_1LC1RD_0LA0RB_1LA0RD`
  and `0LB---_1LC1RD_1LA1RB_1LB0RD` (no longer holes).
- `git archive e20d855 Cargo.toml Cargo.lock src | tar -x -C DIR`, then
  `cargo build --release` (17 s): the old binary ranks the four holes in
  0.3 to 4.3 s. On `0LB---_1RC1LB_0LB1RD_0RA0RC` both versions take the same
  first closed set (1 x 4 side states, `alternate-left-1`, 32 classes, 11
  marked, 38 transitions, default shapes); the old one finds 7 levels
  `[1,2,1,2,3,1,2]` in 43,600 conflicts and 1.45 s, today's stops at 4
  levels `[1,2,1,2]` with 19 transitions left (119,140 conflicts, 3 closed
  sets, 9.3 s). The search itself regressed, not the closed set; `src/sat.rs`
  and `src/rank.rs` changed most since (main is bisecting).
- Today's `utmost rank 4 2 --certs` re-checks each line it reads and takes
  the old certificates unchanged, and `--split-out` emits them.
- The old binary at 30 s over the 128 N machines then open (6 threads, 468 s
  wall): 15 certificates, 7 of the 11 counters, 6 bouncers, one machine
  that halts from everywhere, and `0LB---_1LC0RB_0RD1LA_0LC1RB`; 76 of the
  128 cut off by the limit.
- The batch is now 30 machines, 29 of N and the group-A table above
  (`4x2-refine-pass.tsv` says where each came from): `lake build
  RefineBatch` 222 jobs, 13.6 s wall; `#print axioms` on all 30 `decided`
  theorems gives `[propext, Quot.sound]`.
- **The longer run, for every lane:** on jobe the e20d855 binary goes over
  all 282 holes but these 30 (139 not of N first, then the 113 N), 120 s a
  machine and then 600 s for those cut off, 8 processes at nice 12.
  Certificates land in `jobe:~/scratch/utmost-old/oldrank-certs.txt` as they
  are found (`--certs` format, one a line, appended under `flock`), a line
  per try in `oldrank-log.tsv` (machine, OK/NO/timeout, limit, seconds),
  which ends with `DONE`.
- `UTMOST_RANK_DUMP=1` (`src/rank.rs`) prints the transitions no level is
  strict on, each with its classes and a configuration of its source class
  built from the shortest side words: a diagnostic. On
  `---1LB_1RC1RD_1LB0RB_0LA1LD` over its generalized set the 131 left are
  nearly all classes whose left half holds `11`, configurations off the
  bouncer that halt in a few steps but whose class lumps every left half
  past the first `11` together. Suffix-tracking refinements
  (`A:.*1.[0].1.*`, 11 x 8) leave 80; nothing tried leaves none.
- Counters, for the Collatz watch: all 11 are binary counters (two-cell
  digits for some) that halt when they run into a wall, with halting time
  doubling per digit (`A:[0]0^k 1`: 19, 42, 89, ..., 196,590 at k = 14 for
  `0LB---_1RC1LB_0LB1RD_0RA0RC`). Nothing Collatz-like among the counters
  or the bouncers looked at.
- The first pass at 120 s (252 machines): 4 certificates, three outside N
  (`---0LB_1RC1RB_1LD0RB_1LA0LC` of A, `0LA0RB_0RC0RD_1RB1LA_1LB---` and
  `1LB---_1LC0RD_1RD0LA_1RB0RB` of T) and one of the 113 N machines left
  after 30 s (`1LB---_0RC1LD_0RD1RC_0LA0LB`), 157 with no rank, 93 cut off. The second pass gives the 93 300 s each (`pass2.sh`, in place of
  the 600 s first planned, since the N machines were not yielding), then
  writes `DONE`.
- The batch is 34 machines (30 of N, 2 of A, 2 of T): `lake build
  RefineBatch` 250 jobs, all 34 `decided` on `[propext, Quot.sound]`. Lanes
  A, AT and T can drop those 4 from their lists (`4x2-refine-pass.tsv`, group
  column).
- Main restored the search of before 3f19bf2 at 9ab8a9f (both `sat.rs` and
  the level search in `rank.rs`); merged here. With it, `--refine`,
  `--closed` and `ctl.py` run over the old search: `follow.sh` on jobe
  (`~/scratch/utmost-n/lane`, binary `~/scratch/utmost-n3`) waits for the
  e20d855 run's `DONE`, then runs `ctlsweep.py` (to `ctl3-all.txt`,
  certificates in `ctlcerts3/`) and `refine.py --search` (four block patterns,
  to `refine4-all.txt`, `certs4/`) over the N machines left; `release.sh`
  deletes the booking in NOW.md when `refine4-all.txt` ends with `DONE`.
  Landing what they find: `decidability/docket4x2/collect.py OUT DIRS...` (one line a machine) into
  `4x2-refine-certs.txt`, then `refine.py --emit ...` and `lake build
  RefineBatch`.

### 7. Reproducing the three remaining ranks from jobe [kernel, 2026-12-31]

Subtracting the batch rows and the open list from the 282 holes left
exactly three machines. The search from §6, rebuilt from `e20d855`, found
certificates for all three locally. Each was run with one machine per
input file and `rank 4 2 --from FILE --threads 1 --time-limit 480
--certs-out CERT`. The current Rust checker validated the resulting
certificates and emitted them for Lean.

| Machine | Code | Side states | Levels |
|---|---:|---:|---:|
| `---1LB_1RC0LA_1RD1LC_1RB0LD` | 262839095 | 100 × 31 | 26 |
| `0LA0LB_1RC0RD_0RB1RB_1LA---` | 480613511 | 12 × 47 | 34 |
| `0LA0RB_1LC0RA_1LD---_1LB1RD` | 571259261 | 42 × 44 | 66 |

The certificates are in `4x2-refine-certs.txt` and their theorem rows
in `4x2-refine-proved.tsv`. Each decider and correctness theorem checks
with `propext` and `Quot.sound`. This brings `RefineBatch` to 37 and
removes the need for a separate certificate file on jobe at fold-in.
The open count is unchanged.

```sh
cargo build --release
python3 decidability/docket4x2/refine.py --emit decidability/data/4x2-refine-certs.txt decidability/data/4x2-refine-proved.tsv lean
cd lean && lake build RefineBatch
```
