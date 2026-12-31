# The `(4, 2)` docket: what the certificate search leaves of a sample of the core

Started 2026-12-25. Companion to [`4x2-structure.md`](4x2-structure.md)
(section 21) and modelled on [`2x3-docket.md`](2x3-docket.md).

The core of `(4, 2)` is 114,161 strongly connected machines. A random
sample of 4,000 of them was put to `utmost rank` at 30 s a machine: 3,859
got a closed set and a rank, and 141 did not
(`../data/4x2-core-sample4000-no-certificate.tsv`: 109 timed out, 30 have a
closed set and no rank, 2 have no closed set). This file is the record of
those 141: which have a certificate after all and how it was found, what
the others do, and what kind of proof each kind needs.

Marks:

- **kernel**: emitted as a Lean module (`docket --lean`) and passed
  `decide +kernel`, with `#print axioms` showing `propext` and `Quot.sound`.
- **rust**: checked by `Mitm::check` and `rank::check`, the Rust mirrors of
  the Lean checkers (`utmost rank 4 2 --from … --certs … --no-search`).
- **run**: checked by running the machine, over the range stated.
- **hand**: an argument by hand, not checked by a program.
- **guess**: believed, not checked.

Files: certificates in `../data/4x2-certs-docket.txt.gz` (unpack it with
`mkdir -p target && gunzip -c decidability/data/4x2-certs-docket.txt.gz >
target/4x2-certs-docket.txt` from the repository root; where this note writes
`../data/4x2-certs-docket.txt` it means that file unpacked); scripts and run
records in `../docket4x2/`. The partial certificate files the runs wrote
there (`*.certs`, 14 MB) are not kept: every certificate that passed is a
line of the one file.

## Log

Findings are appended here as they come, newest last; the summary at the
end of the file is rewritten from them.

- The 141 split as 109 `timeout`, 30 `no-rank`, 2 `no-closed-set`. Of the
  30 `no-rank`, 24 have a closed set with one state a side and 14
  transitions: the search took the *empty* set (every start up to span 6
  halts) and the rank has nothing to condition on but the machine state and
  the head symbol. This is the situation of the `(2, 3)` docket.
- **The 30 `no-rank` machines, menu of single labellings** (`docket --menu`
  through `../docket4x2/menu.py`, 100 s a machine, one thread): 24 get a
  rank, each over the default closed set refined by one menu automaton
  (rust: `utmost rank 4 2 --from … --certs … --no-search` reads and checks
  all 24). By labelling: one cell on the right 14, one cell on the left 3,
  one cell on both 1, two cells on the right 1, two on both 2, and one each
  of `r1` (parity of the run of ones at the head, right), `p1` (parity of
  the run of blanks at the head, right) and `has1` (whether the right
  half-tape is blank). Three get no rank from the menu and three do not
  finish it in 100 s. Slowest halts by span are in
  `../docket4x2/triage/stuck.growth.tsv`: of the 30, 26 grow linearly or
  quadratically and two double every two cells
  (`---0LB_0RC1LA_1RD0RD_1LB1RD`, `0LB---_0RC0LA_0RD1LA_1LB1RC`: pair
  counters, settled by `r1` and by one cell on the right).
- **The 109 timeouts at 120 s** (`../docket4x2/triage.py`, three threads,
  batches of 12): in the first three batches 12 of 36 get a certificate from
  the default search and nearly all the rest come back as `no-rank`, not
  `timeout`. So the 30 s limit hid the reason: most of the 109 are stuck in
  the same way as the 30, on a closed set too coarse for a rank.
- **`0LB---_1RC1RB_1LD0RC_1LA1LC` (no closed set), first reading (hand,
  with traces).** `B` runs right over ones and `C` runs right erasing ones;
  each writes a one on the blank that ends its run. The return fills four
  cells every six steps (`D0 A0 B0 C0 D1 C0`). Two ways of not halting show
  among the starts of span 6 (run: `../docket4x2/fates.py`, 250 of 512 not
  halted after 3,000 steps): a cycler on a blank left half-tape,
  `C:[0] x → C:[0] 1111 x` in six steps for any `x`; and a traveller,
  `A: u 1 [0] 1^j 0 v → A: u 1 1 [0] 1^j v` when `j ≡ 2 (mod 4)`, which eats
  blanks of `v` and merges with the next run of ones it meets. For other
  `j` the fill ends by a halt (`j ≡ 1`) or by `C` erasing leftward into
  `u`. So the set turns on run lengths modulo 4, which no candidate of the
  search follows. Not finished.
- **`0LB---_1RC1RB_1LD0RC_1LA1LC` has a certificate (rust).** Sides written
  by hand from the reading above: on the left, whether the half-tape is
  blank, is exactly `1`, ends in a one, in `1 0^i` or in `1 0^i 1`, with `i`
  modulo 4 (11 states); on the right, `1^a` or `0 1^a` before blanks with
  `a` modulo 4, everything else one state (10 states), times a window of
  three cells (`--rwin 3`), which the cycler on a blank left needs. The
  greatest closed set over them (`--regrow`) has 234 of 1,760 classes and
  leaves no start up to span 10 unresolved (run: `--growth 10`; slowest halt
  106 steps), and the default rank search finds 7 levels over 2,703
  transitions in 0.2 s. So the halting set depends on run lengths modulo 4
  through a stack of ones (the traveller pushes a one when `j ≡ 2`, pops
  when `j ≡ 3, 0`), and the rank still exists: the set only has to hold the
  two final behaviours, not every tape that never halts.
- **`0LB---_1RC0RD_1LD0RB_0RC0LA` (no closed set) has a certificate
  (rust).** Two cyclers (run: `fates.py`, span 6): on a blank left
  half-tape `A:[0] x → A:[0] 01 x` in four steps for any `x`; and a glider,
  `D:[0]10101` with blanks to its right, which is the same six cells
  further right 42 steps later and never reads what it leaves behind.
  `../docket4x2/cycler.py` turns the two into side automata the way
  `docket2x3/noset/m2_sides.py` did for one machine: for each step of a
  period, the exact half-tape on the side the cycler moves into and, on the
  side it leaves, the cells the rest of the period still visits. Over them
  and two cells on the right (`--rwin 2`) the greatest closed set leaves no
  start up to span 10 unresolved (slowest halt 91) and the default search
  finds 13 levels over 3,764 transitions. Without the two cells: no rank,
  600 transitions left.
- **`---0LB_1LB1LC_1RD0LD_0LA0RB`: a sweeper that turns on a length modulo
  3 (hand, from the table and one trace; certificate rust).** Only `C0` and
  `D1` move right. A blank inside a block of ones travels right one cell
  every three steps (`0 B:[1] z → 1 0 B:[z]`) until `B` meets a second
  blank, fills both and returns. Returning, `B` jumps three ones at a time
  (`w 1 1 B:[1] → B:[w] 1 1 1`), so what it finds at the left end of the
  block goes by the block's length modulo 3: it fills the blank there and
  runs on left, or bounces and starts another round, or `A` tests the cell
  two places out and halts on a blank. On blank surroundings a round uses
  nothing up, and the number of rounds in a row is bounded only because the
  length changes residue. No menu labelling, window up to (3, 3) or pair of
  parities gives a rank (17 to 33 transitions left). The labelling that
  does is the mechanism: on each side, the length modulo 3 of the run of
  ones next to the head, with whether the half-tape is that run alone
  (`q3`, 8 states; `ladder.py` writes it). On both sides: 26 levels over
  1,512 transitions. `q3` on one side only leaves 28 or 33.
  So the menu wants run lengths modulo 3 and 4 as well as parities; the
  ladder now has `qK` and `zK` (runs of ones, runs of blanks) for
  `K = 2, 3, 4`.
- **The 109 timeouts at 120 s, complete** (`../docket4x2/triage/slow120/`):
  25 get a certificate from the default search, 75 end as `no-rank` and 9
  still time out. Median closed set of the 84 left: 524 class transitions;
  the largest 52,893.
- **Kernel.** The three certificates built so far (the two machines with no
  closed set and the modulo-3 sweeper), each emitted by `docket --line …
  --lean` and checked with `lean` against the built `Utmost.Rank`: all pass
  `decide +kernel`, `#print axioms` gives `propext` and `Quot.sound` (4 s
  and 1.3 GB, 15 s and 3.6 GB, 8 s and 2.0 GB; weights 51,884, 133,632 and
  136,032).
- **`---1LB_1RC0LC_1LD1RC_0RA1LA`** (empty closed set, quadratic): no menu
  labelling works, `q3` on both sides does at once (rust).
- **`0LB---_0LC0RC_0RD1LA_1RB0RB`: the default closed set is incomplete.**
  4 starts of span 9 and 31 of span 10 neither halt nor enter it (run:
  `--growth 10`). They end in a glider the span-6 survey never meets:
  from `C:11110011[0]` the left block of ones is used up one at a time and
  then `1 0^6 1 000 [0]` travels right, three cells every 87 steps. With
  the glider's shapes added (`cycler.py --prod`, `--regrow`) no start up to
  span 11 is unresolved, and the rank search then leaves 2,029 of 12,317
  transitions at 400,000 conflicts. Not finished.
- **Menu on the 84 left by the 120 s rerun** (90 s a machine, 250,000
  conflicts a search, stopped after 63 machines because a failing search
  uses its whole budget): 32 get a rank. One cell on the right 18, one on
  the left 7, one on both 1, two on the right 4, two on the left 1, `p1` on
  the right 1.
- **Beyond the menu, four more** (rust): `---1LB_1LC1RD_1LA0LC_1RA0RB`
  (`--lwin 3 --rwin 1`) and `---1LB_1RC1LD_1LA1RB_0LC0RC` (`--lwin 3 --rwin
  2`), both linear-time zigzags with an empty closed set, as in `(2, 3)`
  where three cells were what the zigzags wanted;
  `---1LB_1RC0LC_1LD1RC_0RA1LA` (`q3` both sides); and the one machine of
  the sample whose halting time doubles with every cell,
  `---0LB_0RC1LD_1RC0LD_0LC0LA` (`q3` on the left, `z3` on the right: runs
  of ones modulo 3 behind the head, runs of blanks modulo 3 ahead).
- **Additive ranks do not reach the zigzags.** For the four machines the
  menu and the run lengths left, `docket2x3/lprank.py` (levels that add one
  weight per cell, by linear programming, weights unbounded) stops after
  one level over windows of 1, 2 and 3 cells on both sides, with 31 to 337
  transitions left (run). So what the search lacks there is not the size
  of the entries.
- **Closed sets that are incomplete.** `--growth 9` over the 84
  (`../docket4x2/triage/slow.*.growth.tsv`): six machines have starts of
  span 7 to 10 that neither halt nor enter the default closed set, which
  was fitted to span 6
  (`../docket4x2/menu/incomplete.list`). No rank can exist over such a set.
  For the other 78 nothing is unresolved up to span 9 or 10. Slowest halts:
  one machine doubles per cell (above); all the others grow linearly or
  quadratically, the largest 421 steps at span 9.
- **Quick rungs on the 50 the menu left** (`ladder.py --rungs
  quick,minquick`, 20 s a search, four jobs, 14 minutes): 17 get a rank
  (one cell on both sides 5, on the right 4, on the left 2, two on the
  left 2, two on both 1, `q2` on both 2, and one over the minimized closed
  set with no labelling), 33 do not.
- **Rust check of everything so far**: 102 certificates in
  `../data/4x2-certs-docket.txt`, all read and checked by `utmost rank 4 2
  --from … --certs … --no-search`.
- **The six incomplete closed sets are completed by their cyclers.**
  `../docket4x2/fixset.py` asks the probe for the unresolved starts of span
  up to 9, follows each into its cycle, adds the cycle's shapes to the side
  automata and regrows the set, until nothing is unresolved: all six end
  with no start up to span 9 unresolved (run). The cyclers are gliders and
  one-sided travellers that the span-6 survey does not reach, such as
  `---1LB_0LC0RB_1RC1RD_0LA1LD` from `A:[1]01011001`: a head pattern
  `0101011` that moves left 15 steps a period, leaving ones behind.
- **Run lengths and windows of three on the 16 small ones the quick rungs
  left** (`--rungs runs,windows,mixed`): 11 more. `z3` on the left with
  `q3` on the right 4, `z3` on both 2, `q4` with `z4` 1, `z2` on both 1,
  three cells on the left with one on the right 2, one with two 1.
- **Closed sets built from cyclers are far smaller than the search's.**
  `---0LB_1RC0LA_1RD1LC_1RB0LD` had the largest closed set of the sample,
  25 by 205 states and 52,893 class transitions, and no rank in 120 s. Its
  small starts end in two cyclers only (run: `autocycler.py`, span 6): the
  head running right over blanks, three cells every three steps, and a
  pattern that moves left three cells every 21 steps. The greatest closed
  set over the shapes of those two is 7 by 11 states, leaves no start up
  to span 9 unresolved, and has a rank of 8 levels over 839 transitions,
  found at once (rust). `autoset.sh` does this for a list: of the 22
  machines then open (17 with large sets), 19 get a complete closed set
  this way and 7 of those a rank from the quick rungs; 3 have runs that
  never halt and never cycle (bouncers: the head shuttles between a wall
  and an end that moves away), which the construction does not cover.
- **Free loops.** `spikes.py` runs each open machine on `q: … 1^n …` for
  `n` from 40 to 104, six placements of the head, every state: in no
  family is the slowest halt more than 2.4 times the median one, and the
  starts that do not halt within 40,000 steps come in whole residue classes
  (16, 22 or 32 of 65) beside halts of a few hundred steps. The known free
  loop `---0LB_1RB1RC_1LA0RD_1LA1RD` gives a ratio of 4 with a quarter of
  the lengths past the cap. So nothing here looks like a free loop on a
  single block; a loop that needs a more particular tape is not excluded.
- **Rust check**: 122 certificates, all accepted.
- **Rungs over the cycler-built sets.** The run-length and window rungs
  over the 19 cycler-built closed sets give 5 more ranks, and the four
  incomplete sets left over, rebuilt from scratch by `autoset.sh`, none:
  127 certified. A last pass of parity and mixed rungs on the seven small
  open machines, and a search of 2,000,000 conflicts on each over three
  labellings, find nothing: the solver gives up in 10 to 15 s, so these
  are not short of search time.
- **Kernel**: three certificates over cycler-built closed sets
  (`---0LB_1RC0LA_1RD1LC_1RB0LD`, `---0LB_1RC1LD_1RB0LC_1LB0LA`,
  `0LB---_1LB1RC_1LD1RD_1LA0RD`) emitted and checked with `lean`: 2 s,
  1 s and 9 s, 0.9, 0.7 and 2.1 GB, axioms `[propext, Quot.sound]`.
- **A long glider.** `0LB---_0LC0RC_0RD1LA_1RB0RB` from `C:111001111[0]`
  is a cycler of period 429 and shift 11 (trail `10001000000` repeated);
  `cycler.py` looked for periods up to 400 only and now takes
  `CYCLER_PMAX`. With it the closed set is complete to span 14 (run) at
  159 by 91 states, too large for the rank search.
- **A carrier of blocks of every length: a new kind, certified.**
  `---1LB_0LC0RB_1RC1RD_0LA1LD` has, for every `k ≥ 1`, a glider from
  `B:101[0](10)^k 11` of period `30 + 12k` and shift −2 (run, `k` up to
  12): the head shuttles across a block `(10)^k`, moving it two cells left
  a round and leaving ones behind. A closed set built from cyclers holds
  the block lengths met so far and is incomplete at the next span (span
  9, then 10 to 13, then 14). `../docket4x2/block.py 10 2` writes the left
  automaton for `0* (10)^a` followed by at most two more cells; on the
  right a seven-state automaton remembers whether the alternating stretch
  next to the head began at the blank end, after `11` or after `00`.
  Their product with the cycler sides, regrown, leaves no start up to
  span 16 unresolved (run), and with one cell on each side has a rank
  (rust; kernel: 26 s, 5.3 GB, axioms `[propext, Quot.sound]`). 128
  certified.
- **Last passes.** The block and stretch-origin labellings as a rung group
  (`ladder.py --rungs blocks`) on the twelve other open machines: nothing.
  Audits to span 14 (span 16 or 18 for five of them): every open machine
  has a closed set that leaves no start unresolved (run). Slowest halts by
  span, to span 18, correct the earlier reading of two machines:
  `0LA0RB_1RA0LC_1LD---_1LB0LD` is quadratic (… 179 228 348 348 399 553
  553), and `---1LB_0LC0LB_1LA0RD_1RC1RD`, on which every start halts,
  doubles every five cells (34 | 63 … 98 | 187 … 226 | 439 … 472 at spans
  4 | 5–9 | 10–14 | 15–18): exponential.

## Summary

### Numbers

Of the 141 sample machines with no certificate at 30 s, **128 now have
one** and 13 do not. All 128 are lines of `../data/4x2-certs-docket.txt`
and pass `utmost rank 4 2 --from ../data/4x2-core-sample4000-no-certificate.tsv
--certs ../data/4x2-certs-docket.txt --no-search` (rust). Seven were also
emitted as Lean and checked by the kernel, axioms `[propext, Quot.sound]`:
the four built by analysis and three over cycler-built closed sets.
`../data/4x2-docket-sample.tsv` has the route and the options for each
machine.

| route | machines |
| --- | ---: |
| the same search at 120 s | 25 |
| one labelling over the search's closed set (menu 59, ladder 26) | 85 |
| closed set built from the machine's cyclers, then a labelling | 14 |
| sides or labelling chosen from an analysis of the machine | 4 |
| no certificate | 13 |

The labellings of the 99 in rows two and three: one cell next to the
head, on one side or both, 52; two cells 15; three cells 7; the length of
the run of ones or of blanks next to the head modulo 2, 3 or 4 (the
tables `q2 q3 q4 z2 z3 z4` of `ladder.py`) 17; parity or presence of ones
4; none beyond the new closed set 4.

The 109 timeouts were mostly not slow: at 120 s, 25 finish, 75 end with
"no rank" and 9 time out again. What decides a machine is the labelling
and the size of the closed set, not the time given to the search.

### What the machines do

By halting time (slowest halt against span, run): four machines are
exponential, the one certified below and three of the open ones. The 13
open machines were followed to span 14 to 18; the other 103 that the
longer search left were read at span 9 or 10 only and look linear or
quadratic there, a range at which two of the counters were first misread,
so a slow counter among the certified ones is not excluded. The 25 of
the longer search were not profiled. No open machine shows the
signature of a free loop (`spikes.py`, run, blocks of 40 to 104 ones),
none needs an exempt set, and none shows irregular
halting times of the Collatz kind: **no machine of the sample looks like
an open problem** (run evidence over the ranges stated, not a proof for
the 13).

Kinds met, with the machine worked in the log:

- **Sweepers and zigzags that one, two or three cells settle** (74 of the
  99): the search's closed set is right and its classes are too coarse
  for a rank. `---1LB_1LC1RD_1LA0LC_1RA0RB`, three cells left and one
  right.
- **Run-length residues** (17): a pass changes a run by a fixed number of
  cells and what halts depends on the length modulo 2, 3 or 4.
  `---0LB_1LB1LC_1RD0LD_0LA0RB` (modulo 3 on both sides, 26 levels,
  kernel); the exponential `---0LB_0RC1LD_1RC0LD_0LC0LA` (`q3` left, `z3`
  right).
- **Travellers the search's survey misses** (no closed set, or one that
  is incomplete from span 7 to 10): gliders of period 42, 87 and 429 and
  one-sided travellers. `0LB---_1RC1RB_1LD0RC_1LA1LC` and
  `0LB---_1RC0RD_1LD0RB_0RC0LA` (kernel). `fixset.py` and `autoset.sh`
  now do this without a reading of the machine.
- **Closed sets that are right and far too large**: the search's set for
  `---0LB_1RC0LA_1RD1LC_1RB0LD` has 52,893 transitions, the one built
  from its two cyclers 839 (kernel).
- **A carrier of blocks of every length** (new here):
  `---1LB_0LC0RB_1RC1RD_0LA1LD`, one glider for each `k`, period
  `30 + 12k`. No finite list of cyclers completes the closed set; a block
  automaton does (`block.py`, kernel).

### What is left: 13

Each has a closed set with no start unresolved up to span 14 (run), so
for each the open part is the rank, or a closed set small enough to
search over.

- **Zigzags with a small closed set and no rank found** (8; linear or
  quadratic; two of them, the first and the last below, are decided
  since: see "The zigzags"). `0LA1LB_1RC1LA_1RD0RC_1RA---`: closed set of 2 by 2 states,
  50 transitions, slowest halt 115 steps at span 14, and no rank under
  any labelling tried at 2,000,000 conflicts. Read by hand: moving left
  the head skips blanks and pairs `11` and turns at a single `1`; moving
  right it erases a run, writes `11` after it, and halts if the cell
  after the first of them is already `1`. The others:
  `---1LB_0LC1LD_0RD0LA_1RC0LD`, `0LA0RB_1RA1LC_0LD---_1LB0LD`,
  `---1LB_1LC0LB_1RD0LA_0RD1RC`, `0LA0RB_1RA0LC_1LD---_1LB0LD`,
  `---0LB_1LC1RD_1LA1LC_1RB0RB`, `0LB1LC_1LA0RD_1LB---_1RB0RB` (2,644
  transitions), `---0LB_0LC1RC_1LA0RD_1RD1RC` (1,130). The additive
  ranks of `lprank.py` stop after one level on the four tried. Guess: a
  rank exists for each and wants a labelling read off the machine's
  macro rules, as the modulo-3 sweeper did.
- **Counters** (3; exponential). `0LA1RB_0RC1RD_1LA0RB_0RB---`: a binary
  counter on alternate cells to the right of a wall, which halts when a
  carry meets a `1` in the wrong place; from `A:1[0]` it counts for ever,
  the right end advancing at steps 8, 22, 52, 114, 240, … (run to 32,739),
  so its non-halting runs are not cyclers. `0LA1RB_0RC---_1LA0RD_0RB0LD`
  does the same three cells at a time (run: its right end advances at
  steps 8, 25, 62, 139, 296, 613, … to 40,917). `---1LB_0LC0LB_1LA0RD_1RC1RD`
  halts from every start, in time that doubles every five cells. These
  belong with the counters of `4x2-open.md` and were not taken further.
- **A bouncer among the non-halting runs** (1).
  `0LB---_1RC0LC_0RD0RA_1LA1RB`: from `B:[0]` the tape grows as
  `(101110)^k` at both ends, quadratically; the search's closed set (12
  by 59) is complete and no rank is found over it.
- **A long glider** (1). `0LB---_0LC0RC_0RD1LA_1RB0RB`: period 429; the
  complete closed set has 159 by 91 states.

### Recipe

For a machine with no certificate at 30 s, in this order, each search at
20 to 40 s and 150,000 to 300,000 conflicts (a failing search uses its
whole budget, so small budgets matter more than the order):

1. `ladder.py --rungs quick`: one cell right, one left, one on both, two
   right, two left, `q3` both, `q2` both, two on both.
2. `utmost rank --time-limit 120` on what is left.
3. `ladder.py --rungs runs,windows` on closed sets under about 1,000
   transitions: run lengths modulo 3, 2, 4 on either side and mixed,
   windows up to three cells.
4. `CYCLER_PMAX=1500 autoset.sh`: the closed set from the cyclers of the
   starts up to span 6, completed for the starts up to span 9 (12 is
   better); then steps 1 and 3 over that set.
5. `docket … --growth 14` on what is left: unresolved starts at larger
   spans that are cyclers of a growing family mean a block carrier
   (`block.py`); starts that neither halt nor cycle mean a counter or a
   bouncer.

On the sample: steps 1 to 3 certify 110 of the 141, step 4 another 14,
analysis 4. The order of steps 1 and 2 was the reverse here; that step 1
would also settle most of the 25 of step 2 is a guess.

### Estimate for the class

The docket of the class is about 141/4,000 of 114,161: 4,000 machines
(3,400 to 4,700). The recipe without any analysis certifies 124 of 141,
88%; with the block automaton where step 5 calls for it, 125. What it
leaves is 13 to 16 of 4,000 sampled: 370 to 460 machines of the class by
the point estimate, 200 to 700 with the sampling error. By kind (guess,
from 13 machines): 230 zigzags that want a labelling of their own, 90
counters, and a few tens each of block carriers, bouncers and long
gliders. The sample is too small to exclude a kind rarer than one
machine in 1,300 of the core, about 90 machines.

### Tools

Scripts in `../docket4x2/`: `triage.py` (batch rerun), `menu.py` and
`ladder.py` (labellings; rung groups `quick minquick runs windows pairs
mixed blocks deep min`), `cycler.py`, `autocycler.py`, `fixset.py`,
`autoset.sh` (closed sets from cyclers), `block.py` (block automaton),
`tm.py`, `fates.py`, `slowest.py`, `spikes.py`, `growth.sh` (reading a
machine), `assemble.py` (the certificate file and the table).
`examples/docket.rs` was not changed: every labelling is passed as a
table to `--lprod` and `--rprod`.

## The triage of the whole core (2026-12-25)

After the sample: the certificate search at 5 s a machine over the whole
core left 5,950 machines without a certificate, 5,836 once the wide `typed`
route had taken its share. The trail prototype of "The zigzags" below
(`../docket4x2/trail.py --batch`, 120 types, 3 s a side) was run on all
5,836: a table for 4,586, none for 1,250 (run; the prototype is not proved).
`../data/4x2-core-uncertified.tsv` has a line for each, with `-` on both
sides for the 1,250. Of those 1,250, the 5 s search had cut off 1,187, found
a closed set and no rank for 53, and no closed set for 10. The six open
zigzags, the third counter and the glider are among the 1,250; the bouncer
has a table. The longer search and the recipe above have not been run on
the 1,250.

## Counters, the bouncer and the glider

Five of the thirteen, taken by hand, 2026-12-25. Each claim below is marked
**Lean** (kernel-checked, in `lean/Decidability/M4N2/Docket/`), **run** (with
its range), **hand** (worked on paper, at most checked against a trace) or
**guess**.

| machine | kind | state |
|---|---|---|
| `0LA1RB_0RC1RD_1LA0RB_0RB---` | wall counter, two cells a digit | decided (Lean, `CounterA.decided`) |
| `0LA1RB_0RC---_1LA0RD_0RB0LD` | wall counter, three cells a digit | decided (Lean, `CounterB.decided`) |
| `---1LB_0LC0LB_1LA0RD_1RC1RD` | counter that halts from every start | decided (Lean, `Halters.H2.decided`): `CounterC.halts_of_frontier` plus the frontier by a wall phase ([`4x2-h2.md`](4x2-h2.md)) |
| `0LB---_1RC0LC_0RD0RA_1LA1RB` | bouncer | open; no proof shape found |
| `0LB---_0LC0RC_0RD1LA_1RB0RB` | long glider | open; no proof shape found |

### The two wall counters

In both, `A` is 0 → 0LA, 1 → 1RB: it walks left over blanks, writes
nothing, and turns at the first `1`, the *wall*. With no `1` to its left it
walks for ever. The other states make a *pass* to the right from the wall.

`0LA1RB_0RC1RD_1LA0RB_0RB---` (hand, then Lean). The pass moves two cells at
a time over blanks. At the first pair that is not `00` it reads: `01`, erase
and go on; `10`, pass, and that `1` is the next wall; `11`, halt; and at `00`
past the last mark it writes the second cell and hands back to `A`, which
walks to the wall and starts the pass again. So the tape right of the wall is
a binary counter on alternate cells, and a run halts when a digit sits at the
wrong parity. The fate of a configuration depends on the parity of the
distance from the wall to the head and on the right half-tape, which the pass
reads once from left to right.

`0LA1RB_0RC---_1LA0RD_0RB0LD` (hand, then Lean). The same with three cells a
digit. `B`, `C`, `D` over blanks cycle with period three; `B` on a `1` halts;
`C` on a `1` erases it and goes on as `D`; `D` on a `1` erases it, steps back
and goes on as `C`; `C` on a blank writes it and hands back to `A`. On a
blank right half-tape only one of the three alignments counts for ever.

**The proof shape** (Lean, both). The search finds no rank over either closed
set (run: 116 of 795 transitions left at 20 s for the first, 614 of 1,644 at
25 s for the second), because every digit costs a walk back to the wall and a
pass over everything already counted. With state `A` exempt,
`utmost rank SPEC --exempt 'A:.*[.].*' --lean machine` finds a rank at once
(run: 2 levels in 0.09 s, 3 levels in 0.28 s; closed sets 3 by 32 and 5 by
29). What is left is to show that every configuration in state `A` halts or
enters the closed set, and that is a hand proof of about 250 lines:

- `walk`: `A` over `d` blanks reaches the wall and turns.
- `count`: the pass over a stretch of blanks, by induction on its length
  (the distance modulo 2 or 3 is all that survives).
- `classL_wall`: the left class of `0^d 1 L` in the closed set depends only
  on `d` modulo 2 or 3.
- `settles_B` (`settles_S` in the second): from a pass at distance `d` with
  right half-tape `R`, the run halts, or enters the closed set, by induction
  on `R`. Every case of the next two or three cells either halts, or leaves a
  shorter `R` at a known distance, or turns and comes back by `walk` and
  `count` to the same cell with a shorter `R`. At `R = []` the configuration
  is in the closed set or halts.

Both deciders are `Rank.decideOfReaches`: run until the machine halts or
enters the closed set. Against a plain run of 3,000 steps, on every tape of
one to eight cells with the head on each cell and in each state
(`../docket4x2/DeciderTest.lean`, run, 22 s for both): first machine 14,344
configurations, 5,436 halt, longest halting run 35 steps, 0 disagreements;
second 14,344, 9,117, 170, 0. `decided` and `decider` of both depend on
`propext` and `Quot.sound` only.

### The kind: a returner and a one-way pass

What made these two easy is not that they count. It is that (1) one state
only carries the head back to a wall and changes nothing, so exempting it
removes the quadratic part from the rank, and (2) the rest reads the right
half-tape once, so "every exempt configuration settles" is an induction on
that half-tape. The halting set is then regular in the right half-tape and in
the distance to the wall modulo a period.

**The test this would be** (hand; not built). On the transition table: a
state `q` with `(q, 0) → 0 d q` and `(q, 1) → 1 d' q'` for the other
direction `d'`; every other transition moves in direction `d'`, or hands
back to `q`, or steps back a bounded number of cells over cells it has just
written (the second machine's `D` on `1`). Then between two visits to the
wall the machine is a one-way finite transducer of the half-tape with one
counter used modulo its period over blanks, and halting is decided by a
finite automaton. As a Lean family this is a general form of the two files
(walk, count, the induction on `R`), with the transducer extracted from the
table; my estimate is 1,500 lines or more, by the size of
`lean/Utmost/Carry.lean`.

**Its reach is small** (run). Of the 141 sample machines with no certificate
at 30 s, 4 have such a state `q` at all, and only these two were still open:
about 1 in 2,000 of the core by the sample, some 50 machines of the class
(guess, from two machines). A family for it is not worth its size next to
two files of 250 lines. What does carry over is the method: for a machine
whose rank search fails, try `--exempt 'Q:.*[.].*'` for each state; a rank
then appears at once for every machine tried here, and the question becomes
whether the exempt state's configurations settle by an induction on a
half-tape that is read once. For the bouncer below they do not: every state
gives a rank (run, under 1.5 s each) and none gives an induction, because
the pass reads both half-tapes over and over.

### `---1LB_0LC0LB_1LA0RD_1RC1RD`: reduced to the frontier

`A`: 0 halts, 1 → 1LB. `B`: 0 → 0LC, 1 → 0LB. `C`: 0 → 1LA, 1 → 0RD.
`D`: 0 → 1RC, 1 → 1RD. Between two visits to `C` it applies one of two rules
(hand; they agree with every trace looked at):

```
R1   [1] 1^i 0 y      →  0 1^(i+1) [y]         a run of ones moves one cell right
R3   x 0 1^k 1 [0]    →  [x] 0^(k+1) 1 1       a run collapses to 11 at its right end
     0 [0]            halts
```

It halts from every start of up to 14 cells (run, `../docket4x2/counterc.py`:
917,504 starts). On `(11110)^n 11 [C:0]` it halts after 32, 91, 214, 465,
972, 1,991, 4,034, 8,125 steps for `n = 1 … 8` (run): each unit `11110`
doubles the time. The units are counted down as `11110 → 11010`, with a
reservoir of blanks and the pair `11` at the right end.

**What is proved** (Lean, `CounterC.lean`). A *frontier* configuration is `C`
on a blank with only blanks to its right, where R3 lengthens the tape. With
those exempt the search finds a rank over the empty closed set (run: 4
levels of dimensions 1, 2, 2, 1, in 0.01 s), so:

- `halts_of_frontier`: if the machine halts from every frontier
  configuration (`FrontierHalts`), it halts from every state and tape.
- `decided_of_frontier`: under the same hypothesis the run to the halt is a
  decider.

Both depend on `propext` and `Quot.sound` only. `FrontierHalts` is open, so
the machine is not decided.

**What failed, and why.**

- No rank at all without the exemption (run: 13 of 14 transitions left over
  the trivial sides). With the right half-tape labelled by pairs counted from
  its end (the invariant below; `--rprod 0,3/2,3/1,4/4,1/5,5/4,4`) the search
  gets 9 levels and stops with 55 of 84 transitions left (run, 400,000
  conflicts; adding one or two window cells on either side does no better).
- A class function that falls only at the frontier (`Utmost/Descent.lean`)
  cannot exist: the number of frontier visits of a run is not bounded. The
  family above makes `n + 1` of them (run, `n ≤ 8`).

**A potential** (hand, then run). With cell positions growing to the right,

```
U = 2 · Σ over the ones of 2^(−pos)  −  2^(−head)
```

is strictly smaller at each visit to `C` than at the one before: R1 moves a
one to the right, and R3 pays for the one it writes with the head's move
left (the worst case is `k = 0`, a change of `−5 · 2^(−p)` for the head at
`p`). Run: 5,204,048 consecutive visits over every start of 14 cells, no
exception. There is also a form that falls at every single step,
`8 · Σ 2^(−pos) + a_q · 2^(−head)` with `a = (−7, −4, −4, 7)` for `A` to `D`
(run: 3,597,176 steps over every start of 12 cells). With weights `ρ^pos`
the seven inequalities on the coefficients have a solution only for
`2ρ³ + ρ⁴ ≤ 1`, `ρ` below about 0.72 (hand), and with the coefficients above
the weight must shrink by a factor between 7/4 and 4 at every cell, so the
weights of the stepwise form cannot be cut off. Such a potential is not
bounded away from its limit: `U` takes values in multiples of `2^(−e)` for
the right end `e` of the tape, and `e` grows by two at every frontier visit.
A strictly falling `U` does not by itself forbid an infinite run.

**What the potential does give** (hand). Cut the weights off at a fixed cell
`B` (weight `2^(B−pos)` up to `B`, zero beyond). At the level of R1 and R3
the cut potential never rises, and it falls at every rule that starts or
lands at or left of `B`, with one exception that moves the head past `B`.
So a run has finitely many such rules for each `B`: in an infinite run the
head would end up to the right of every cell for good.

**What is missing: the machine cannot drift right for ever.** Run, every
start of up to 14 cells: at every frontier visit the run of ones next to the
head starts at most two cells past the right end `E0` of the start
(`counterc.py frontier`: 648,079 visits, largest `b − E0` is 1 for the blank
`b` before that run). If that holds in general, the cut potential at
`B = E0 + 1` falls at every frontier visit and the machine halts. Why it
holds (run to 11 cells, `counterc.py shapes`; hand for the mechanism): what
the machine builds to the right of `E0` is a string of pairs `00` and `11`
counted from the right end, a binary counter with doubled digits, least
significant digit nearest the input. A lone `1` arriving from the left
increments it (`[1] 0 11 (11)^a 00 → 0 [1] (00)^(a+1) 11`), and `C` stands on
a `1` in that region only on its first cell.

**The plan for `FrontierHalts`** (guess that it goes through; perhaps 1,000
lines). (1) R1 and R3 as `Reaches` lemmas, by induction on `i` and `k`.
(2) The frontier-to-frontier map on the left half-tape `L = 1^(k+1) 0 rest`:
the next frontier configuration has `k' ≥ k + 2` and a `rest'` no longer than
`rest`, and smaller as a binary number when the lengths agree; induction on
(length, value) of `rest`. (3) For (2), the invariant of pairs to the right
of a fixed cell, with the three or four forms the head takes when it is
inside that region; the left of that cell is arbitrary, and the cases where
a run of ones crosses the boundary are where the work is.

**The invariant as a certificate: tried, not found.** Take a copy of the
machine on four symbols, a bit and a mark that no step changes, with `A` on
a blank walking left for ever in place of the halt and one halt, `C` on an
unmarked `1`: `0LA1LB2LA3LB_0LC0LB2LC2LB_1LA---3LA2RD_1RC1RD3RC3RD`
(symbols 0, 1 unmarked, 2, 3 marked). Mark the start's span and one blank to
its right. This machine never halts from such a start (run,
`counterc.py marked`: 40,960 starts of 10 cells), which is the claim "`C`
never stands on a `1` more than one cell past the start" as a non-halting
problem; a closed set for it that holds every such start would be the
invariant, checked by the kernel. `utmost decide` finds closed sets for it
in 0.6 s (4 by 1 up to 42 by 8 side states), but they only absorb the starts
later: 6,349 to 10,580 of the 14,344 marked starts of up to 8 cells lie
inside (run). The greatest closed set over side automata written by hand
from the pairs (9 by 19 states; with windows of up to three cells, 112 by
251) holds 1,275 to 3,939 of them (run). So the pairs alone are not the
invariant. What else it needs, the parity of a run of ones that crosses the
boundary at least, I did not pin down.

### `0LB---_1RC0LC_0RD0RA_1LA1RB`: the bouncer

`A`: 0 → 0LB, 1 halts. `B`: 0 → 1RC, 1 → 0LC. `C`: 0 → 0RD, 1 → 0RA.
`D`: 0 → 1LA, 1 → 1RB. Seen from state `B` (hand; b2, b3, b5, b6 checked on
a trace of 172 steps from `B:[0]`):

```
b1   w 0 [0] 0 0  →  [w] 0 1 0 1        1 [0] 0 0  →  [0] 0 0 1
b2   [0] 0 1 z    →  1 0 1 [z]
b3   [0] 1 0      →  1 [0] 0
b4   [0] 1 1      halts
b5   v 0 [1]      →  [v] 0 1
b6   1 [1]        →  [0] 0
```

From `B:[0]` the tape grows as `(101110)^k` at both ends; the head reaches a
new end at steps 8, 16, 40, 57, 96, 122, 172, 204, 272, … (run).

**What failed.**

- The rank search over the complete closed set (12 by 59, `--minimize`):
  39 levels, then 1,271 of 9,286 transitions left at 200,000 conflicts (run,
  36 s).
- Additive ranks by `lprank.py`: one level, then stuck with 5,427 of 9,286
  left; with windows of one to three cells on either side, 2,927 to 8,372
  left (run, 16 combinations).
- Exempting a whole state, or a state on one symbol: a rank in under 1.5 s
  for each of the eight (run), and no use, since every sweep passes through
  every state and "the exempt configurations settle" is then the whole
  problem.
- Exempting a thin frontier (a state on a symbol at the end of the tape, 16
  choices, 12 s each): no rank; the fewest left are 638 for `C` or `D` on a
  blank at the right end (run).

**Why** (hand and guess). A halting run can be a bouncer inside a stretch of
raw blanks: from `B:1 0^10 [0]` the head visits the right end 6 times before
it halts, and the count grows by one for every two cells (run: 4, 5, 6
visits at spans 8, 10, 12; slowest halts 376, 412, 597 steps there). A rank has to count
the raw cells that are left, and falls only as they are used up; but raw
cells are arbitrary, and nothing a small side automaton sees tells them from
the pattern the machine writes. The machine has no state that only returns,
and no half-tape that is read once. The proof I would try next is a
potential, as for the counter above: weights per cell and per state with
some quantity that falls at every step outside the closed set. I did not
find one.

### `0LB---_0LC0RC_0RD1LA_1RB0RB`: the glider

`A`: 0 → 0LB, 1 halts. `B`: 0 → 0LC, 1 → 0RC. `C`: 0 → 0RD, 1 → 1LA.
`D`: 0 → 1RB, 1 → 0RB. Every third step is in `B`, and from `B` to `B`
(hand, checked on two traces of 450 and 660 steps):

```
g1   1 1 [0]      halts
g2   x 0 1 [0]    →  [x] 0 1 0          three cells left
g3   0 [0] y      →  0 1 [y]            one cell right
g4   x [1] 1      →  [x] 0 1            one cell left
g5   [1] 0 y z    →  0 0 ¬y [z]         three cells right
```

So the machine halts exactly when `B` stands on a blank with `11` to its
left. On a blank left half-tape g3 and g2 alternate and the head leaves
pairs `10` behind, two cells every six steps. When that stride lands on a
`1`, g5 turns the head and it rewrites the pairs as `1000`, then as `100`,
and sweeps over them several times before it comes back for the next cell on
the left. The left half-tape is eaten a cell or two at a time, and whether a
`11` on it is met in step (g1) or out of step (g2 lands on its second `1`)
depends on the phase of all that. From `D:11011001111[1]` the block `1111`
is gone by step 73, the two ones of the next block by steps 115 and 253, and
the run halts at step 663, when the stride meets the last `11` in step (run).

**What was done.**

- The complete closed set is rebuilt from the options recorded in
  `../docket4x2/menu/rest7.sides.tsv` in 0.05 s (run): 159 by 91 states,
  115,752 classes, 17,080 marked, 174,519 transitions outside.
  `--minimize` gives 159 by 89, so the set is close to as small as its
  language allows.
- Additive ranks by `lprank.py` over it: one level, strict on 135,177
  transitions, then stuck with 39,342 (run, 5.5 minutes).
- The rank search over it gave nothing in four minutes at 100,000 conflicts
  (run; stopped by the time limit).
- Slowest halts 189, 663, 741 steps at spans 10, 12, 14 (run).

**No proof shape found.** No state only returns, both half-tapes are
rewritten on every sweep, and a certificate over 98,672 unmarked classes is
past what the search does in ten minutes. A rank "over a labelling read off
the glider's structure" would have to know the three phases (`10`, `1000`,
`100`) and the head's stride through each; I did not get that far.

### What is left of these five

- `FrontierHalts` for `---1LB_0LC0LB_1LA0RD_1RC1RD`, with the plan above.
- The bouncer and the glider, both without a proof shape. For both the
  closed set is complete and small enough to check, and what is missing is
  any quantity that falls on the halting runs.

## The zigzags

The eight machines of "What is left" that are zigzags, taken up again on
2026-12-25. Three are decided in Lean. Five are open, and for those this
section says what was read off them and what did not work. Looking for
what the eight share led to a family, the *trail*, which takes none of the
six but, by a prototype that is not Lean, about 96% of the core.

Each claim below is marked: **lean** (kernel-checked, in the tree),
**run** (a computation, with its range), **hand** (argued from the
table or from traces), **guess**.

| # | machine | closed set (sides) | state |
|---|---|---|---|
| 1 | `0LA1LB_1RC1LA_1RD0RC_1RA---` | 3 by 1 | decided (lean) |
| 2 | `---1LB_0LC1LD_0RD0LA_1RC0LD` | 23 by 13 | open |
| 3 | `0LA0RB_1RA1LC_0LD---_1LB0LD` | 205 by 18 | open |
| 4 | `---1LB_1LC0LB_1RD0LA_0RD1RC` | 1 by 3 | open: reduced to one nested recursion ([`4x2-zigzag4.md`](4x2-zigzag4.md)) |
| 5 | `0LA0RB_1RA0LC_1LD---_1LB0LD` | 2 by 6 | closed by right scans and a weighted automaton ([`4x2-zigzag5.md`](4x2-zigzag5.md) §4) |
| 6 | `---0LB_1LC1RD_1LA1LC_1RB0RB` | 5 by 6 | decided (lean; [`4x2-zigzag6.md`](4x2-zigzag6.md)) |
| 7 | `0LB1LC_1LA0RD_1LB---_1RB0RB` | 43 by 29 | open: visits end, glider found, walk resolves in 9 steps (run) ([`4x2-zigzag7.md`](4x2-zigzag7.md)) |
| 8 | `---0LB_0LC1RC_1LA0RD_1RD1RC` | (not needed) | decided (lean) |

The closed sets are the ones `examples/docket.rs` finds by default, each
with no start unresolved up to span 6 (run).

### What is proved

- **Machine 8** (lean): `Decidability.M4N2.Docket.Zigzag8.decided :
  MachineDecidedBy machine decider`, by `Typed.decided_of_certs` on what
  `Typed.find 128 32 4096` gives. The machine was in the family `Typed`
  all along: its left margin holds the empty word and its right margin one
  of 77 words, the longest of 11 cells, and the routes of the class allow
  64 words. `decider` on axioms `propext`, `Quot.sound`; the kernel takes
  3 s for the test.
- **Machine 6** (lean): `Decidability.M4N2.Docket.Zigzag6.decided`, 704
  lines, from the argument of [`4x2-zigzag6.md`](4x2-zigzag6.md): visits to
  the left halt or come back, by induction on length; the run walks right;
  over blanks a kernel-checked table (a 7-cell prefix abstraction of the
  visits, 60 keys) bounds the walk by four visits to a halt or the glider.
  `decider` simulates until the machine halts or meets the glider, on
  `propext`, `Quot.sound`; the kernel takes under a second.
- **Machine 1** (lean): `Decidability.M4N2.Docket.Zigzag1.decided`, by
  hand, 450 lines. `decider` simulates until the machine halts or `A` or
  `B` is on a scan to the left that never turns (`closed`), and depends on
  `propext`, `Quot.sound`. The argument is in the next subsection.
- **`lean/Utmost/Local.lean`** (lean), which machine 1 uses and which is
  not about machine 1: `machineDecidedBy_of_stop` (a closed set given as
  any Boolean predicate with a proof that nothing in it halts, and a proof
  that every run halts or enters it, decide the machine by simulation) and
  `reaches_of_blank_right` (if the set does not look at the cells right of
  the head, it is enough to prove that every run from a blank right
  half-tape halts or enters it).

Each decider against `Utmost.run`, on every tape of exactly 8 cells with
the head on each cell, from every state (run; this covers the shorter
tapes, some of them more than once):

| machine | configurations | halt within 2,000 and within 20,000 steps | disagreements | time, interpreted |
|---|---|---|---|---|
| 1 | 8,192 | 5,568 | 0 | 40 s |
| 6 | 8,192 | 7,502 | 0 | 9 s |
| 8 | 8,192 | 5,057 | 0 | 57 s |

All finish on every tape tried. The same on 6 cells: 1,536
configurations, 943 and 989 halting for 1 and 8 and 1,435 for 6, no
disagreement, about a second.

### Machine 1, and why its proof has the shape it has

`A`: 0 → 0LA, 1 → 1LB. `B`: 0 → 1RC, 1 → 1LA. `C`: 0 → 1RD, 1 → 0RC.
`D`: 0 → 1RA, 1 halts.

`A` and `B` scan left without writing; `A` passes a 0 and `A` then `B`
pass `11`. The scan turns where `B` meets a 0. A turn is the rewriting
`0 1ⁿ 0 0 → 1 0ⁿ 1 1`, with `A` on the cell after, and a halt at
`0 1ⁿ 0 1` (hand; this is the reading of "What is left", made exact).

Three things carry the proof (lean, `Zigzag1.lean`):

1. **The closed set looks one way.** The only runs that do not halt are
   scans that never turn, and whether a scan turns depends on the cells
   left of the head alone. So cells right of the head of which nothing is
   known can be dealt with one at a time, by induction on how many there
   are: the run agrees with the run on blanks until the head first steps
   onto one of them (`Utmost.reaches_append`).
2. **What the scan leaves behind is regular.** Call a stretch *paired* if
   it is made of 0s and `11`s (`Tok`). A scan moves the cells it passes to
   the right of the head unchanged, and what it passed was paired, or it
   would have turned. A turn on a paired right half-tape leaves it paired
   again but for the cells next to the head (`cscan`).
3. **The induction is on the other half-tape.** With a paired right
   half-tape, `main` proves that `A` on a cell and `B` on a cell next to a
   1 halt or enter the closed set, by induction on the left half-tape.
   After a turn the head is on a 0, and the next scan comes back to where
   the turn was, one cell further left (`after_turn`); or it is on a 1,
   and then a chain of turns three cells back eats the pairs of the right
   half-tape one or more at a time (`link`, `chain`), after which the
   machine halts within two turns or is back in the first case.

The longest halting run grows linearly in the span (run: 32 to 95 steps
at spans 2 to 11).

**Why no rank was found** (run, then guess). Over the 3 by 1 closed set
the search stops with 27 of 35 transitions unranked at 20,000 conflicts.
With labellings read off the rules above (the right half-tape by whether
it is paired so far, the left by the parity of its runs, with windows of
one and two cells) it stops with 99 to 378 transitions unranked at
300,000 conflicts. Guess: a rank exists. The proof above is a
lexicographic induction on (unknown cells on the right, the left
half-tape, the paired stretch a chain has left), and the middle term is
the whole left half-tape, which a turn does not shorten at the step where
the head is.

### What the other six do

Read from the tables and from traces of a few hundred steps (hand).

- **4**, `A`: 0 halts, 1 → 1LB. `B`: 0 → 1LC, 1 → 0LB. `C`: 0 → 1RD,
  1 → 0LA. `D`: 0 → 0RD, 1 → 1RC. The mirror image of machine 1 in its
  closed set: the runs that do not halt are `D` running right over blanks,
  whatever is on the left (1 by 3). Moving right, `D` passes 0s, and
  `D` then `C` turn `1 0` into `1 1` and go on: what they leave is paired.
  At `1 1` they turn: `C` erases the second 1 and `B` goes down the left
  half-tape. The descent reads it, nearest cell first, as blocks
  `1ᵃ 0 1 1`, each rewritten to `0ᵃ 1 0 1`, and ends at `1ᵃ 0 0`, which
  becomes `0ᵃ 1 1` with `D` sent back right, or at `1ᵃ 0 1 0`, where the
  machine halts. On the way back `D` and `C` fill the blocks in, and where
  a block had `a = 0` they turn again, inside the stretch they are
  rebuilding. What is missing is an invariant for the left half-tape that
  this preserves and a measure that a turn lowers. The blocks are a stack
  of counters and not a finite state: see "The trail" below. A lead
  (hand, not checked): a turn at the front always comes back to the front
  or halts, with `1 1` restored there, so the unread cells go down by two
  a turn and the induction on them is sound once the turn is known to end.
  Inside a turn a descent is recursive: at a block `1ᵃ 0 1 1` it calls the
  descent of what lies deeper, which comes back with `D` or with `C` on
  the kept 1; with `D` the block is filled in and the call returns, with
  `C` the 1 is erased and the machine halts or descends again one cell
  deeper. `reaches_of_blank_left` (`lean/Utmost/Local.lean`) gives the
  blank left half-tape to start from.
- **5**, `A`: 0 → 0LA, 1 → 0RB. `B`: 0 → 1RA, 1 → 0LC. `C`: 0 → 1LD,
  1 halts. `D`: 0 → 1LB, 1 → 0LD. A lone 1 with blanks on its right
  glides right for ever under `A` and `B`, one cell every three steps,
  and `A` on a blank left half-tape runs left for ever. The closed set
  is those two (2 by 6); the first does not look left.
- **3** is machine 5 with `B`: 1 → 1LC and `C`: 0 → 0LD. The same glider;
  the closed set found is much larger (205 by 18).
- **6**, `A`: 0 halts, 1 → 0LB. `B`: 0 → 1LC, 1 → 1RD. `C`: 0 → 1LA,
  1 → 1LC. `D`: 0 → 1RB, 1 → 0RB. Moving right `B` and `D` alternate, `B`
  wanting a 1 and `D` flipping the cell after it. Nearly every start
  halts (834 of 896 at span 6, run): moving left `C` passes ones, and
  halts at `0 0`. The runs that do not halt are one glider, `B` on
  `1 0 1 1` with blanks beyond, which moves one cell right every seven
  steps and leaves a 1 behind.
- **2**, `A`: 0 halts, 1 → 1LB. `B`: 0 → 0LC, 1 → 1LD. `C`: 0 → 0RD,
  1 → 0LA. `D`: 0 → 1RC, 1 → 0LD. Over blanks `C` and `D` alternate to
  the right for ever, writing `0 1`; `D` erases ones on its way left.
  A glider to the left as well. Closed set 23 by 13.
- **7**, `A`: 0 → 0LB, 1 → 1LC. `B`: 0 → 1LA, 1 → 0RD. `C`: 0 → 1LB,
  1 halts. `D`: 0 → 1RB, 1 → 0RB. Over blanks `A` and `B` alternate to
  the left for ever, writing `1 0`. Closed set 43 by 29.

### What they have in common

- **Two states alternate along one direction** (hand): `A`, `B` going left
  in 1 and 7; `D`, `C` or `C`, `D` going right in 4 and 2; `B`, `D` going
  right in 6; `A`, `B` carrying the glider in 3 and 5. So that scan
  handles the tape two cells at a time, and where it turns depends on the
  parity of a run. This is why the menu's labellings by run length modulo
  2 looked right and still did not give a rank.
- **One side is simple and the other is not** (run, `structure --typing`
  at the default bounds): on one side the margin holds one word (the right
  of 2, 3, 4, 5; the left of 6, 7, 8) or 20 words (the right of 1); on the
  other the words the head leaves have no finite typing that `Typed`
  finds. For machine 8 that was the limit of 64 words and nothing else.
  For the other seven the number of behaviours of the words on the open
  side grows with their length (run, for 1, 3, 4, 5 and 6: classes of all
  words of up to 10 cells under visits. The right side of machine 1 levels
  off at 57; the left side of machine 4 has 164, 268, 428 at 8, 9, 10
  cells).
- **The runs that do not halt are an escape or a glider**, and the set of
  them looks at one side only or nearly (run, the closed sets above; exact
  for 1 and 4, by one bit of the left half-tape for 5, by one cell for 6).
- **The halting runs are where the difficulty is.** With the simple side
  blank, the machine is a walk over the other side, and what it leaves
  behind it has to be remembered. For machine 1 a finite memory is enough
  (run: 50 types, next subsection). For the other six none was found with
  300 types on either side (run), and for machine 4 the rules above say
  why: the memory is the list of block lengths.

### The trail: a family this led to

The prototype is `../docket4x2/trail.py`. The family is now in Lean,
`lean/Utmost/Trail.lean`, with one condition more than the prototype checks
(`Typed`'s check 2 on the blank half, and the same condition on the walk's
own runs): [`4x2-trail.md`](4x2-trail.md).

Pick a side for the *trail*. Follow the machine as a walk over the other
side, one cell at a time: on the cell at the front it halts, or loops, or
moves on, and then that cell joins the trail; or it steps back onto the
trail, a *visit*, which ends or does not. A certificate is a typing of the
trails the walk makes, as in `Typed`: finitely many types, the type of a
trail with one more cell, and what a visit in each state does to a trail
of each type. It differs from `Typed` in three ways.

- The typing is asked only of the trails the walk makes and the visits it
  pays, from every state. `Typed` types a margin under every sequence of
  visits the cells given could send, and that is what fails on the open
  side of these machines. Here the cells given are not a window that stays;
  each joins the trail as the walk passes it.
- There are two empty trails to start from: blanks beyond (`blank`), and
  cells beyond of which nothing is known (`wall`). A visit that runs out
  of a trail over the wall puts the head on the first unknown cell with
  one fewer of them, which is an induction, the one of `Local.lean`
  without the condition on the closed set.
- No closed set and no rank. Given the table, the machine is a finite
  automaton over the unread side, and over the blanks beyond it the pairs
  (state, type) come round or the walk ends.

Soundness is argued by hand (the first check of `Typed`, and visits end by
induction on the trail) and tested (run): for every machine with a table
among 400 of the sample below, from every state on every tape of 6 cells
with the head on the cell next to the trail side, what the walk says
against a run of 3,000 steps, 102,400 starts with the
trail side blank and 511,440 with each of the 16 words of four cells
beyond it that the walk does not reach: no mismatch. The same for the 83
docket machines: 21,248 and 92,864 starts, no mismatch. The prototype
takes a visit that has not ended after 6,000 steps for one that never
ends; a checker would have to see the loop in the table.

What it takes (run, at most 120 types and 3 s a side):

| set | machines | with a table |
|---|---|---|
| the 13 left open | 13 | 3: both counters with a wall (6 and 11 types) and the bouncer (50); no zigzag |
| the docket sample still in the core | 125 | 83 (44 of the 52 of `menu`, 17 of 21 of `search-120s`, 12 of 23 of `ladder`, 5 of 12 cyclers) |
| 2,000 of the 91,814 of the core, at random | 2,000 | 1,921: 96.0%, 95.1% to 96.9% with the sampling error |

So about 88,000 of the core's 91,814 orbits (87,300 to 89,000), if the
prototype is right and the Lean test finds what it finds (guess, on that
condition). Of the 1,921 tables 689 have at most 8 types and 1,328 at
most 16. `trail/core2000.tsv` and `trail/docket125.tsv` have the lines.

Machine 1 has a table over the blank trail (50 types) and none over the
wall with 120 types, and its Lean proof is that case: the closed set that
does not look right stands in for the wall.

What a Lean version needs (guess at the size: that of `Typed.lean`):
`Typed.lemma1` and `lemma2` from a second base word, the walk and its
soundness, and a decider. The decider cannot be the abstract walk alone,
since after the head runs out of the trail it needs the cells as they are
then; it can be the simulation itself, run in step with the walk.

### What did not work

- Rank searches for machine 1 with labellings from its macro rules (run,
  above).
- A typing of trails by their behaviour to a fixed depth, depths 1 to 6:
  inconsistent, or over 200 types, at every depth for all eight on both
  sides (run). The
  search that works adds a distinguishing experiment only when the check
  finds two trails of one type that the walk treats differently.
- A trail typing for the six open zigzags: none with 120 types over both
  bases, none with 300 over blanks alone, either side (run).
- Machine 4 by the method of machine 1: the mirrored lemma is easy and
  the closed set is as simple, but the trail is not regular and no
  measure was found in the time given.

### Wider bounds for `Typed`

By `examples/structure.rs`, not the Lean test, on the 91,814 of the core
(run): with 128 words 755 more machines are in the case `Margin` or
`Typed`, with 256 words, 64 cells and 16,384 steps 1,014 more. Of the 125
docket machines in the core that is 2 and 3; of the 13 left open, machine
8 alone. The Lean test was run on machine 8 only.

### What is left

Five zigzags: 2, 3, 4, 5, 7 (2026-12-27: 6 is decided in Lean,
[`4x2-zigzag6.md`](4x2-zigzag6.md); 4 is reduced to whether one nested
recursion is total, [`4x2-zigzag4.md`](4x2-zigzag4.md)).
For 4 and 5 the closed set is small and
looks one way or nearly, so the mirror image of `reaches_of_blank_right`
applies and what is missing is the induction on the other half-tape. (For
6 the closed set looks both ways, and an induction on the cells right of a
head that has just stepped right took its place: `arrive` in
`Zigzag6.lean`.) For
2, 3 and 7 nothing beyond the tables above was read.
