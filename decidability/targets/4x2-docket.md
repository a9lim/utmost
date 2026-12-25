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

Files: certificates in `../data/4x2-certs-docket.txt`; scripts and run
records in `../docket4x2/`.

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
