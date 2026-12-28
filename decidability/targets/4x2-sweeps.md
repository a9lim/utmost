# (4, 2): the 217 sides that wait only on V (2026-12-28)

The 217 sides of `../data/4x2-tailsfree-pass.tsv` (212 holes) pass the walk
family's W and A once tails are left free; what they lack is a proof that a
visit on a tail ends. This lane starts from the sweep hypothesis of
`4x2-blocks.md` section 6 (a visit is one left sweep with bounded zigzags, a
turnaround and one right sweep back) and checks it by trace first. Scratch
is in the session scratchpad, `sweeps/` (`tr2.py` the visit simulator with
translated-cycler escapes, `survey2.py`, `survey3.py`, `st.py`, `st2.py`).

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

### 1. What has to be shown [hand]

Let R be the least set of tails holding the blank word and closed under
visits (a visit on `t ∈ R`, blanks beyond, that comes back leaves a word of
R). Two facts fix the target:

- **R is closed under taking the tail** (dropping the first cell): the
  content at depth 1 after `J` visits at depth 0 is what the sub-visits at
  depth 1 left, applied in order to the blank word, and each of those came
  back. So `t ∈ R` implies `t.tail ∈ R`.
- **Only visits on R matter.** A visit that never ends goes endlessly deep
  (the cell processes are bounded by `procOK`, through the table, which
  covers every visit that ends, by induction on its time). Past the end of
  its word, each visit of that endless chain is on a word of R (the cells
  there start blank and are changed only by earlier visits at that depth,
  which came back). Constructively this is Walk's induction on `|v|` for
  `v ++ u`, with R as the tails.

So the claim is exactly: visits on words of R end. The random-word
behaviour of a visit is irrelevant; a survey of random words (many turns,
some visits that do not end) says nothing about the claim.

### 2. Visits on tails are not single sweeps [ran]

`survey3.py`: the first 300 tails of each side, every left-entered state,
the visit's trajectory cut into down and up runs, ignoring reversals of at
most `w` cells. Sides by the most runs any visit has (0 = no turn at the
bottom, 1 = one sweep down and back, 3 = two rounds, ...):

| tolerance w | 0 | 1 | 2 | 3 | 4 | 5 | 6+ |
|---|---|---|---|---|---|---|---|
| 2 | 0 | 17 | 2 | 27 | 6 | 25 | 140 |
| 4 | 0 | 30 | 5 | 58 | 9 | 33 | 82 |
| 6 | 0 | 52 | 6 | 64 | 9 | 31 | 55 |
| 10 | 10 | 88 | 11 | 58 | 3 | 17 | 30 |

The first 300 tails are short on many sides (length 20 or so), so the
larger tolerances flatter them. The single-sweep shape holds on a minority.
Three shapes recur:

- **Sweepers.** `---1LB_1RC1LC_0LA0LD_1RB0RD R`: on `(011)^59` the visit
  from B goes to the end with zigzags of 2, past it by one cell, and back
  straight (829 steps, back `(101)^59 1`). One turn.
- **Counters.** `---0LB_0LC0RD_1LA1RC_1RB1RD R` (tails like
  `01010 (01)^7`): most visits read a few cells and come back; the tails
  grow at the far end by carries.
- **Rounds.** The same machine from D on `111 010110101`: a bouncer inside
  the visit. Each round sweeps down to the end of the word (zigzag 1 going
  down, `C.`/`A1`/`B.` zigzag going up), adds `1.` at the end and climbs
  back to a marker at the top, the run of 1s there, which it shortens by
  one; when the run is gone the climb goes out of the visit (157 steps, 3
  rounds, back `0 (01)^4 0 (01)^5`). `---0LB_0LC1LB_0RD1LA_1RC0LD L` on
  `111111111011` does 29 runs the same way, converting the 1s to `100`
  blocks one round each.

So a visit is generally a bounded-zigzag bouncer whose number of rounds is
a count held at the top of the word.

### 3. Seven sides have visits on tails that never end [ran]

`nonend.py`: the first 1,500 tails of each side, every left-entered state,
100,000 steps, translated cyclers looked for with windows of 8 and 32.
Seven sides have visits that do not end, and they look like real bouncers
going down (each round one cell deeper, `1.11.11.1` growing), not escapes:

    0LB---_0RC0LD_1RB0LC_1LB1LA L     41 visits, e.g. D on 10101101
    1LB---_1LC0RD_1RD0LA_1RB0RB R    747  D on 1101101
    0LB---_1LC0RD_1LA1LC_1RB0RB R     69
    0LB---_0LC1LA_1RD0LA_0RC0RD L    326
    ---0LB_1RC0LC_1LA0RD_1RB1RC R     75
    0LB---_1LC0RD_1LA0LB_1RB0RB R    100
    1LB---_1RC0LD_0RA0RB_1LB0LB L    138

No argument that visits on tails end can take these: the walk family's
decider would simulate them for ever. They need a stop condition of their
own (a bouncer on the visit side). That leaves 210 sides.

### 4. A frontier walk bounded by the top fails on a clean sweeper [ran]

`topwalk.py` tried the two-sided version of Walk's argument: a wall
induction over the word as written, then a walk over the fresh blanks past
it, with the up-sweep's sub-visits mirrored and bounded by the top of the
visit (keys `(q, (p, '$'|'+'))`, outcomes halt, top or return). It fails at
K = 2, 4, 6 on three sides, among them the sweeper
`---1LB_1RC1LC_0LA0LD_1RB0RD R`: the key `C:1101+` reaches itself, since
where an up-sweep stops depends on the content above the frontier beyond K
cells (`(110)*` there). It would need a regular description of that content,
which is what Extent's classes are, so this was dropped.

### 5. A single-sweep check passes 7 sides on all words, ~40 on tails [ran]

`sweepchk.py`: down contexts `(q, W)` with `W` the `w` cells above the
frontier (`T` above the top), each read of the frontier cell simulated in
the window (an advance, a turn, a halt or a loop); after a turn, up
contexts `(r, U)` reading the down outputs back in reverse, which have to
advance up to the top. On every word, with `w ≤ 8`, 7 sides pass:

    ---0LB_1RC1LD_1LA0RB_1RC1LA L   w1     1LA0RB_1LC1RA_0LD---_1RD0LB L   w7
    ---1LB_1LC1RC_1RD0LA_1LA0RB R   w1     1LA1RB_1LC0RA_1RA0LD_1LB--- R   w2
    ---1LB_1LC1RC_1RD0LA_1RB0RB R   w1     1LB---_0LC0LB_0RD1RA_1RC0LD R   w1
    ---1LB_1RC0LA_1LD0RD_1RB1LC L   w7

With the input of the down sweep limited to the 7-testable language of
1,500 sampled tails (`sweepk.py`; an estimate from above, since closure of
the language is not checked there), 40 sides pass at k = 7 (12 at k = 3, 22
at k = 5); on 36 of the 40, visits on random words of the language leave
words of it (`kclose.py`, 300 words each). Single sweeps are a minority
shape (section 2), and Extent's classes already describe the tails, so the
next step was Extent with more candidates rather than a new family.

### 6. Extent with a wider candidate set passes 19 more [ran, lean]

The `--search` that made `4x2-extent-pass.tsv` tried the learnt DFAs at
K = 3, 5 and the k-testable ones for k ≤ 5, on 150 sampled tails of length
≤ 24. `extw.py` (scratch) samples 400 tails of length ≤ 40 and tries
`DFA2`, the learnt DFAs at depth 1 and 2 and the k-testable ones for
k = 3..8, each at K = 5 and 7 with strata, 20 s per candidate. On the 40
sides of section 5 it passes 18, and 2 of the first 29 of the 217 (one in
both): **19 sides, 19 machines**, among them the clean sweeper
`---1LB_1RC1LC_0LA0LD_1RB0RD R` (learnt, depth 1, K = 7). Of the 19, 11
use a k-testable DFA with k ≥ 5 and 8 a learnt one; the certificates are
large (cost 4,207 to 47,126 by `extcert`'s count).

The 19 rows are appended to `../data/4x2-extent-pass.tsv` (rows 720 to 738),
so the parts emitted before stay as they were except the last, `Part66`.

The rest of the 217 was not searched on the Mac: the candidates that fail
take up to 20 s each, about 400 CPU-minutes for the lot, so the full search
waits for jobe.

Kernel-checked on the Mac: `extcert.py --emit decidability/data/4x2-extent-pass.tsv lean`
writes 82 parts; the new rows are in `Part66` to `Part81`, and
`lake build Generated.Extent.Part66 … Generated.Extent.Part81` builds them in
56 s wall, 8.2 CPU-minutes, no warnings. `#print axioms` on `x720_decided`
and `x738_decided`: `propext`, `Quot.sound`.

### 7. Short words simulated: a translated cycler from `1` [lean, ran, kernel]

On `---0LB_1RC1LD_1LA0RB_1RC1LA L`, which section 5's check passes on every
word, Extent fails with "a call cycle without net descent", and the cycle
is one key, `A:1 -> A:1` after growth 1 (`cyc.py`, scratch, prints the
failing components of the call graph). From A on the word `1` the visit
writes 0, goes down in B onto a blank, comes back with a 1 below, and goes
down in A onto that `1`: a translated cycler going down for ever. Through
the table it is a key calling itself after growth, which no measure takes;
only the blank word's visits were simulated, so the escape was not seen.
The same self-loop on a short exact key (`D:1`, `A:1111 <-> B:111`) turns
up on most of the single-sweep sides.

Lean (`Utmost/Extent.lean`): `Cert.sim : Nat := 0`. A full key of a tail
that describes one word of extent at most `sim` (`isSimA`) is a base case:
`vOK` runs `simAt` on it (Walk's `bsim` started on the word, its translated
cyclers in `tcs`, the table covering the outcome at every key describing
the word) in place of `keyT`, and `edgeOK` lets a sub-visit onto it through
without a measure. The keys stay closed under `proc`. `word_visit` is
`blank_visit` for any word, `sim_case` reads it out of `vOK`, and
`visitR_in` takes the simulated case before the measure, at the visit and
at each sub-visit. With `sim = 0` the checks are the old ones (`isSimA` is
`isBlankA`); `Part0`, `Part30` and `ExtentSamples` rebuild unchanged.
`#print axioms`: `propext`, `Quot.sound`. A certificate with its `sim`
line removed fails `decide`.

`extcert.py`: `Machine(..., sim=e)` simulates those visits
(`word_visit`, `sim_visits`, translated cyclers found past the word added
to `found`), drops the keys from the call graph, and the pass list takes
an eighth column (`-` or `e`).

On the 217 with `DFA2` (`extsim2.py`, scratch; seconds on the Mac):

- K = 3, 5, sim 1 to 3: 6 sides (rows 739 to 744, `Part81`, 17 s wall).
- K = 7, sim 5 or 7: 5 more. K = 9, sim 5 or 9: 7 more. K = 11, sim 5:
  3 more. By machine, 12 not in the pass list.
- Kernel [ran]: 8 of the 12 are rows 745 to 752 (`Part82` to `Part87`,
  15 to 57 s each). The other four were left out: the three at K = 11 have
  2 MB certificates, and the K = 9 one with sim 9
  (`---1LB_1RC0LA_1LD0RD_1RB1LC`, 458 KB) was at 47 GB after 9 minutes of
  `decide` when I stopped it, with the three K = 11 parts beside it at 6
  to 14 GB. `simAt` scans the whole table for every simulated word (to
  cover the outcome at each key that describes it), so its cost is the
  number of words times the table: 512 words times 2,300 keys there. Sim
  up to 5 (32 words) has been cheap.

So far 33 of the 212 machines: 19 by the wider candidates, 14 by the
simulated words.

### 8. Weights first, with short words simulated [ran, kernel]

`extw2.py` (scratch): `DFA2`, the weights 1s, 0s and extent with the
measure weighing the word first (`vw`, section 15 of `4x2-extent.md`), sim
`min(K, 5)` then 0, K = 3, 5, 7 (13 s on the Mac for the 182 open sides),
then K = 9 on the rest (100 s): **12 machines**, rows 753 to 764
(`Part88` to `Part90`, 61 s wall, all pass; axioms `propext`,
`Quot.sound`). Ten need the simulated words (without them: "a call cycle
without net descent"); the other two pass without at K = 7 and 9, past the
old weighted sweep's K = 3, 5. Most are the 1s at K = 3 or 5, with small
certificates (cost 500 to 11,000).

Running total: **45 of the 212 machines** (19 + 6 + 8 + 12), all in
`4x2-extent-pass.tsv` rows 720 to 764.

### 9. The refine lane's seven V' misses, and the 32 it decides [ran, kernel]

The refine lane (merged to main, `4x2-refine.md` section 5) found 7 sides
where Extent's A passes with run classes once V' is skipped, the obstacle
a tail word whose visit never comes back (on `1LB---_1LC1RD_0RD0LA_1LC0RB`
L, C on `[1]` is a translated cycler going down), and proposed simulating
exact tail words: that is `Cert.sim` (section 7). With their run classes
and `sim = 1` or 2 at K = 3, **5 of the 7 pass** (`runsim.py`, scratch).
Two of those machines were already rows here (from their other side); the
other three are rows 765 to 767 (`Part91`, 14 s; axioms `propext`,
`Quot.sound`): `---0LB_1RC1LD_1RD0LC_1LA0RC` R, `---0LB_1RC0LC_1LA0RD_1RB1RC`
L (whose other side is one of section 3's seven whose visits never end) and
`1LB---_1LC1RD_0RD0LA_1LC0RB` L. The other two,
`---0LB_1LC1RD_1RB0LD_1LA0RB` L and `1LA1RB_1LC0RA_1RA0LD_1LB---` L, fail
"a sub-visit after unbounded growth" at K up to 6 (the second is decided
here from its R side anyway).

`runcert.py` reads `extcert.parse_row`, which now has the sim column; its
`--emit` takes it (with sim 0 its parts are byte-identical to main's, and
the first 719 rows of `4x2-extent-pass.tsv` emit byte-identically too).
`ExtentRunBatch` rebuilds under the new checker (42 s wall, 4.3
CPU-minutes).

32 of the 212 are in `4x2-run-pass.tsv`; they are out of
`4x2-tailsfree-pass.tsv` now (185 sides, 180 machines). 6 of them are
also rows here, decided independently. Of the 180, this lane's rows 720 to
767 decide **42**; 138 machines are left.

### 10. Run classes from the tails' top runs, weights first [ran, kernel]

The refine lane's run classes (`runcert.py`: strip copies of a block from
the top of the rest, then a window of K2 cells; window weights `win` or
`per`) are a top-down classifier made into a reverse DFA, which is what
section 2's rounds want: the count a round consumes is a periodic run at
the top. `runcert.candidates` takes its blocks from the A walk's failing
cycle, which these sides do not have, so `runsim2.py` (scratch) takes them
from the top runs of 300 sampled tails (period up to 4, at least two
periods), the 4 commonest, the same kinds, K = 3, 4, 5, sim 3 and the
measure weighing the word first (`vw`), 8 s a candidate. Without `vw` the
window weights only rank the walk, and none of 24 sides passed.

On the 141 open sides (12 minutes on the Mac in two runs): **5 machines**,
rows 768 to 772 (`Part92` to `Part94`, 14 to 18 s each; axioms `propext`,
`Quot.sound`). Three pass without sim, and only with `vw`; one passes
with neither at K = 5 (`1LB---_1LC0LA_1LA0RD_0RB1RC`, which needed K = 11
and a 2 MB certificate with `DFA2` in section 7). Among them is
`---0LB_0LC1LB_0RD1LA_1RC0LD` L, section 2's example of rounds (29 runs
turning a run of 1s into `100` blocks one round each): block `011`, K2 = 2,
`win`, K = 3. So the rounds are not out of reach of the extent family when
the classes see the run on top and the weights count what breaks it.

Running total: rows 720 to 772, **47 of the 180** machines left after the
refine lane.

`tailruns.py` (in `docket4x2/`) is that search; on two of the five it gives
back their rows byte for byte.

### 11. Where the 133 stand [ran]

`4x2-tailsfree-pass.tsv` now holds only the open sides: 136 sides, 133
machines (less the refine lane's 32 and this lane's 47).

Two more searches on all 136 came back empty (Mac, 10 minutes each):
`tailruns.py` with the six commonest blocks and their rotations at K = 3,
and mixed run classes (`free_chain` with two stages, the top run and the
run below it, read greedily off the sampled tails; window weights of either
block; K2 1 or 2; K 3, 4; vw; sim 3). Their failures, by side:

| what V' meets | sides |
|---|---|
| only "a sub-visit after unbounded growth" | 104 |
| that and "a call cycle without net descent" | 13 |
| that and timeouts (8 s) | 11 |
| "the visit cell graph has a cycle" with others | 8 |

So on nearly all of them a cell process makes a sub-visit after the word
has grown past every bound the classes can see, at a level where the
stratum does not go down: the rounds of section 2, where each round turns
the count at the top into a longer word below and the next round runs over
it. The measure the extent family offers (stratum, then a weighted sum over
the word, then extent and potential) has to drop across that sub-visit,
and with weights read off one or two blocks at the top it does not. Two
directions that seem open, neither built: weights from a learnt automaton
over the whole tail language (the `extj.py` search, K to 9, staged for
jobe in `~/sweeps-lane` with `run.sh`, not run: jobe was full with the
class run and the film until 13:00 EST), and a lexicographic measure on
the count of rounds left, which is what the rounds machines actually spend.
The seven sides of section 3 whose visits never end need something else
again: a proof that their tails stay outside R.

The whole batch, all 772 rows of `4x2-extent-pass.tsv` (95 parts) under
the checker with `sim`: `lake build ExtentBatch` passes, 243 s wall, 38
CPU-minutes on the Mac.
