# (4, 2): group N's non-bouncers (2026-12-28)

The slice: of the 110 N holes left in `../data/4x2-holes-left.tsv`, the
machines that halt from everywhere, the translated cyclers, and the few left
unresolved by the N lane's survey (`4x2-neither.md` §1). The bouncers are the
bouncer lane's.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.
Scripts: `../docket4x2/` under `ev*` names. Scratch: the session scratchpad,
`ev/`.

## Log

### 0. Start

- 110 N holes left (group `N` in `4x2-holes-left.tsv`). The N lane's follow-up
  on jobe (`~/scratch/utmost-n/lane`, `ctl3-all.txt`) has, by 20:05, two OKs
  among them (`---1LB_1LC0RD_1LA0LB_1RB1LD`, `---1LB_1LC1RB_1RD0LB_1RA0RC`,
  both with `A:.*11.*[0]`), which land at their fold-in.

### 1. The sort, redone on the 110 [ran]

`evsim.c` (here): random configurations (100 at each of L = 8 to 128, 300,000
steps) and every configuration of 8 cells (30,000 steps), with a sound
translated-cycler check (records beyond the input, same state, cells from the
lowest visited between them to the record equal shifted) and a Brent cycle
check. 13 s on the Mac for all 110. Output `../data/4x2-everywhere-survey.tsv`
(machine, halted, tc, cycled, unresolved, slowest halt, its start, record-time
exponent of the worst unresolved run).

| class | machines |
|---|---|
| every run halted | 18 |
| every run halted or a translated cycler | 33 (one, `1LA0RB_0LC0RA_1LD---_1LB1RD`, also plain cyclers) |
| a few runs unresolved (1 to 9 of 8,692) | 5: slow halters or long transients |
| many unresolved (bouncers, counters) | 54, the bouncer lane's and the counters' |

The five near ones: `---1LB_1LC0LC_0RD1LB_0RA1RD` (1 unresolved; the survey's
1.19M-step halter), `1LA0LB_1LC---_0RD1RD_0LA0RC` (3),
`0LB---_0LC0RD_1RD1LC_1LA1RB` (5), `0LB---_0RC1LC_1RD1LD_1LA0RD` (5, records
quadratic), `0LA1RB_1LC1RC_1RD0LC_0RA---` (9, quadratic).

### 2. The nearest cell is the marker: `--refine 'A:.*1[0]1.*'` [ran]

`---0LB_1LA1LC_1RD0LC_1LA0RC` (halts from everywhere, slowest halt 9,655 from
128 cells) was the N lane's example of a machine whose rank must count between
two markers. Its runs are a bouncer inside an alternating `(10)^k` stretch that
widens until it eats the left word. The walls of an alternating stretch are
two equal neighbours, so the side automata need only know the nearest cell of
the half-tape beyond the cell they read. `'A:.*1[0]1.*'` gives exactly that on
both sides (2 x 2 side states), and the rank search finds a rank in 1.3 s
(8 levels, dimensions [1,2,3,3,1,2,1,2]). `'A:.*(00|11)(10)*[0]'` (the wall
spelled out) does not (78 transitions left).

The sweep (`evsweep.py`, sets `near`, `near2` = nearest two cells, `nearL`,
`nearR`, `mark11`, `mark00`, `alt`, `altnear`, 60 s each, first OK wins) over
the 56 of the slice, `near` on the Mac and the rest on jobe
(`~/scratch/everywhere/sw`):

- `near` (11): `---0LB_1LA1LC_1RD1RA_1LA0RC`, `---0LB_1LA1LC_1RD0LC_1LA0RC`,
  `---0LB_1LC1LD_1LA0RD_1RC0LD`, `---1LB_1LC1RB_1RD0LB_1RA0RC`,
  `---1LB_1RC1LD_0LD0RB_0LA1LC`, `---1LB_1RC1LD_1LD0RB_0LA0LC` (all halting
  from everywhere), and five with translated cyclers over learnt closed sets:
  `---0LB_0RB0LC_1RD0LA_1RC1LD`, `---1LB_0RC0RB_1LC0LD_1RB0LA`,
  `---1LB_1LA0RC_1RB0LD_1RD1LC`, `1LB---_1RC0LD_0RD0RB_1LB1RA`,
  `1LB---_1RC0LD_0RD1RC_1LA0RD`.
- `near2` takes four of the cluster `---?LB_1RC?LB_1LD0RB_?LA0L?`
  (`---0LB_1RC1LB_1LD0RB_1LA0LC`, `---0LB_1RC1LB_1LD0RB_1LA0LD`,
  `---1LB_1RC0LB_1LD0RB_0LA0LC`) and `---1LB_1LC0RD_1LA0LB_1RB1LD`;
  `altnear` (`(10)*[0](01)*` times near) `---0LB_1RC1LB_1LD0RB_0LA0LC`;
  `mark00` `---1LB_1RC1RD_1LD0RB_0LA0LC`.

The cluster's dynamics, by hand on `---0LB_1RC1LB_1LD0RB_1LA0LC`: both passes
over an alternating stretch complement it (right: C reads 1 writes 0, B reads 0
writes 1; left: D reads 1 writes 0, C reads 0 writes 1), C passes right through
a run of 1s unchanged in 3 steps a cell, and a round at the left moves a run of
1s one cell left (`0 1^j 0[D]` to `1^j 0 1`), eating the left word. The
stretch grows by 2 at the right end each round, so halting time is quadratic.

### 3. Translated cyclers: closed sets with free far ends [ran]

`evtc.py` (here) writes a closed set from the translated cyclers the machine's
own runs fall into: for a cycler found at records `t1 < t2` with `m` the lowest
cell visited between them, each configuration of `[t1, t2)` with the cells left
of `m` replaced by `.*` is a pattern, and the union over the period is closed
(the step out of `t2 - 1` lands in `t1`'s pattern shifted, the cells
`[m, m + d)` absorbed into `.*`). Patterns contained in others are dropped.
`---0LB_1RC0LD_1LA0RB_1RD0LC` gets 18 patterns (the glider `D:.*[0]`, the left
glider `{B:[0]0.*, C:1[0].*, A:[1]1.*}`, and a period-14 right glider with wake
`1^k 010`); `utmost rank --closed` accepts the set (10 x 8 side states, 65
marked classes, every start of span 6 halts or enters), but the rank stops with
138 transitions left, with or without `near`. The leftover transitions sit next
to the period-14 glider (right parts `001`, `101`), and some of those runs are
long (`C:1101[1]001` still runs at 200 steps).

(Correction to the above: `C:1101[1]001` enters the `D:.*[0]` glider at step
18; the leftover configurations halt or enter within a few dozen steps, so
what is short is the rank's reading of them, not the closed set.)

`evsweep.py` with the sets `tc` and `tcnear` (the `evtc.py` closed set, alone
or refined by `near`) over the 33 halting-or-cycling machines not yet taken:
two, `1LA0RB_0LC0RA_1LD---_1LB1RD` (whose cycles are plain cyclers: `tc`, 4
levels) and `1LB---_1LC0RD_1RD0LA_1LC1RB` (for which no learnt closed set
settles the small starts: `tcnear`, 13 levels). The other 31 stop for want of
a level.

### 4. The first batch, kernel-checked [lean]

21 holes, all of group N (`../data/4x2-everywhere-pass.tsv` says how each was
found; 12 halt from everywhere, 9 end in translated cyclers):
`../data/4x2-everywhere-certs.txt`, `evsweep.py --emit` into
`Generated.M4N2Everywhere`, theorems in `../data/4x2-everywhere-proved.tsv`,
Lake target `EverywhereBatch` (159 jobs, 64 s wall on the M5 Max with the main
checkout's `.lake` cloned in). `#print axioms` on all 21 `decided` theorems:
`[propext, Quot.sound]`. Two of them (`---1LB_1LC0RD_1LA0LB_1RB1LD`,
`---1LB_1LC1RB_1RD0LB_1RA0RC`) are also among the N lane's follow-up OKs.

### 5. What the SAT levels read, and a linear-programming search (`evlp.py`) [ran]

Decoding the rank of `---0LB_1LA1LC_1RD0LC_1LA0RC` (8 levels over 2 x 2
nearest-cell automata): level 1 is a constant per class; level 2 a run-length
counter on the right (reset to 0 at the first 1 of a run, +1 per further 1,
set to 1 by a 0, base vector `(1, 1)`); level 4 (d = 3, entries 2) doubles
coordinates, so it reads cells with weights `2^k`, a lexicographic order on
positions. `Rank.check` compares matrices entry by entry, so a level's
coefficient on a feature can only fall along the class graph, and the
representation matters, not just the value.

`evlp.py` (here) fixes the vectors instead (counts per automaton transition,
reset counters for walls and single transitions, over products of `nb`, `n1`,
`n2`, `n3`, `s11`, `s00`) and finds `W` level by level by linear programming:
weak on every live transition, strict on the largest set possible (two
solutions add, so one LP gives the largest), then rounded and checked exactly.
Its certificates go through `utmost rank 4 2 --certs` (checked) and emit as
usual (tested on a toy machine). On `---0LB_1LA1LC_1RD0LC_1LA0RC` it is
stuck after 1 to 4 levels whatever the automata, where SAT finds 8: linear
features with coordinate 0 held at 1 cannot express the doubling levels.
Not pursued further for now.

Lookahead features (`--look`: counts of cells by their own context and by a
small automaton run over the cells nearer the head: walls seen, a 1 seen, a 0
seen, distance capped at 3, so the counts partition the cells), with or
without cross terms: still stuck after 1 to 2 levels on
`---0LB_1LA1LC_1RD0LC_1LA0RC`. By hand the rank it wants is (defect position
x 2 + phase, then distance to the turn in the direction of motion), where the
defect is the one `11` in the alternating stretch, moving left about one cell
a round; at the turn the defect is consumed and re-made a step later, and
there no linear form over these features stays weakly monotone entry by
entry. Parked: what the SAT's d = 3 levels do there (coordinates folded into
coordinate 0) is the thing to copy, not more features.

### 6. More budget and bigger shapes do not help [ran]

`utmost rank --first-conflicts F` (new; the budget per shape for a level
strict on at least one live transition, 50,000 before) on
`---1LB_1RC0LD_1LD0RB_1RB1LA` with `near2`: F = 3,000,000 and 40M in all
gives 9 levels and 53 transitions left in 240 s, against 8 and 54 at the
default; shapes up to `5:1`, `3:4`, `2:4` give 8 levels and 54 left. On the
cluster's last machine `---1LB_1RC0LD_1LD0RB_0LA0LC` eight more refinement
combinations (near3, near2 times nonblank, 11/00 seen-markers, `(01)*`,
`1*`, `(1|10)*`) all stop with 50 to 90 transitions left; the left-over
transitions are the bouncer's own passes and turns.

`tcnear2` (evtc closed set, two nearest cells) takes
`---0LB_0LC1LD_1RC1RD_1LA0RC` (12 levels); `tcmark11`, `tcmark00` nothing
more on the Mac (30 s each).

### 7. Harvest, and what is left [ran]

The jobe sweep over the slice (`near2`, `nearL`, `nearR`, `mark11`,
`mark11R`, `mark00`, `altnear`, `alt`; 60 s each, 45 machines) ended at about
20:55 with nothing past what was already in the certificate file; the booking
in `NOW.md` is released. Two more sets on the Mac: `blk` and `blk2`, the
machine's own two commonest periodic blocks (`refine.py`'s `blocks`, e.g.
`A:(10)*[0](01)*`, `A:(110)*[0](011)*`) on both sides times the nearest
cell(s), 40 s each over the 34 left: nothing. `--grow-conflicts` and
`--all-conflicts` (new flags, 2,000 each by default) at 100,000 on the three
cluster-like all-halters: 7 to 9 levels, as before.

The batch is now 22 holes (the 21 of section 4 and
`---0LB_0LC1LD_1RC1RD_1LA0RC`, `tcnear2`).

The N lane's follow-up (`~/scratch/utmost-n/lane/ctl3-all.txt`, 56 machines
by 21:00) has three OKs, two of them ours (section 0) and
`0LA1RB_1RC0RA_0LD---_1RA1LD`, which is not in the slice.

Left in the slice, 34:

- halt from everywhere, 6: `---0LB_1LC1LB_1RD0RA_1LB0RC`,
  `---1LB_1RC0LD_1LD0RB_0LA0LC` and `---1LB_1RC0LD_1LD0RB_1RB1LA` (the
  defect-in-an-alternating-stretch kind, section 2), `0LB---_1LC1LB_1RD0RD_1LA1RC`,
  and two with halting times doubling every two cells,
  `---1LB_0LC0RA_0RD1LA_1LC1RD` and `---1LB_1LC0RA_0RD0LA_1LA1RD`.
- halt or end in a translated cycler, 23: in every one tried the left-over
  transitions are the bounces before the cycler starts (e.g.
  `---0LB_1RC0LD_1LB0RB_1RB0LA`: `C:1[1]101` bounces for 23 steps, then a
  period-6 glider writes `1`s to the right).
- slow halters, 5: `---1LB_1LC0LC_0RD1LB_0RA1RD`,
  `0LA1RB_1LC1RC_1RD0LC_0RA---`, `0LB---_0LC0RD_1RD1LC_1LA1RB`,
  `0LB---_0RC1LC_1RD1LD_1LA0RD`, `1LA0LB_1LC---_0RD1RD_0LA0RC`.

Collatz watch [hand]: nothing Collatz-like. The slow ones are counters.
`0LB---_0LC0RD_1RD1LC_1LA1RB` on its worst random tape (275,279 steps)
never grows the tape: it bounces inside the input, turning it into a
`(011)*` stretch that grows leftwards one block at a time, each block costing
about twice the last. `---1LB_0LC0RA_0RD1LA_1LC1RD` turns `(01)*` into
`(011)*` the same way, `1LA0LB_1LC---_0RD1RD_0LA0RC` turns `100100...` into
`0101...` with records growing x4, and `---1LB_1LC0LC_0RD1LB_0RA1RD` halts
from `B:1[0]011011010101` after 3,731 steps by a run of records
(14, 45, 172, 3731) that sweep a stretch of `1`s. No residue branches, no
expansion on some classes against contraction on others.

### 8. The T lane's tail language on these machines: four more [ran] [lean]

`tailcert.py --search` (the extent family with the tail language as its
classes; untried on group N before) over both sides of the 34 left, 6
processes, 6 min 20 s on the Mac: 4 sides pass, 45 fail, 18 have no stable
tail DFA. The four, one side each:

- `---1LB_0LA1LC_1RC1RD_1LA0RC` R, extent, K = 5 (halt or cycler)
- `1LA1LB_1RC0LB_0RD1RC_0RA---` L, extent, K = 13, 20 classes (halt or cycler)
- `---1LB_1LC0LC_0RD1LB_0RA1RD` L, lex, K = 5 (slow halter)
- `1LA0LB_1LC---_0RD1RD_0LA0RC` R, lex, K = 5 (slow halter, records x4)

So two of the five slow halters are extent machines after all: their slowness
is a counter on one side whose visits the tail classes see end. Rows in
`../data/4x2-everywhere-tail-pass.tsv`; `evsweep.py --emit ... TAILPASS`
writes them under `Generated.M4N2EverywhereTail` (its own namespace, beside
the T lane's `Generated.ExtentTail`) and appends their theorems to
`../data/4x2-everywhere-proved.tsv`. `lake build EverywhereBatch`: 178 jobs,
26 theorems, `#print axioms` `[propext, Quot.sound]` on all 26. The K = 13
certificate (`Part1`, 2.5 MB) is the costly one: 142 s, 22.7 GB peak.

The common failures, counted over every configuration tried: `A fails: a
cycle outside the glider` (301), `V' fails: visit cell graph has a cycle`
(243), ranked cycles that do not lose weight (167), unbounded steps on a
ranked cycle (152). These are the bouncers' signature: the walk over the
blanks has a cycle that is not a glider because the machine comes back.

Left in the slice after this, 30: halt from everywhere 6, halt or cycler 21,
slow halters 3 (`0LA1RB_1LC1RC_1RD0LC_0RA---`, `0LB---_0LC0RD_1RD1LC_1LA1RB`,
`0LB---_0RC1LC_1RD1LD_1LA0RD`).
