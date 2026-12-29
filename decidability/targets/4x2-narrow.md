# (4, 2): the narrowest exemption on the `hE` group (2026-12-29)

The narrow lane. 67 of the 93 open holes rank once a frontier is exempt, and on them the only
missing hypothesis is `hE` of `machineDecidedBy_of_rank_exempt`: every exempt configuration
halts or enters the closed set. The seas lane found (`4x2-seas.md` §5, `4x2-h6.md` §3) that a
much narrower exemption often still ranks (S4 `B:.*01[0]`, H6 `D:.*01[0]`), and the narrower it
is, the less `hE` has to say. This lane narrows every machine of the group, reads what `hE` says
then, and ranks the 67 by how small and regular it looks.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean], [open], [dead].
Tools in `../docket4x2/narrow/`; data in `../data/4x2-narrow-exempt.tsv`.

## Ranking (easiest first)

All 66 run (T12 not: its base rank alone takes 296 s). The full order, with columns, is
`../data/4x2-narrow-exempt.tsv`. The order sorts first by tier: few (at most 5 visits to the exemption
on random words of 16 to 64 cells, and no run past 5,000 steps), then growing (visits grow with
the word), then long (some 16-cell word runs past 5,000 steps), then M3's wall. Within the first
tier it sorts by the read tree's growth per cell, and in the other tiers by visits. [ran]

**Few visits, 21 machines.** "Few" is not a bound. Counting over every word of 18 cells (17
free; the `ex18` column in the TSV), most of these machines still creep up, by one or two visits
over the exhaustive 12-cell count, and `---0LB_0LC1LC_1RD0LA_1RC0RD` reaches 8. Only #2 (3
visits at 8, 10, 12 and 18 cells) and m4's #10 (3) hold still. #3's visits are unbounded on a
thin language (§4). So in this tier `hE` is a pass over a block language. The pass returns
seldom, and its return words form a thin language, which still needs a measure.

| # | machine | narrowest | visits (random) | growth | families | reading |
|---|---|---|---|---|---|---|
| 1 | `---0LB_1RC1LC_0RD0LD_1LA1RD` | `B:[0]011.*` | 4 | 1.31 | 115 | left frontier; reads a 0-run at 11 steps a cell, 1s branch into bounces |
| 2 | `1LB---_1RC0LD_1LD0RD_1LA0RC` | `C:.*000100[0] D:.*0^18 1[0]` | 3 | 1.44 | 29 | [hand] a pass over 3-blocks {000, 001, 101}, §4 |
| 3 | `---1LB_0RC1RD_1RB1RC_1LA0LD` | `D:.*1[0] A:[0].*` | 2 | 1.56 | 20 | [hand] D sweep over blocks {1, 011}, C/B walk back, §4 |
| 4 | `1LB---_1LC0LA_1LB0RD_0RB1RC` | `C:.*0101[0]` | 5 | 1.58 | 69 | `C 100 -> B 110`, halts on `1101010100` |
| 5 | `1LA0LB_1RC0LA_0RD1RA_1RB---` | `B:[0].*` | 4 | 1.58 | 75 | left frontier, `B 0+1 -> H 0101` |
| 6 | `1LA0LB_0LC---_0RA1RD_0RD0RC` | `A:.*00[0]` | 3 | 1.59 | 58 | [hand] A sweeps a 0-run into 1s, §4 |
| 7 | `---0LB_1LB0LC_1LA0RD_1RD1RC` | `C:.*1[0]` | 2 | 1.65 | 103 | kind 2 (`4x2-aside2.md`), hard for the extend lane |
| 8 | `---1LB_1LC0RD_1LA0LC_1RD1RB` | `B:.*1[0]` | 4 | 1.66 | 91 | nearly all halt: `B 00100 -> H 01010` |
| 9 | `---1LB_1LC0RD_0LC1LA_0RB1RD` | `B:.*0[0]` | 4 | 1.67 | 90 | `B 010+ -> H`, a sweep then a halt |
| 10 | `0LA1LB_1RC0LA_1RB0RD_0RB---` | `B:[0]10.*` | 3 | 1.69 | 60 | held by m4 |
| 11 | `---0LB_1RC0LD_1RB0RC_0LC1LA` | `C:[0]000100.*` | 3 | 1.71 | 97 | `C 0+1010 -> H`, `C 0+10+11 -> C 0+10+1` |
| 12 | `0LB---_1LC0RD_1LB0LA_1LC1RB` | `B:.*01[0]` | 2 | 1.76 | 120 | |
| 13 | `---1LB_1LC1RD_1LD0LB_1LA0RB` | `D:.*010101[0]` | 5 | 1.77 | 177 | |
| 14 | `1LA0RB_1LC1RA_0LD---_0LA0LC` | four patterns | 4 | 1.80 | 140 | 0-run patterns, which exempt start configurations |
| 15 | `---0LB_0LC1LC_1RD0LA_1RC0RD` | five patterns | 3 | 1.81 | 53 | three of the five halt or close in one step |
| 16-21 | `0LA0LB_1RB0RC_0RD---_1LA1RA`, `0LB---_1LC0RD_1RD0LD_1LA0RB`, `---1LB_1RC0LB_0RB0LD_1LA1LD`, `---1LB_1RC0LB_0RB0LD_1LA0LD`, `---1LB_0RC1RD_1RB0LC_1LA0LD`, kind 3 `---0LB_1RC0LD_1RB0RB_0LA1LB` | | 2-5 | 1.82-1.96 | 152-223 | wider passes; kind 3 reads nearly every word |

**Growing, 21 machines** (#22-42): the visits grow with the word, up to 6 to 29 at 64 cells.
These are counters and bouncers eating the word a piece a visit. S3 and S4 (#32, #35) are
here; so are `---0LB_1RB0RC_1LD1RC_0LB0LA` (#37: 14 visits, all halting, but only 25 rule
families and growth 1.44, the most regular of the tier) and nested's `1LA0LB_0LC0RD_1LA---_0RB1RD`
(#41).

**Long, 23 machines** (#43-65): the h6s and nested counters, bouncers2's six, S2, and others.
Their `hE` holds an unbounded counter or bouncer, which is the problem the dedicated lanes are on.
`0LA0LB_1LA0RC_1RD---_1RB0RB` (#65) makes 146 visits.

**Wall** (#66): M3, exempt at a `00` wall, which the probes don't model.

What to take from it [hand]: the easiest `hE`s are #2, #3 and #6. Each is a left pass over a
block language with a short return, and has 20 to 60 rule families. Each is still more than S1
was: S1 had one pass and a residue split, and these have two languages and an iteration. Over
every word of 18 cells, #2 is the only one whose visit count holds still, which makes it the best
first target. #3 has the smallest rule set and a potential that settles each segment, but its
visits grow (§4). No exemption in the group is a finite case split.

## Collatz watch

None seen. Every long run in the probes is a bouncer, a counter or a block pass; nothing
looks like a `3x+1`-style map.

## Log

### 1. The narrowing [ran]

`narrow.py BASE OUTDIR PROCS LIMIT` starts from the exemption each machine ranks with in its
source TSV (right frontier `ABCD:.*[0]`, left `ABCD:[0].*`, or both; M3's `00` wall
`ABCD:.*0[0].*`), over the same closed set (evtc's, seed 1; the noclosed lane's pattern files or
`utmost rank`'s learnt set, with its `bdom.py` sides where it used them), `--sweep` (plain where
the source was), one thread, 30 s a try. Per side: a single state if one ranks alone, otherwise
states dropped one at a time from the targets of moves onto that frontier; then per state, one
more cell next to the head while `0` or `1` alone still ranks.

First machine, `---0LB_1LB0LC_1LA0RD_1RD1RC` (kind 2 of `4x2-aside2.md`, `4x2-extend.md`):
`C:.*1[0]` ranks (5 levels, 0.7 s, 3 exempt classes); `D:.*[0]` is in the closed set (the
translated cycler `D0 -> 1RD`; all 32 of its small starts enter at once), `C:.*0[0]`,
`C:.*01[0]` and `C:.*11[0]` each leave 14 to 19.

**The first pass over all 66** (T12 left out: its base rank takes 296 s over the evtc+glider set)
[ran]: every one ranks with a narrower exemption, 0.0 to 14 s, 3 to 35 levels; 38 of them under a
single pattern of one state, and of those 26 with one to five cells of context. The held
machines' results went to main at once (m4 `B:[0]10.*`, h6s `C:.*1011[0]`, the nested three
`B:.*000[0]`, `B:.*0[0]`, `B:.*0010[0]`, bouncers2's six, S2 `A:.*01[0] B:[0]0.*`, S3
`B:.*10111[0]`, S4 `B:.*00001[0]`, narrower than the seas lane's `B:.*01[0]`). Per machine:
`../data/4x2-narrow-exempt.tsv`.

Two things the greedy order misses. A pattern narrowed while its sibling patterns were still wide
can often grow once they are narrow: on `1LB---_1RC0LD_1LD0RD_1LA0RC` the first pass stopped at
`C:.*[0] D:.*1[0]`, but with `D:.*1[0]` fixed, `C:.*100[0]` ranks (9 levels, 0.02 s). So
`narrow.py regrow` grows every pattern again, in turn, until none grows (§3). And narrow patterns
of `0`s next to the head (`A:.*00000[0]`, `D:.*00000[0]` on `1LA0RB_1LC1RA_0LD---_0LA0LC`) only
take the frontier away from the support: what is left of the frontier there is a start
configuration, not a place runs visit.

### 2. Reading `hE`: five probes [ran]

All in `../docket4x2/narrow/`, each a few seconds a machine:

- `fmap.py`: runs every exempt configuration with a free side of L cells and prints the chain of
  visits `w0 -> w1 -> ...` (the free side at each return to the exemption), stopping at a halt or
  at the closed set (evtc's patterns, `-c`).
- `visits.py`: the most visits before a halt or the closed set, L = 8, 10, 12, every machine.
- `depth.py`: random exempt configurations with 16, 32, 64 free cells, run to a halt or the
  closed set (checked every step): most steps, most visits, deepest cell read.
- `rules.py`: cuts each run at its visits and records what each segment changed (the cells that
  differ, one cell of margin, head shift, states); counts distinct rules and rules with runs of
  three or more squashed.
- `tree.py`: the read tree. The free side is unknown; when the head first reads an unknown cell
  the tree branches three ways, as `cases` does on a list (the side ends, or the cell is 0, or 1,
  with the rest unknown). A branch ends at a halt or in the closed set, whatever the unknown cells
  hold. If every branch ends within D reads, `hE` is a finite case split. With `-k` it counts the
  branches still open at depth D: their growth per cell read says how much of the word a bounce
  depends on (1 means a few periodic sweeps, `3^(1/3) = 1.44` a pass over three 3-cell blocks, 2
  everything).

What they show across the 66 [ran]:

- **No exemption is local** except trivial patterns (`A:[0].*` on `---1LB_0RC1RD_1RB1RC_1LA0LD`
  halts at once, `D:.*1[0]` on `1LB---_1RC0LD_1LD0RD_1LA0RC` in two steps): every `hE` has
  branches that read arbitrarily deep, so every proof needs at least one pass lemma by induction,
  as S1's `prop` and `sweep`.
- **Visits split the group in three.** 25 machines have at most 3 to 7 visits on random words
  of up to 64 cells. Counting over every word of 18 cells mostly adds one or two more (§1), so
  even these iterate the frontier map a slowly growing number of times. 16 have visits that grow
  with the word, up to 10 to 30 (counters and bouncers eating junk, S3 and S4 among them). 24 run
  past 5,000 steps from some 16-cell word with 20 to 150 visits (the counters of the `nested`
  family and the h6s kind, the bouncers2 bouncers, S2): their `hE` is a counter or a bouncer
  over unbounded rounds, the same problem the dedicated lanes are on.
- **Branch growth ranks the passes.** On the few-visit machines the growth per cell runs from
  1.44 (`1LB---_1RC0LD_1LD0RD_1LA0RC`) to 2.0 (`1LB---_0RC0LD_1RB0LA_0LC0RC`, where every word is
  read through): the lower it is, the smaller the language the pass reads and the fewer end cases.

### 3. Regrow [ran]

`narrow.py regrow RESULT BASE OUTDIR PROCS LIMIT` starts from the first pass's exemptions and
grows each pattern by one cell at a time. It goes pattern by pattern, keeping the others
fixed, and repeats until no pattern grows. Over all 66 it took about 20 minutes on 6 threads.
It narrowed 17 machines. Eight of them are held, and their new patterns went to main:
- S2 `A:.*101[0] B:[0]011100.*`
- S3 `B:.*110110110111[0]`
- S4 `B:.*00000001[0]`
- five of bouncers2's six machines

The rest are in the TSV. It costs levels: S3 went from 32 levels to 48, and bouncers2's
`0LB---_1LC0RD_1LD0LD_1RB1LA` from 30 to 54. Some grown patterns are runs of 0s, such as
`D:.*0^18 1[0]` on #2 and `A:[0]0^23.*` on `0LB---_1RC1LC_1RD0LD_1LA0RD`. Those grow only
because the configurations they give up start runs that never come back. They cost `hE` nothing
either way.

### 4. Three readings [hand]

**#3 `---1LB_0RC1RD_1RB1RC_1LA0LD`, `D:.*1[0] A:[0].*`.**
- The closed set is the right-frontier B/C cycler (`B:.*[0]`, `C:.*[0]`). `A:[0].*` halts in
  one step (`A0 = ---`).
- From `D:.*1[0]`, read the left side nearest first, `c0 = 0` (the frontier cell), `c1 = 1`,
  `c2 ...`.
- D starts at `c0` and goes left:
  - on a `1` it writes `0` (`D1 = 0LD`);
  - on a `0` (or past the end) it writes `1` and A reads the next cell. A on `0` halts; A on `1`
    writes `1`, and B reads the cell after that:
    - B on `1`: D comes back over the two 1s, zeroing them, and goes on left. So the block `011`
      becomes `100`, and a lone `1` becomes `0`.
    - B on `0`: B turns right as C. The block `010` becomes `110`.
- So the pass reads `(1 | 011)*`, then halts at `00`, `0e` or `e`, or turns at `010` or `01e`.
- The return is a C/B walk right over the rewritten cells:
  - C passes 1s (`C1 = 1RC`); C on `0` writes `1` and becomes B (`C0 = 1RB`);
  - B on `0` writes `0` and becomes C (`B0 = 0RC`); B on `1` goes right as D (`B1 = 1RD`).
- That D either goes left again (`D1`, a short inner pass) or comes back to the frontier for a
  second visit. C past the last `1` is the cycler.
- On random words of 64 cells: at most 2 visits and 113 steps. The read tree grows 1.56 a
  cell, with about 20 rule families. Over all words the visits grow (below).
- A proof needs:
  - a pass lemma over `(1 | 011)*`;
  - a walk lemma over the rewritten blocks with their inner bounces, or the potential below in
    place of both;
  - a measure on the visits.

A potential for #3 [hand, ran]. Read the tape as a binary fraction with the most significant
digit on the left, `V = sum c_i 2^-i`, and give D a pending carry of `2^-p` at its position
`p`, so `Phi = V + [state D] 2^-p`. D's sweep is then a binary increment: `D1` (1 to 0, left)
and `D0` (0 to 1, into A) leave `Phi` fixed, as do `A1`, `B0` and `C1`. `C0` and `B1` raise
`Phi` by `2^-p`. A run of the other steps is `D* A B C*` and ends at a `C0`, the frontier or a
halt. So within one segment, between two visits (the region is fixed then: the left end halts D
and A and turns B), `Phi` bounds the run with no block language at all. 436,422 random steps from
random configurations in every state agree, with `Phi` exact in rationals. It does not bound the
visits: each visit moves the frontier one cell right, and the rises shrink with it.

So what a proof of #3 needs is the visit map itself, and it does not stop at two.
`tchain.py 22` counts the returns to the outer frontier over all 2M words up to 22 cells, in
4.5 s: 109,068 words return once, 1,094 twice and 10 three times. The first word to return three
times has 19 cells: `1110101111010111101 -> 11011101111010111101 -> 111011011101110111101 ->
1101101101101101110111`. So the returns grow by about one per 7 cells, inside a thin language
that random words of 64 cells never hit.

The commonest return rewrites a prefix: `111010 u -> 1101110 u`, nearest first, with `u` unread.
The next segment then reads `u` with D from `c7`. To its right are the rewritten tokens
`0 | 001 | 001`, the tokens every pass leaves behind. Every visit after the first has
`c1 = c2 = 1`. So `hE` for #3 is an induction over visits with a measure on the unread suffix,
where each return consumes a piece of `u`. The potential settles each segment, and the language
of return words is the open part. Taken over its visits, #3 is a counter on a thin language,
nearer the growing tier than its random counts said.

**#2 `1LB---_1RC0LD_1LD0RD_1LA0RC`, `C:.*[0] D:.*1[0]`** (first pass; the regrown
`C:.*000100[0]` leaves the same structure).
- `D:.*1[0]` halts in two steps.
- From `C:.*[0]`, read the free left side nearest first. It begins with a prefix `1` or `001`,
  then 3-cell blocks from `{000, 001, 101}`.
- D sits at each block boundary with the right side `0Y`. Y gains `111` for a `000` or `101`
  block and `110` for a `001` block. For `000`: `X 000 [A0] 1 0 1^j -> X [A0] 1 0 1^(j+3)`, in
  9 steps.
- The first block outside the set, or the left end, ends the pass. The end may sweep right over
  Y to a halt: one branch reaches depth 13 at step 43 and halts at step 106.
- The closed set is the orbit of the left-end cycler.
- At most 3 visits. The read tree grows `3^(1/3)` a cell: 45 open branches at depth 9 and 405 at
  depth 12. A proof needs the block-pass lemma, the end cases per block and Y's right sweep.
  That is about S4-sized.

**#6 `1LA0LB_0LC---_0RA1RD_0RD0RC`, `A:.*00[0]`.**
- `A0 = 1LA` sweeps a 0-run left, turning it into 1s. At the left end that is the closed
  `A:[0].*` cycler.
- At a `1`, `A1 = 0LB` starts a B/C/D bounce:
  - it halts on `110` (`A 110+ -> H 101+0`);
  - or it moves the sweep on past `010` (`A 010+ -> A 0+10+`).
- At most 3 visits, 200 steps, 58 families. The sweep is S1's `sweep` almost exactly. The bounce
  cases are a residue split on the word next to the run.

### 5. What is open

- No closure was attempted.
  - #2 is the first target: its visits hold at 3 over all words of 18 cells, and its pass reads
    one block language.
  - #3 is next: the potential settles its segments, but its visit language is still open.
  - Both are bigger than S1. §4 has the plan for each.
- T12 was not narrowed.
- M3's wall exemption was narrowed (`B:.*010[0].*`, 18 levels, 150 classes) but not probed.
- The probe descriptions in the TSV marked `[probes]` are read off rule counts, not by hand.
