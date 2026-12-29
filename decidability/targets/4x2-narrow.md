# (4, 2): the narrowest exemption on the `hE` group (2026-12-29)

The narrow lane. 67 of the 93 open holes rank once a frontier is exempt, and on them the only
missing hypothesis is `hE` of `machineDecidedBy_of_rank_exempt`: every exempt configuration
halts or enters the closed set. The seas lane found (`4x2-seas.md` §5, `4x2-h6.md` §3) that a
much narrower exemption often still ranks (S4 `B:.*01[0]`, H6 `D:.*01[0]`), and the narrower it
is, the less `hE` has to say. This lane narrows every machine of the group, reads what `hE` says
then, and ranks the 67 by how small and regular it looks.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean], [open], [dead].
Tools in `../docket4x2/narrow/`; data in `../data/4x2-narrow-exempt.tsv`.

## Ranking (easiest first, as it forms)

(filled in as the survey reports)

## Collatz watch

None so far.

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
- **Visits split the group in three.** 25 machines have at most 3 to 7 visits at every length
  tried (random words of 64 cells included): the frontier map is iterated a bounded number of
  times, so no measure on the iteration is needed, only the passes. 16 have visits that grow
  with the word, up to 10 to 30 (counters and bouncers eating junk, S3 and S4 among them). 24 run
  past 5,000 steps from some 16-cell word with 20 to 150 visits (the counters of the `nested`
  family and the h6s kind, the bouncers2 bouncers, S2): their `hE` is a counter or a bouncer
  over unbounded rounds, the same problem the dedicated lanes are on.
- **Branch growth ranks the passes.** On the bounded-visit machines the growth per cell runs from
  1.44 (`1LB---_1RC0LD_1LD0RD_1LA0RC`) to 2.0 (`1LB---_0RC0LD_1RB0LA_0LC0RC`, where every word is
  read through): the lower it is, the smaller the language the pass reads and the fewer end cases.
