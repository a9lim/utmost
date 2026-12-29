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
