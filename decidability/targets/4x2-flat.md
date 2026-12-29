# (4, 2): how much is "only the frontier", and the bounded frontiers (2026-12-28)

The flat lane. Two pieces: (1) the exempt-frontier survey of the A-sides lane
(`4x2-aside2.md` §6, `../data/4x2-aside-exempt.tsv`) run on the 42 N and 11 T
holes of `../data/4x2-holes-left.tsv`; (2) a proof of `hE` of
`machineDecidedBy_of_rank_exempt` (`lean/Utmost/Exempt.lean`) for a machine
whose frontier visits stay small and flat, starting from the aside lane's kind
2 machine `---0LB_1LB0LC_1LA0RD_1RD1RC` (R visits 2, 2, 2, 3 at L = 6 to 12).
The frontier lane (`4x2-frontier.md`) takes the counters and movers, whose
visits grow with the input.

Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/flat/` on the Mac,
`~/scratch/flat` on jobe.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead].

## Collatz watch

(none met yet)

## Log

### 1. The survey on N and T: 25 of 53 rank with a frontier exempt [ran]

`tcsweep.py` (`docket4x2/aside/`) over each machine's evtc closed set
(`docket4x2/evtc.py`, default runs 400, span 10, steps 20,000, seed 1),
`--sweep`, 20 s, with `--exempt 'ABCD:.*[0]'`, `'ABCD:[0].*'`, both; then
`fvp.c` (`docket4x2/halters/`, cap 20,000) at L = 6, 8, 10, 12 on every
machine that ranks with any of the three. jobe, 4 processes, about 15
minutes wall. Per machine: `../data/4x2-nt-exempt.tsv`.

- **25 of the 53 rank** (18 of the 42 N, 7 of the 11 T): 8 with the right
  frontier exempt (and with both), 4 with the left (and both), 13 only with
  both. With the 43 of the 55 A/AT holes (`4x2-aside-exempt.tsv`), **68 of
  the 108 holes reduce to `hE`.**
- 13 N machines are `noclosed`: their evtc set fails the closure check
  (the translated cyclers it found do not close up), so no rank was tried;
  a learnt closed set (the everywhere lane's) is what those need first. The
  other 15 leave 2 to 4,343 transitions.
- Halters H1 (`---0LB_1LC1LB_1RD0RA_1LB0RC`) and H4
  (`0LB---_1LC1LB_1RD0RD_1LA1RC`) are among the both-only 13, as in
  `4x2-halters.md` §1.
- Visits small and flat on the side that matters: `---1LB_0RC1RD_1RB0LC_1LA0LD`
  (T, both; L 6 throughout, R 1, 2, 2, 2), `---1LB_0RC1RD_1RB1RC_1LA0LD` (T,
  both; L 5, R 2, 2, 2, 3), `---0LB_1LC1RD_1RD1LD_1LA0RB` (N, both; L 4, R 2,
  3, 3, 4), `1LA0LB_0LC---_0RA1RD_0RD0RC` (T, right alone; L 0, R 4, 7, 7, 7),
  `1LA1LB_1RC0RC_1LD0RB_0LA---` (N, both; L 1, R 5, 6, 6, 7),
  `1LB---_1RC0LD_1LD0RD_1LA0RC` (N, right alone; R 8 throughout),
  `---0LB_1RB0RC_1LD1RC_0LB0LA` (N, right alone; R 12, 13, 15, 16, growing).
  Growing like counters: `---0LB_1RC1LC_1RD1LA_1LB0RD` R 16, 32, 32, 64 and
  `0LA0LB_1RB0RC_0RD---_1LA0RB` R 2, 4, 8, 12, among others.
