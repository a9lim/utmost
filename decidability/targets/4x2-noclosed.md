# (4, 2): closed sets for the `noclosed` N holes (2026-12-28)

The noclosed lane. The flat lane's survey (`../data/4x2-nt-exempt.tsv`, branch
commit 72b8a5d, `4x2-flat.md` §1) marks 14 N machines `noclosed`: their evtc
closed set (`../docket4x2/evtc.py`, translated cyclers only) fails its closure
check, so no rank was tried. Three of the 14 are already in `BounceBatch`
(`../data/4x2-bounce-proved.tsv`: `---0LB_1LC1RD_1RD0LA_1RB0RB`,
`---0LB_1RC1LC_1RD0LA_1LC0RB`, `0LB---_0RC1LC_1RD0LA_1LC0RB`), so 11 are this
lane's:

```
---0LB_1LC0LC_1RD0LA_1RB0RB
---0LB_1RC1LD_1LA0RB_1RC0LC
---1LB_1RC1LC_0LA1RD_1RB0RB
0LA1LB_1RC0LA_0LA0RD_1RB---
0LA1LB_1RC0LC_0LA0RD_1RB---
0LB---_1LC0RD_1LD0LD_1RB1LA
0LB---_1LC0RD_1RB0LD_1RB0RA
0LB---_1LC0RD_1RB0LD_1RB1LA
0LB---_1LC1LB_1RD1LA_1RB0RD
1LB---_0RC0LD_1RB1RA_0LB0LC
1LB---_1LC0RC_0RD0LA_0RC1RB
```

All 11 are `BT` in the bouncers survey (`../data/4x2-bouncers-survey.tsv`):
besides halting runs, bouncers (B) and translated cyclers (T). evtc collects
only the T part, which is why its set does not close: the bouncers' runs leave
it.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/nc/`.

## Collatz watch

(none met yet)

## Log
