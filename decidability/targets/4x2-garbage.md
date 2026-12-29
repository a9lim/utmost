# (4, 2): bouncers that eat garbage, ranked through a parse of processed vs garbage (2026-12-28)

The garbage lane. The noclosed lane (`4x2-noclosed.md`,
`../data/4x2-noclosed-exempt.tsv`) gave closed sets and frontier-exempt ranks
for 10 N holes, all bouncers plus translated cyclers, whose frontier visits
grow with the input: a bouncer chewing through garbage, one frontier visit a
bounce. `hE` there wants a measure of the garbage left that falls each
bounce. This lane reads the bounces by hand and tries side automata that tell
the processed part from the garbage, weighted by garbage, through `--sweep`
and `lplevels.py`'s LP (the frontier lane's H5 method, `4x2-frontier.md` §5).

The ten:

```
---0LB_1LC0LC_1RD0LA_1RB0RB   learnt set, learnt sides, left exempt
---0LB_1RC1LD_1LA0RB_1RC0LC   learnt, learnt, right
0LA1LB_1RC0LC_0LA0RD_1RB---   learnt, learnt, left
0LB---_1LC0RD_1RB0LD_1RB0RA   learnt, b1.1.3.f, right
0LB---_1LC0RD_1RB0LD_1RB1LA   learnt, b1.1.3.f, right
1LB---_0RC0LD_1RB1RA_0LB0LC   learnt, b1.1.3.f, both
0LB---_1LC0RD_1LD0LD_1RB1LA   learnt, b10100.1.2.f, right
0LA1LB_1RC0LA_0LA0RD_1RB---   learnt (third candidate), plain, left
---1LB_1RC1LC_0LA1RD_1RB0RB   hand set (docket4x2/noclosed/), right
0LB---_1LC1LB_1RD1LA_1RB0RD   orbit set (docket4x2/noclosed/), right
```

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/garbage/`.

## Collatz watch

Nothing yet.

## Log

