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

### 1. Why evtc's set is `noclosed`, and the learnt set in its place [ran]

The flat lane's `tcsweep.py` writes `noclosed` when `utmost rank` errors
without reporting transitions. On these machines the error is not the closure
check: evtc's patterns are closed (for `---0LB_1LC0LC_1RD0LA_1RB0RB` they are
the translated cycler `B:.*0[0]`, `C:.*[0]1`, `D:.*1[1]`, which writes `1`s
to the right three steps a cell), but the exempt audit finds a frontier
configuration that neither halts nor enters the set, `C:[0]` there, the start
of a clean bouncer. So what is missing from evtc's set is the bouncers.

`utmost rank`'s own learnt closed set (the default, no `--closed`) covers
both and passes its check on all 11. Over it, `--sweep`, 20 s, one thread,
no exemption / right frontier `ABCD:.*[0]` / left `ABCD:[0].*` / both
(scratch `nc/exsweep.py`, Mac, 4 at a time, about 4 minutes); transitions
left, `OK` a rank:

| machine | none | right | left | both | sides |
|---|---|---|---|---|---|
| `---0LB_1LC0LC_1RD0LA_1RB0RB` | 164 | 164 | OK | OK | 81x27 |
| `---0LB_1RC1LD_1LA0RB_1RC0LC` | 1101 | OK | 1008 | OK | 39x32 |
| `---1LB_1RC1LC_0LA1RD_1RB0RB` | 20634 | 20393 | 20996 | 20705 | 73x89 |
| `0LA1LB_1RC0LA_0LA0RD_1RB---` | 42 | 42 | 36 | 36 | 4x13 |
| `0LA1LB_1RC0LC_0LA0RD_1RB---` | 21 | 21 | OK | OK | 14x6 |
| `0LB---_1LC0RD_1LD0LD_1RB1LA` | 59 | 50 | 59 | 50 | 14x2 |
| `0LB---_1LC0RD_1RB0LD_1RB0RA` | 38 | 55 | 54 | 16 | 27x11 |
| `0LB---_1LC0RD_1RB0LD_1RB1LA` | 660 | 221 | 658 | 194 | 55x12 |
| `0LB---_1LC1LB_1RD1LA_1RB0RD` | 1570 | 1565 | 1492 | 1574 | 80x24 |
| `1LB---_0RC0LD_1RB1RA_0LB0LC` | 191 | 160 | 120 | 96 | 11x13 |
| `1LB---_1LC0RC_0RD0LA_0RC1RB` | 56 | 40 | 56 | 40 | 16x5 |

So 3 join the `hE` group at once. The small leftovers (16 to 59) on five
more stop before the time limit: the search ran out of level shapes, as the
bounce lane saw on the same machines with its stretch sides (`4x2-bounce.md`
§6, 22 to 130 left).
