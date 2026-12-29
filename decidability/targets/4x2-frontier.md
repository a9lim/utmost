# (4, 2): a potential that pays for each frontier visit (2026-12-28)

The frontier lane. Six holes on which `utmost rank SPEC --sweep --exempt
'<frontier patterns>'` ranks at once, so only the steps that lengthen the tape
block a rank (the halters lane, `4x2-halters.md` §1-3; the movers lane,
`4x2-movers.md` §4-5):

| name | machine | group | exemption that ranks |
|---|---|---|---|
| M3' | `---0LB_1RC1LD_1LA0RB_1RC1LC` | N | `B:.*10[0]`, `B:.*0[0]`, `C:.*1[0]` |
| M4' | `0LA1LB_1RC1LA_1RD0RB_1LB---` | N | `B:.*[0]` with `B:[0].*` |
| M5' | `0LA1LB_1RC1LA_1RD0RB_1RA---` | N | `B:.*[0]` with `B:[0].*` |
| H2 | `---1LB_0LC0LB_1LA0RD_1RC1RD` | AT | right (CounterC) |
| H5 | `---0LB_1LC1RB_0LD1RD_1LA0RB` | A | right |
| H6 | `---1LB_1LA0LC_1LA0RD_1RC1RD` | A | right |

A potential that never rises and falls at each exempt visit, put above the
exempt rank, is an ordinary rank; so the route tried first is `--refine`
patterns that let the side automata see that potential.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/frontier/`.

## Collatz watch

(none met yet)

## Log
