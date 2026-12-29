# (4, 2): closed sets holding the S-counters' gliders (2026-12-29)

One of about seven parallel lanes. The slice: the four T-side counters on
which the scounters lane (`4x2-scounters.md` §5–6) found left visits that never
end, each a glider moving left into the blank:

| # | machine | glider (scounters) |
|---|---|---|
| M3 | `---1LB_1RC0LD_0RB1RC_1LA0LB` | 2 cells / 50 steps, 0s behind |
| M4 | `0LA1LB_1RC0LA_1RB0RD_0RB---` | 1 cell / 11 steps from `A` on `11001`, 0s behind |
| M6 | `---1LB_1LA0LC_1RD0LC_0RC0LA` | 2 cells / 158, 170, 182 steps, `(10)*` behind |
| M7 | `---1LB_1LA1RC_1RD0LC_0RC0LA` | 1 cell / 133, 145, 157 steps, 0s behind |

The plan: read each glider by hand, write its family as a regular set, union it
with evtc's closed set, check closure, rank with no exemption (a certificate
outright) or with the left frontier exempt (`hE` then reads "every left visit
ends or becomes a glider").

Probes in `../docket4x2/gliders/`. Marks: [ran], [hand], [read], [lean],
[open], [dead].

## Collatz watch

Nothing Collatz-like so far.

## Log
