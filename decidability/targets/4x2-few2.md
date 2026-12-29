# (4, 2): the "few visits" tier, second batch (few2 lane, 2026-12-29)

Targets from the narrow survey (`4x2-narrow.md`, `../data/4x2-narrow-exempt.tsv`), by rank:

- #8 `---1LB_1LC0RD_1LA0LC_1RD1RB` (AT), narrowest `B:.*1[0]`
- #13 `---1LB_1LC1RD_1LD0LB_1LA0RB` (AT), narrowest `D:.*10101[0]`
- #14 `1LA0RB_1LC1RA_0LD---_0LA0LC` (AT), four patterns
- #15 `---0LB_0LC1LC_1RD0LA_1RC0RD` (AT), five patterns
- #16 `0LA0LB_1RB0RC_0RD---_1LA1RA` (T), `C:.*0[0] B:[0].*`

Modules under `lean/Decidability/M4N2/Few2/`, batch root `lean/Few2Batch.lean`, rows in
`../data/4x2-few2-proved.tsv`. First try on each: run-length side automata
(`../docket4x2/runsides.py`), as the easy lane closed #3 and #6 (`4x2-easy.md` §4-5).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing seen yet.

## Log

### 1. Run-length sides, first grid [ran]

`runsides.py` over evtc's closed set, nothing exempt, one thread, 30 s a try (fresh
`target/release/utmost`; every try either finished its search or timed out, none refused).
Side specs `0=K.P,1=K.P` (runs of each symbol exact up to K, then mod P, nearest run only).

- #8: all 25 pairs of `{0=3.2,1=0.1; 0=1.1,1=3.2; 0=3.2,1=3.2; 0=4.2,1=1.1; 0=1.1,1=4.2}`
  finish with 16 to 84 class transitions left (3 time out). Best `L 0=3.2,1=0.1, R
  0=3.2,1=0.1`, 16 left: all of them `D` reading a 1 and stepping right into `B` before a 0-run
  or the blank (`D:1[1]0^k`, `D:10[1]0^k`, k = 0..6) plus `A:1[1]1 -> B`. So what's missing is
  exactly the right pass reaching a 0-run and turning, the frontier visit among them.
- #13 (9 pairs of the first three specs): 6 to 31 left; best `L 0=1.1,1=3.2, R 0=3.2,1=0.1`,
  6 left in 7 s (4 levels).
- #14: all 9 time out at 30 s (evtc's set has 29 patterns).
- #15: 16 to 37 left; best `L 0=3.2,1=0.1, R 0=1.1,1=3.2`, 16.
- #16: 49 to 142 left; best `L 0=1.1,1=3.2, R 0=1.1,1=3.2`, 49.

