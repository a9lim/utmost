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

### 2. Bigger side automata, LP finish: no help [ran, dead]

- Side automata that remember the last R runs (each by its own K.P class) times a window of
  W cells, or an alternating-stretch length (`rs2.py` in the lane's scratchpad), on #13 and #8:
  every larger automaton left *more* transitions (#13: 14 to 19 against 6; #8: 60 to 304
  against 16). The sweep's level search is greedy, and larger side automata make it worse,
  not better.
- `lplevels.py` over #13's 6-left partial with features `ones`, `ones,moments`,
  `ones,pairs`, `ones,marks`: 8 left each time.

### 3. Visits over every word (C, `vis.c` in the scratchpad) [ran]

Returns to the narrow pattern from it, over all free words of L cells after the context:

| # | pattern | L = 12 | 16 | 20 | 22 |
|---|---|---|---|---|---|
| 8 | `B:.*1[0]` | 3 | 5 | 7 | 7 |
| 13 | `D:.*10101[0]` | 3 | 5 | 5 | |
| 14 | `B:.*010[0]` (cyclers aside) | 2 | 3 | 4 | |
| 16 | `C:.*0[0]` and `B:[0].*` from `C:.*0[0]` | 5 | 5 | 5 | |
| 16 | the same from `B:[0].*` (mirrored) | 5 | 5 | 5 | 5 |

#8's visits grow about one per two cells (they come in pairs: `1^a 0 1 1 u -> 1^(a+1) 0 1 0 u`
is a visit 9 + 2a steps later that reads nothing new), so #8 needs a measure. #16's total stays
at 5 (halting runs at most 3 from the right, 4 from the left at 22 cells), which makes it the
N2-shaped target: a fixed number of rounds. #15's right visit map is only the trivial pass
`B:.*1[0]`: `1 1 0 u -> u` in 3 steps (B keeps a cell, C and A erase two 1s); every other
case settles without coming back to `B:.*1[0]`.

### 4. #15: with run-length sides the right frontier needs no exemption [ran]

`runsides.py --L 0=3.2,1=0.1 --R 0=1.1,1=3.2 --exempt 'C:[0]100.*' -- ---0LB_0LC1LC_1RD0LA_1RC0RD`
ranks: 7 levels, 0.11 s. Over evtc's sides `C:[0]100.*` alone leaves 4 transitions, and
`B:.*1[0]` alone leaves 16 under either. So for #15, `hE` is the left frontier only: `C` on a
blank at the left end with `1 0 0 r` to its right. Narrower left patterns under the same sides
(`C:[0]1000.*`, `C:[0]1001.*`, `C:[0]10000.*`, `C:[0]10001.*`, `C:[0]10010.*`,
`C:[0]10011.*`) each leave 10 to 17.

**#15 read through `C` [hand, ran].** Every move of #15 passes through `C`, and two macro
moves cover all of it (checked against the machine on 20,000 random configurations,
`val15.py`). In tape order, head in brackets:

- `R_a`: `[0] 1^a 0 y` -> `1 0^a 1 [y]` (`C0`, then `D` erases the run of 1s and writes a 1
  at the 0 after it); if everything after the run is blank, the closed `C:.*[0]`/`D:.*[0]`.
- `L`: `w z 1 [1]` -> `[w] z 0 0` (`C1`, `A1`, `B` keeps `z`); `0 [1]` and a blank there halt.

From the left frontier `C:[0]100.*` the walk is `R_1` to `1 0 1 [0] r`, then R-moves run
right into `r` and L-moves come back in steps of 3. A bouncer appears in 0-seas: `[0] 0 0 0 1
0^k` takes `R_0 R_0 L L` to move two cells left with `k` two larger (12 machine steps), and at
the left end it is the closed `C:[0]0001.*`. Returns to `C:[0]100.*` from it: at most 2 over
every word of 20 cells; the commonest is `100 0001101010 u -> 100 1001001001000 u` (24-33
steps, the frontier three cells left).

