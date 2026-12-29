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

### 1. Where the gliders already are: M3 and M4 have theirs in evtc's set [ran]

`gcoll.c SPEC N0 N1 LANG W` (every word, every left-entry state; a visit that
goes 400 cells past its word is matched on the state and the W cells behind
the front at each new deepest cell) finds, to 20-22 cells:

- M3: one glider, 2 cells / 50 steps, front state `B`, window
  `[0]00110001100000...` (front first, deeper is left); 508 starts.
- M4: the blank escape (`A0 -> 0LA`) and one glider, 1 cell / 11 steps,
  front `B:[0]10001`, 0s behind; 20,732 starts.
- M6: one family, 2 cells / (146 + 6j) steps for even j = 2, 4, 6, 8, front
  `C:[0]00000 111 0 111 0 1^j 0 11 0`, `(10)*` behind.
- M7: one family, 1 cell / (127 + 6j) steps for odd j = 1, 3, 5, 7, front
  `C:[0]000 1111 0 111 0 1^j 0 1 0`, 0s behind.

evtc's closed sets (`m3-evtc.txt` etc. here, from `evtc.py`, 2026-12-29):
M3's 52 patterns are the two right sweepers plus all 50 phases of its glider
(`A:[1]100000110.*` ...), and M4's 14 are the sweepers, the blank escape
`A:[0].*` and the 11 phases of its glider (`B:[0]10001.*` ...). So on M3 and
M4 the glider is already in the closed set, and M4's exempt rank (left
frontier, 1.4 s, 10 levels) already reduces M4 to `hE` = "every left visit
ends, escapes or becomes the glider". M4's no-exemption rank leaves 39
transitions (sweep, 30 s); M3 with the left frontier exempt leaves 33, so on
M3 the glider is not what blocks the rank. M6's and M7's evtc sets are only
the two sweepers (`C:.*[0]`, `D:.*[0]`): their gliders have long periods
(158+ steps) and evtc's random starts never reach one, so their exempt ranks
over evtc are ranks with `hE` false (a glider visits the left frontier once
a period).

### 2. M6's glider family as a regular set [hand, ran]

One period of the j = 20 member, in run-length form (`gpat.py`, `.*` past
the farthest cell the period reads, which is 16-17 cells behind the front):
the front sweep `C0 -> 1RD`, `D0 -> 0RC` writes `10101` over the front
zeros; the body's blocks `111 0 111` are rebuilt one by one; then a C/D
sweep turns `0 1^j` into `1^(j+1) 0` two cells at a time
(`1^i 0 [1] 1^(j-i)`), `C1 -> 0LC` wipes the block back
(`1^(j-2i) [1] 0^(2i-1)`), D writes `(10)^i` over the zeros, and B/A turn
the `(10)^i` back into `1^(2i+1)`. So at every phase at most two runs depend
on j, and they always sum to j plus a constant: a regular set holds every
phase of every member once each j-dependent run is starred with the right
parity.

`gpat.py SPEC K P SEED...` runs each seed to its second period and writes one
pattern per step (blank left of the glider, `.*` past the period's reach);
`BLOCKS='10:5:1,1:8:2,0:8:2'` stars runs of `10` (5 or more, any count), `1`
and `0` (8 or more, parity kept). The fixed runs reach `1^6`, so the 1-block
needs K >= 7 (K = 6 starred a fixed `1^6` and broke closure, `pcheck.py`).
evtc's 2 patterns, the literal orbits of j = 2, 4, ..., 30 and the starred
orbit of j = 60: 3,884 patterns, **passes `utmost rank --closed`'s exact
check**, 76 x 140 side states, 85,120 classes, 146,355 transitions. Big; the
first no-exemption sweep (60 s) left 18,536 at the time limit.
