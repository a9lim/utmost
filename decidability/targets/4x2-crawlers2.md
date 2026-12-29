# (4, 2): the seven crawlers by span bounds on halting runs (2026-12-29)

One lane. Targets: family 5 of `4x2-triage.md` (T1, T4, T5, T8, T17, T18, T27),
starting with T17 `1LA0LB_0LC---_0RA1RD_1LD0RC` and T18 `1LA0LB_0LC---_0RD0RA_1RC0RC`.
Earlier work: `4x2-crawlers.md` (readers, all dead) and `4x2-t18.md` (lex counters,
growth measured, §1–6). Marks: [ran], [hand], [read], [lean], [open], [dead]. Scratch
tools in the lane scratchpad (`crawlers2/`), the ones worth keeping copied under
`../docket4x2/crawlers2/` at the end.

The idea of this lane: `Crossing.machineDecidedBy_on` (and Span's counting) only look at
**halting** runs. A halting run never repeats a configuration, so a computable bound on
the span of halting runs alone decides the machine, and the closed set's runs, with all
their growth, drop out.

## Collatz watch

None met so far.

## Log

### 1. Overshoot of halting runs only [ran]

`crawlers2/over.c` (exhaustive: every start state, every word of length L, every head
position in the word, 20,000-step limit) and `crawlers2/overr.c` (random words, uniform
density, random state and head). Overshoot = cells visited beyond the initial interval
`[0, L-1]` on each side, over **halting** runs only:

| machine | left, exhaustive L ≤ 13–14 | left, random L = 30 / 200 (/1000) | right, exhaustive | right, random |
|---|---|---|---|---|
| T17 | 0 | 0 / 0 / 0 | ≤ 3 | 4 at L=50, 3 / 3 / 2 |
| T18 | 0 | 0 / 0 / 0 | ≤ 2 | 2 / 2 / 2 |
| T4 | ≤ 6 | 5 / 6 | ≤ 4 | 3 / 2 |
| T5 | ≤ 7 | 8 / 6 | ≤ 1 | 1 / 1 |
| T8 | ≤ 5 | 5 / 4 | ≤ 3 | 3 / 3 |
| T27 | 9, 9, 9, 11 (L = 10..13) | 13 / 12 | ≤ 4 | 4 / 3 |
| T1 | ≤ 7 | 6 / 6 | 14, 18, 18, 18 | 26 / 44 |

Against all runs, unbounded (cyclers, gliders). So on six of the seven the halting runs
stay within a constant of their word (T27's left perhaps slowly growing), and T1's right
end is the exception. T17 and T18 never step left of their word at all in a halting run.

**T17, left side, by hand.** The head first steps to the cell `k-1` left of everything it
has seen with all of `≤ k-1` blank, arriving by a left move: `A0` (→ A), `A1` (→ B),
`B0` (→ C) or `D0` (→ D). `A` on blanks with blanks left fills forever; `B` at `k-1`
goes `B0` to `C` at `k-2`, `C0` to `A` at `k-1`, then `A` fills forever; `D` on blanks
with blanks left writes 1s leftward forever (`D0 → 1LD`). `C` at `k-1` came from `B0`
at `k`, which wrote 0 at `k`; `C0 → 0RA` puts `A` at `k` on that 0, which fills and
steps to `k-1`, the case of `A`. So no halting run of T17 leaves its word on the left.

**T17, right side, first excursion, by hand.** At the first visit to `r+1` (`r` the right
end of everything seen), right moves are `C0 → 0RA`, `C1 → 1RD`, `D1 → 0RC`. `D` at
`r+1` with `c_r = 1` and blanks right is the glider escaping (three steps a cell, for
ever). `A` at `r+1` fills `r+1, r` and walks left from `r-1` with `1 1` behind it; `C`
at `r+1` goes to `A` at `r+2`, which fills `r+2, r+1, r` and walks left from `r-1` with
`1 1 1` behind it. So after the first right excursion of a run that halts, the right end
is a run of 2 or 3 ones with `A` walking left, the left part arbitrary.

### 2. The left side of T17 and T18 is a closed set; the right side grows [ran, hand]

**Fresh-cell families.** The first time a run steps left of every cell it has seen (and of
its word), the configuration is `q'` on a blank with only blanks to the left and `w` next
on the right, for a transition `(q, s) → (w, L, q')`, the rest of the right half arbitrary
(every such configuration is one step from a start). So "no halting run leaves its word on
the left" is exactly "every configuration of this regular family runs forever", which a
closed regular set (`Mitm`) containing the family certifies. `crawlers2/famcheck.py` asks
`utmost closed --search` for one per transition and checks that the found set marks the
class `(blank left, q', blank, any right class after w)`.

- T18: one set, left automaton 3 states (no `11` read yet, last symbol 0 or 1; or `11`
  seen), derived right side 6 states. In words: **a configuration of T18 whose left half
  contains no `11` and ends in 0 never halts**, whatever the state, head and right half
  (`B` on a 1 excepted); with the left half ending in 1, all but `A1`, `B1` and some `D0`.
  The A walk halts only at a `11` read from the right, and nothing T18 does left of the
  head creates one. Patterns in `crawlers2/T18.zl` (17 lines; `utmost rank --closed`
  accepts it, 3x4 sides, 56 of 96 classes).
- T17: the hand argument of §1, and the search finds 2-state left automata for all four
  left moves.
- Neither right side: the family halts (that is the right overshoot of §1).

**Survey over the 84 holes left** (`famsurvey.py`, one search per transition and side,
two random right halves, up to 8 states, 20 s each): 45 holes have one side whose fresh
family is closed, none has both. So on 45 holes halting runs provably never extend the tape
on one side, and what is left is the other side's overshoot in halting runs alone.
One-sided Margin on that other side (`margin.py`: margin words under visits from every
entering state) fails on all 45 (hundreds of words), as expected: the entering state is
adversarial there and the real ones come from the crawl.

**The right side of T17 and T18 is not a small constant.** Hill-climbing halting runs for
the right overshoot (`climb.c`): T18 3 (L = 30, 80, 150; three growth events of +1, each
`C3` at the rightmost 1), T17 4 at L = 30, 6 at L = 80 (three growth events of +2, each
`D2a` at the rightmost 1, at times 312, 522, 1946 of a 2,106-step run). Growth events
come in epochs: the crawl reaches the right end, grows it, and a long `A` walk takes the
zigzag back left. On T18 every second growth event seen (2-event halting runs, L = 40) has
the tail `1 0 1 0 0 1` just before it. So a proof of the right side is the conveyor theory
of `4x2-t18.md` §3 again, now on the right end and on halting runs only.

**Span with the left closed set as N** (`spann.py` with `T18.zl`): still infeasible, total
slack 1, all on `C1` stepping right off the rightmost 1 (the growth step). Plain `--sweep`
rank over `T18.zl`: 14 transitions left.
