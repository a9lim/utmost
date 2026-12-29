# (4, 2): triage of the 27 holes outside the `hE` group (2026-12-29)

One of about seven parallel lanes. Of the 96 open holes
(`../data/4x2-holes-left.tsv`), 69 rank once a frontier is exempt and lack
only `hE`. The other 27 (list below) don't rank even with an exemption, or
have no closed set holding their non-halting runs. This lane reads each of
the 27 by hand: a trace or two, what its non-halting runs are, what grows,
and where the rank's leftover transitions sit. Then the family table, most
promising first.

Marks: [ran] measured, [hand] by inspection or argument, [read] from an
earlier note, [lean], [open], [dead]. Probes in `../docket4x2/triage/`.

Numbering (`T1` to `T27`, the order of the list):

| # | machine | group | earlier notes |
|---|---|---|---|
| T1 | `---0LB_1LC1RD_1LA1LD_1RB0RB` | N | none |
| T2 | `---0LB_1RC0LC_1LA0RD_1LB1RD` | A | macro, aside2, walks |
| T3 | `---0LB_1RC0LC_1RD1LD_1LA0RB` | N | bounce |
| T4 | `---0LB_1RC0LD_1LA0RB_1RD0LC` | N | everywhere |
| T5 | `---0LB_1RC1RD_0RC1RB_1LA0LD` | T | counters, catd |
| T6 | `---1LB_1LA0LC_1RD0LC_0RC0LA` | AT | M6 (gliders, scounters) |
| T7 | `---1LB_1LA1RC_1RD0LC_0RC0LA` | AT | M7 (gliders, scounters) |
| T8 | `---1LB_1RC1LD_1RD0RB_0LA0LB` | AT | twoseg, walks, catd |
| T9 | `0LA1LB_0LC---_1LA0RD_1RC0RC` | A | none |
| T10 | `0LA1LB_0RC1RB_1LA0RD_0RB---` | A | blocks, aside2, walks |
| T11 | `0LB---_0LC0RC_0RD1LA_1RB0RB` | A | docket ("long glider") |
| T12 | `0LB---_0LC0RC_0RD1LA_1RB0RD` | A | none |
| T13 | `0LB---_0LC0RD_1LD1LB_1RB1LA` | N | bounce, guess, movers2 (clean bouncer) |
| T14 | `0LB---_0RC0LC_1LA0RD_0RB1RD` | A | aside2, structure |
| T15 | `0LB---_1RC0LC_0RD0LA_1LA0RC` | A | aside2, walks |
| T16 | `0LB---_1RC0LC_0RD0RA_1LA1RB` | N | docket ("bouncer"), bounce, span |
| T17 | `1LA0LB_0LC---_0RA1RD_1LD0RC` | T | twoseg, catd |
| T18 | `1LA0LB_0LC---_0RD0RA_1RC0RC` | T | tails |
| T19 | `1LA0RB_1LC1RA_0LD---_0RA0LC` | AT | catd |
| T20 | `1LA0RB_1LC1RA_0LD---_1LA0LC` | AT | catd, refine |
| T21 | `1LB---_0RC0LD_0RD1RC_1LA0LB` | N | bounce, span |
| T22 | `1LB---_1LC0RC_0RD0LA_0RB1RB` | T | repeat, tails |
| T23 | `1LB---_1LC0RC_0RD0LA_0RC1RB` | N | noclosed §7, garbage |
| T24 | `1LB---_1LC0RD_0LB1LA_1RB0RB` | AT | catd |
| T25 | `1LB---_1RC0LB_1LD0RB_1LA0LC` | N | bounce |
| T26 | `1LB---_1RC0RB_1LD1LC_1RB0LA` | N | bounce |
| T27 | `1LB---_1RC1LD_0RD0RC_1LA0LB` | N | none |

## Collatz watch

Nothing Collatz-like so far.

## 0. Tools and the first pass over all 27 [ran]

- `survey.c` (`cc -O2 -o survey survey.c`): `survey SPEC L S [R SEED LMAX]`
  runs every start of span L and R random starts (span 8 to LMAX) for S
  steps and sorts the runs: H halts, C cycler, T translated cycler (two
  records in one state with the cells read between them equal), else U with
  how each end of the support moved over the second half (`-` not at all,
  `l` at most 3 cells, `s` under a third of the span, `L` more). Examples
  are printed with blocks repeated 3+ times as powers.
- `tr.py SPEC CONFIG STEPS [turns|ends|left|right|k]`: a trace in the same
  run-length form.
- `rkd.sh SPEC TAG [flags]`: `utmost rank` over the machine's evtc closed
  set (the learnt one when evtc finds nothing, or with `CLOSED=learnt`),
  `UTMOST_RANK_DUMP` on, into `dump/SPEC.TAG.txt`; `dsum.py DUMP...` groups
  the leftover transitions by side state (with its shortest word, the right
  one read from the head outward) and by state and symbol.

Outputs: `survey-L8.txt` (every span-8 start, 50,000 steps, plus 500
random), `survey-R.txt` (3,000 random starts of span 8 to 160, 200,000
steps), `rk-both.txt` (exempt rank with both frontiers, `--sweep`, 30 s),
`hmax.txt` (slowest halt from spans 6, 8, 10, 12).

First-pass picture (`survey-R.txt`, `sweeps-slowest.txt`, the turning points
of each machine's slowest halting start among 20,000 random ones of span 8
to 60): seven bouncers that grow at both ends for ever (T3, T13, T16, T22,
T23, T25, T26), three counters with log growth (T10, T15, T21), the two
S-counters with left gliders (T6, T7), and fifteen whose only non-halting
runs from these starts are translated cyclers (T1, T2, T4, T5, T8, T9, T11,
T12, T14, T17, T18, T19, T20, T24, T27), with transients that are bounces or
drifting zigzags. The exempt rank with both frontiers (`rk-both.txt`, 30 s,
`--sweep`, one thread) leaves 4 to 1,917 transitions; on several of the
fifteen they all sit in one right side state, a fixed word next to the right
end.

## T18 `1LA0LB_0LC---_0RD0RA_1RC0RC` (T): a drifting zigzag, two escapes [ran, hand]

The table in words: `A` walks left turning 0s into 1s (`A0 -> 1LA`) until
it meets a 1, which it erases (`A1 -> 0LB`). `B` halts on a 1 and on a 0
steps on left into `C`. `C` on a 1 erases it and turns right into `A`
(`C1 -> 0RA`); on a 0 it turns right into `D`. `C`/`D` then walk right in
pairs: `C` reads the first cell of a pair, `D` the second, and `D`
complements it (`D0 -> 1RC`, `D1 -> 0RC`), until a pair starts with a 1,
which `C` erases before handing to `A` on the second cell. So:

- **Halts** when `A`, having erased a 1, finds another 1 just left of it:
  the first `11` the left walk meets, unless the walk itself rewrote it.
- **Non-halting runs:** only the two escapes in evtc's set, `A:[0].*`
  (ones written into the left blank) and `C:.*[0]`, `D:.*[0]` (`0101...`
  into the right blank). Nothing else in 8,192 span-8 starts at 50,000 steps
  or 3,000 random starts to span 160 at 200,000.
- **Transients** are short: slowest halt 13, 25, 29, 72 steps from spans 6
  to 12, 591 from 20,000 random starts to span 60. The slow ones are a
  narrow zigzag (amplitude about 5 cells: an `A` walk of 3 to 6 cells, a
  `C`/`D` walk of 2 to 8) that drifts across the tape and back
  (`sweeps.py`: turning points drift from 0 to 13, back to -9, out to 25,
  back to -14, halt), rewriting what it crosses into `(10)^k` and `(100)^k`.
  Nothing grows except the escapes.
- **Rank.** evtc's set is three patterns, so the side automata are 2x2
  (blank or not); the sweep leaves 4 transitions with both frontiers exempt
  (`B:1[0]1 -> C`, `C:1[1]1 -> A`: the zigzag's two inner turns), 5 with the
  right, 7 with the left, 8 with none. The learnt set (18x4, 19x4) does
  worse (620, 591 left). Window refinements `--refine 'A:.*11[.].*'` and
  one- and two-cell windows on both sides: no rank (no exemption and both).
  What a rank lacks is a measure of the drift: the zigzag is a slow
  bouncer, and the cells it has rewritten (`(10)^k`, `(100)^k`) have to be
  told from raw input for the drift's reach to fall.

## T24 `1LB---_1LC0RD_0LB1LA_1RB0RB` (AT): crawlers that leave zero runs [ran, hand]

`A0 -> 1LB`, `A1` halts; `B0 -> 1LC`, `B1 -> 0RD`; `C0 -> 0LB`,
`C1 -> 1LA`; `D0 -> 1RB`, `D1 -> 0RB`. Over zeros the left walk `B`/`C`
writes `0101...` (`B0 -> 1LC`, `C0 -> 0LB`) until a 1: `B1` turns right,
`C1 -> 1LA` goes on in `A`, and `A` halts on a 1 or writes one and goes on
in `B`. The right walk `D`/`B` complements `0101...` (`D0 -> 1RB`,
`B1 -> 0RD`) until `B` meets a 0 and turns.

- **Non-halting runs:** translated cyclers only (46 evtc patterns): the left
  escape `B:[0].*`, `C:[0].*` writing `0101...` into the blank, and a right
  cycler of period 21 and shift 3 that leaves `(001)^k` behind it
  (`D:1101 0^12 [1]001` enters it at step 33: the right end
  `(01)^3 [0]` turns, `111` is erased to `000`, the left walk writes
  `(01)^3` back to the last 1, and the right walk restores the end).
- **Transients** (slowest 834 steps from 20,000 random starts to span 60):
  zigzag crawlers, a few cells wide, that move right through the input,
  turn into a left crawl, and so on. A crawl leaves **zero runs** behind it
  (`101 0^9`, then `0^11`, `0^18`, `0^22`, `00111 0^24` in the slowest run),
  and the next walk crosses a long run in one sweep.
- **Rank.** With both frontiers exempt, 27 left, all in one right side
  state, the word `001` (head, then `001`, then blank): `A:w[0]001 -> B`,
  `C:w[0]001 -> B` and `D:w[1]001 -> B` with `w` = `1`, `10`, `100`, ...,
  `1000000`, `10101`. The left side states for `1 0^k` saturate at k = 6,
  and `D:1 0^6 [1]001 -> B:1 0^7 [0]01` is a self-loop in the class graph:
  the bounce inside a zero run next to the right end. Exempting
  `ABCD:.*[.]001` moves all 27 to the next word in (`0001`), so the
  obstacle is the whole zero run, not one cell. A zero-run parity refinement
  (`--refine 'A:.*1(00)*[.].*'`): 30 left. What a rank lacks is a count of
  the zeros in the run, which only the walks that cross it lower; the run is
  raw blank-like material that the machine itself produces.

## T1 `---0LB_1LC1RD_1LA1LD_1RB0RB` (N): a transient zigzag bouncer [ran, hand]

`A0` halts, `A1 -> 0LB`; `B0 -> 1LC`, `B1 -> 1RD`; `C0 -> 1LA`,
`C1 -> 1LD`; `D0 -> 1RB`, `D1 -> 0RB`.

- **Non-halting runs:** one right translated cycler,
  `B:1^k[1]011 -> B:1^(k+1)[1]011` in 7 steps (hand: `B1 D0 B1 D1 B0 C0 A1`),
  with evtc's 161 patterns its phases over various left contexts. No other
  kind in the surveys.
- **Transients are bounces whose sweeps are crawls** (slowest 3,550 steps
  from a span-53 start; 269, 522, 531, 859 from spans 6 to 12). In one round
  (from `B:... 1^4 010 1^4 (01)^16 0[0]` at step 1704): a left crawl, 36
  steps per 6 cells, turns `(01)^j` into `1^(2j)` (`D:...(01)^14 [0]11011`,
  `B:...(01)^11 111010[0] 1^6`, ...), crosses the `1^4 010` blocks, eats
  into the junk at the far left, and a right crawl takes the ones back to
  `(01)^j` and lengthens the right end by 2 cells. Rounds take 300 to 400
  steps, growing; one more `1^4 010` block forms each round from the left
  junk. When the junk is gone the left crawl reaches the blank and `A` halts
  there (`A:[0]110 1^8 0 1^6 ...` at 3,550). So the bounce is fuel-limited
  by the left junk and never runs for ever.
- **Rank.** With both frontiers exempt, 215 left (294 at 20 s), **all in
  one right side state, the word `01`**: `C:w[1]01`, `A:w[1]01`, `D:w[1]01`,
  the right-end turn that starts each left crawl. Exempting
  `ABCD:.*[.]01` too moves all 215 to the next word in (`001`). So this is
  the bouncer obstruction again: each round's turn at the right end has to be
  paid for by the left junk the round eats, which no side automaton next to
  the head sees.
