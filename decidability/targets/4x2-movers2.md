# (4, 2): the period-2 defect movers, second pass (2026-12-29)

The movers2 lane. Targets, all group N in `../data/4x2-holes-left.tsv`:

| name | machine |
|---|---|
| M3' | `---0LB_1RC1LD_1LA0RB_1RC1LC` |
| M4' | `0LA1LB_1RC1LA_1RD0RB_1LB---` |
| M5' | `0LA1LB_1RC1LA_1RD0RB_1RA---` |
| bouncer | `0LB---_0LC0RD_1LD1LB_1RB1LA` (after the movers) |

`4x2-movers.md` §4-5 and `4x2-frontier.md` §1 have the earlier reads. Marks:
[ran], [hand], [read], [lean], [open], [dead]. Scratch:
`/private/tmp/claude-501/s/108434598446/scratchpad/movers2/`.

## Collatz watch

(none met yet)

## Log

### 1. M4' as a hole rewriting system [hand, ran]

`0LA1LB_1RC1LA_1RD0RB_1LB---`. Only `B0`, `C1`, `C0`, `D0` write; the left scan
(`A0 0LA`, `A1 1LB`, `B1 1LA`) changes nothing and carries the parity of the 1s
passed in the current run. Call `B` on a 0 at `h` a *hole*. From a hole, with
`a b c` the cells `h-1, h+1, h+2`:

| rule | `a [0] b c` | result |
|---|---|---|
| S | `a [0] 1 0` | `a 1 0 [0]`: hole at `h+2` (2 steps) |
| T0 | `0 [0] 1 1` | `[0] 1 0 1`: hole at `h-1` (5 steps) |
| T1 | `1 [0] 1 1` | `1 1 0 1`, `A` at `h-2` scanning, having read the run through `h` |
| U0 | `0 [0] 0 0` | `[0] 1 1 1`: hole at `h-1` |
| U1 | `1 [0] 0 0` | `1 1 1 1`, `A` at `h-2` scanning |
| H | `a [0] 0 1` | halts (`C0 1RD`, `D1`) |

S and T each move one 1 one cell left; U adds three 1s; the scan changes
nothing. After T1, U1 the scan is an honest left scan of the tape (its state is
the parity of the run read so far). A frontier visit `B:.*[0]` is U at a hole
past the right end; `B:[0].*` is a hole left of the leftmost 1.

Read on runs of 1s (`r_i`) and gaps (`g_i`), the scan stops left of the
rightmost odd run; then:

- lone 1 (`r = 1`) with gap `>= 2` on its left: S moves it one cell left, and
  the *carry* `1^j 0 [0] 1^r -> (T0, S) -> 1^(j+1) 0 [0] 1^(r-1)` takes it
  right through the even runs: `1 0 1^(2k) 0 -> 1^(2k) 0 1 0` (the even run
  moves left by 3). At the next gap `g'` after an even run: `g' = 1` the carry
  goes on; `g' = 2` halts (`[0] 0 1`); `g' >= 3` or the right end, U0 then T1
  make `1 0 0 0 0 -> 1 1 0 1 1` (absorbed) and the scan goes on left.
- lone 1 with gap 1 on its left: `1^a 0 1 0 1^(2k) -> 1^(a+2k) 0 1 0`, the run
  on the left swallows the next even run and the lone 1 carries on.
- odd run `r >= 3`, gap 1 on its left: T1, `1^a 0 1^r -> 1^(a+1) 0 1^(r-1)`,
  scan goes on (the cascade).
- odd run `r >= 3`, gap `>= 2` (or the left end): one cell splits off as a lone
  1 into the gap and is carried right through `1^(r-1)` and on.

Checked by simulation on the cases above (`ev.py`, `tr.py`).

**The macro count is monotone** [hand]. The number `O` of odd runs is level
through every carry and split, falls by 1 at every absorption (interior or at
the right end), and by 2 or 0 at T1. Within a carry it is not: at
`1^j 0 [0] 1^r` with `j + r` even it reads 0, 2, 2, 2, 0, ... (the transient
`+2` the frontier lane saw). A virtual count that is level through the carry:
at the carry form `1^j 0 [0] 1^r`, count the pair as `1^(j+r-1)` and a lone
1; at an S-hole `1^j [0] 1 0 1^s`, as `1^(j+s)` and a lone 1. This needs the
parity of the run on the head's left and of the two runs on its right, which
side automata can carry; the deep runs are counted by a weighted feature.

### 2. M4' ranks outright over token side automata [ran]

Side automata that remember the last few *tokens* (a run of 1s by length class
1, 2, odd `>= 3`, even `>= 4`; a gap by 1, 2, `>= 3`), the nearest one exactly
and the older ones by run parity and gap 1 / `>= 2` only, the left one times the
closed set's own 4-state run-parity automaton (`tok.py`, `mksides.py` in the
scratch). The weighted count of odd runs pushed out of the memory is the
`deep` feature on each side.

- **The abstract class graph** (every class transition the automata allow, with
  weight the change in `deep_L + deep_R`) has a positive cycle for memories of
  2 or 3 tokens on the left: the carry pushes the lone 1 and the run behind it
  out of the left memory, and the scan back reveals an even run in their place
  (`t2.py`, `t3.py`). With 4 tokens on the left and 3 on the right there is
  none, even with only the nearest token exact (107 x 39 states): a level
  `deep_L + deep_R + f(class)` weak on every transition exists.
- **The plain sweep then needs no exemption and no LP**: `utmost rank
  0LA1LB_1RC1LA_1RD0RB_1LB--- --sweep` with `UTMOST_RANK_SIDES` = those
  automata (107 x 39 after the product with the closed set) finds and checks a
  complete rank, 102 levels (dimensions 1-3), 24 s, one closed set (the
  searched `0x4209` one). Certificate line 3.4 MB.

So M4' is an ordinary `machineDecidedBy_of_rank`, no `hE`. What the side
automata had to see was the parity of the runs the carry hands across the head.
