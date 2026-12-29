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

### 3. All three movers decided: `MoversBatch` [ran, lean]

Smaller token memories do as well for the sweep (it does not need the `deep`
level to exist; its own levels are richer), and M3' and M5' rank the same way:

| machine | memory `KL.EL.GL / KR.ER.GR` | token states | levels | certificate |
|---|---|---|---|---|
| M3' `---0LB_1RC1LD_1LA0RB_1RC1LC` | `3.1.1 / 3.1.1` | 25 x 25 | 37 | 254 KB |
| M4' `0LA1LB_1RC1LA_1RD0RB_1LB---` | `3.1.0 / 3.1.1` (left times M4's run-parity set) | 24 x 25 | 47 | 231 KB |
| M5' `0LA1LB_1RC1LA_1RD0RB_1RA---` | `4.1.0 / 3.1.0` (left times M5's run-parity set) | 32 x 17 | 51 | 231 KB |

(`K` tokens remembered, the nearest `E` exactly, gaps `G` or more tokens out
forgotten.) Smaller memories that fail: M4' `3.1.1 / 2.1.-` (97 left), `4.1.1
/ 2.1.1` (119), `2.1.- / 2.1.-` (68); M5' `3.1.0 / 3.1.1` (82), `4.1.0 /
2.1.1` (120); M3' `3.1.0 / 3.1.1` (23). Larger ones that also rank: M4'
`4.1.- / 3.1.-` (102 levels, 3.4 MB), M5' `4.1.- / 3.1.-` (86, 3.5 MB), M3'
`3.2.- / 3.2.-` (38, 1.6 MB).

- `../docket4x2/tokens.py OUT` rebuilds `../data/4x2-movers-certs.txt` bit for
  bit in 16 s (one thread; `UTMOST` names the binary). `utmost rank 4 2 --from
  <list> --certs ../data/4x2-movers-certs.txt --no-search` checks all three in
  Rust.
- All three are their orbit's Rust-least table (`canon.py`), so the class run
  uses the certificates; codes 70621462, 673844419, 673844470, as in
  `../data/4x2-holes.tsv`. None is in another `4x2-*-proved.tsv`.
- Lean: Lake target `MoversBatch` (`lean/MoversBatch.lean`), modules
  `Generated.M4N2Movers.Split*` written by `--split-out
  ../data/4x2-movers-proved.tsv --lean Generated.M4N2Movers --lean-root lean`.
  `lake build MoversBatch` from an empty `.lake` (the `Utmost` modules
  included): 33 jobs, 64 s wall, 249 s CPU, largest process 3.6 GB resident.
  Each `decided` is an ordinary `machineDecidedBy_of_rank` on `[propext,
  Quot.sound]`.

So the frontier exemption and `hE` were not needed for these three: the
visits that grow with the start are paid for by a rank once the side automata
see the token parities. 96 holes left after these three.

### 4. The clean bouncer `0LB---_0LC0RD_1LD1LB_1RB1LA` over token sides [ran, dead so far]

The run/gap tokens of §2 are the wrong reader here: the bouncer's regular part
is `(10)^k`, every cell its own token, and the closed set the search learns is
already 75 x 14 (patched), so the product is large. Sweeps (one thread):
plain learnt sides 989 left; `3.1.0 / 3.1.1` (124 x 35 after the product)
2,310 left; `3.1.1 / 4.1.1` (147 x 51) 4,121 left. In the bouncer's own
coordinates (`4x2-bounce.md` §3, `t_i = c_i xor (i mod 2)`) the tokens are
domains, the maximal alternating stretches, which is what `bdom.py` reads; the
same memory scheme over domains (`dom.py` in the scratch: the last K domains,
the nearest by length class and end value, older ones by parity) is tried
next.

Domain tokens (`dom.py`) do worse: `2.1.1 / 2.1.1` (153 x 26 after the product
with the learnt set) 5,912 left after 19 levels; `3.1.1 / 3.1.1` (44 x 44 token
states) 29,040 left. With `4x2-bounce.md` §4 (no walls potential over any
sides tried), this agrees that the bouncer's obstacle is the measure, not the
reader: the walls a bounce eats are paid for by `LB0`'s two new walls, which
no class sees coming. Left open here; the token survey of the hE holes (§5)
comes first, at main's request.

### 5. Token sides over the other hE-reduced holes [ran]

At main's request: the 70 holes of `../data/4x2-holes-left.tsv` (less the three
movers) that rank with some frontier exempt in `4x2-aside-exempt.tsv`,
`4x2-nt-exempt.tsv` or `4x2-noclosed-exempt.tsv`, each tried without any
exemption over token sides (scratch `survey.py`, 4 workers of one thread,
results in the scratch `sv/`).

**Pass 1** (`3.1.1 / 3.1.1`, 25 x 25 token states, 60 s each): none ranks. The
leftovers after the product with each machine's learnt closed set: 28 machines
at 300 or fewer, the smallest H6 `---1LB_1LA0LC_1LA0RD_1RC1RD` 15 (search done
in 9 s), `0LA1LB_1RC0LC_0LA0RD_1RB---` 24, `0LB---_0LC1LA_1RD0LA_0RC0RD` 30,
`1LA1LB_0LC---_1LA0RD_0RC1RC` 32, `0LA1LB_1RC0LA_0LA0RD_1RB---` 52; machines
whose learnt sets are large (100+ states a side) leave thousands to 122,121.

- H6's 15 (`UTMOST_RANK_DUMP`): fourteen are `B1 -> 0LC` with `B` inside a run
  of 1s on a tape like `1011[1]11011`, and one is the frontier step
  `D:1101[0] -> C`. That is the counter's increment loop, which wants a counter
  level (digit values, as H5's `4x2-frontier.md` §4-5) rather than token
  parities; token sides plus that LP is the likely route, for the h6 lane.

**Pass 2** (the 28 at 300 or fewer, less M6 and M7, whose `evtc` sets lack
their gliders; variants `3.1.0 / 3.1.1`, `3.1.1 / 3.1.0`, `4.1.0 / 3.1.0`,
`3.1.0 / 4.1.0`, 150 s each; stopped after 31 tries on 9 machines): none
ranks, and the leftovers move only a little between variants (H6 15-17;
`0LA1LB_1RC0LC_0LA0RD_1RB---` 18-24; `0LB---_0LC1LA_1RD0LA_0RC0RD` 24-37;
`1LA1LB_0LC---_1LA0RD_0RC1RC` 30-51; `0LA1LB_1RC0LA_0LA0RD_1RB---` 46-118).
The search stops early on these, out of level shapes rather than time, so
the memory is not what they lack. The 18 of `0LA1LB_1RC0LC_0LA0RD_1RB---`
are one loop: `B` turning at `B:...101[0]011101`, `C` and `D` steps of the
same sweep, `A:[1]011101`. Its leftover classes mix halting and long runs.

**Pass 3** (main's 27 holes outside the hE group, less M6, M7 and the clean
bouncer, already tried, plus M3 `---1LB_1RC0LD_0RB1RC_1LA0LB`; `3.1.1 /
3.1.1`, `4.1.0 / 3.1.0`, `3.1.0 / 4.1.0`, 60 s each): none ranks.
`0LA1LB_0RC1RB_1LA0RD_0RB---` has no closed set that settles the small starts,
so nothing to rank over. The closest: `0LB---_0LC0RC_0RD1LA_1RB0RD` 22,
`0LB---_0LC0RC_0RD1LA_1RB0RB` 41, `0LA1LB_0LC---_1LA0RD_1RC0RC` 62, `1LB---_1LC0RC_0RD0LA_0RB1RB`
133, M3 219-256. Machines with large learnt sets (the block bouncers, the BCU)
leave thousands.

Every try is in `../data/4x2-tokens-survey.tsv` (176 rows). LP levels
(`lplevels.py`, `ones,states,events`) over the partial sweep of two near
misses (H6, `0LA1LB_1RC0LC_0LA0RD_1RB---`) leave 210 and 102.

**Reading of the survey.** The token memory was what the movers lacked: their
leftovers without it were the carry's parity bookkeeping. On the other holes
the sweep over token sides stops early for want of a level shape, not for
want of memory, and more memory or other variants move the leftover only a
little. What those machines lack is a level of another kind: digit values for
the counters (H6, as H5's LP), glider sets for M6 and M7, the walls measure for
the bouncer. Token sides stay a cheap first try for any new hole whose obstacle
is run parity next to the head.
