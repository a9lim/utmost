# (4, 2): the N machines that move a defect, and ranks that aren't linear (2026-12-28)

The slice: the 30 group-N machines the everywhere lane left
(`4x2-everywhere.md` §8): 6 halt from everywhere, 21 halt or end in a
translated cycler after bouncing, 3 slow halters. The question: a rank that is
lexicographic or piecewise, with a coordinate that resets at the turn while a
higher one falls, and whether `Rank.lean`'s format carries it.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[dead] tried and broke. Scripts: `../docket4x2/df*`. Scratch: the session
scratchpad, `def/`.

## Log

### 0. The 30, and two tools [ran]

`dfworst.c`: every tape of `L` cells, every head position and state, the
slowest halt (C, seconds for `L = 16`). `dfntr.py`: a trace with the tape
*normalized*, each cell XOR its position's parity, as `.`/`#` with the head a
letter (upper case on `.`), every step or only at turns; an alternating
stretch reads as a solid block, a defect as a block boundary.

Slowest halts over all tapes of `L` cells (the six that halt from everywhere):

| machine | L=6 | 10 | 14 | 16 |
|---|---|---|---|---|
| `---0LB_1LC1LB_1RD0RA_1LB0RC` | 254 | 425 | 842 | 1088 |
| `---1LB_1RC0LD_1LD0RB_0LA0LC` | 66 | 179 | 301 | 512 |
| `---1LB_1RC0LD_1LD0RB_1RB1LA` | 114 | 164 | 257 | 275 |
| `---1LB_0LC0RA_0RD1LA_1LC1RD` | 147 | 621 | 2535 | 5092 |
| `---1LB_1LC0RA_0RD0LA_1LA1RD` | 120 | 498 | 2028 | 4073 |
| `0LB---_1LC1LB_1RD0RD_1LA1RC` | 594 | 663 | 1079 | 1198 |

### 1. Machine 2, `---1LB_1RC0LD_1LD0RB_0LA0LC`, in normalized form [hand] [ran]

With `u = c XOR parity`, an alternating stretch is a run of constant `u` and a
defect is a *wall* (two equal raw neighbours = a `u` boundary). Relative to a
polarity `π` (the value being swept) the machine is a run sweeper:

- `B[π]`: `u=π` → write `1-π`, R, `C[π]`; `u=1-π` → write `π`, L, `D[π]`.
- `C[π]`: `u=π` → write `1-π`, R, `B[π]`; `u=1-π` → write `π`, L, `D[1-π]`.
- `D[π]`: `u=π` → write `1-π`, L, `C[1-π]`; `u=1-π` → write `1-π`, L, `A[π]`.
- `A[π]`: `u=1-π` → no change, L, `B[1-π]`; `u=π` → halt.

Every pass flips the run it sweeps, so the run behind the head merges with what
it swept; the turns are four local dances. At the left end of a run: the `C`
turn eats 1 cell of the run beyond, the `D` turn eats 3, consumes a run of
length 2 (and one cell of the next), or halts on a run of length 1. At the
right end: the `C` turn eats one cell of the next run (in the blank, whose
normalized form is `.#.#`, the block grows by 2 a round); the `B` turn absorbs
the next run and leaves a new wall 4 cells inside the swept block, which
becomes the next left turn point (the "turn point jumps right" of the slow
runs). The macro rank I had in mind, (right-junk runs, length of the next run,
position of the block's left wall, phase, distance to the turn), is not
monotone on all configurations: a 15-step right-moving glider
`11[0]01` → `011[0]01` (C reading 0, period 15, shift +1) turns a run of 1s
into 0s and keeps the wall count level, and it is real, not an artifact of the
abstraction (checked by hand). So the rank needs more regimes than the bounce.

### 2. `dflp.py`: LP over position features [ran] [dead for now]

`dflp.py` (here) is `evlp.py` with, for each event set `S` (walls, ones,
zeros), the count `c_S`, the reset counter `d_S`, a copy `p_S` (cells before
the last `S` cell, counted from the far end: where the nearest wall is) and
`y_S` (the gap between the last two `S` cells: the length of the next run),
all linear with 0/1 entries, so still `Rank.lean` levels. Side automata `nb`
times the nearest 1 to 6 cells (`n1`..`n6`, `n4`-`n6` added here). On
machine 2 every combination stops after 1 level. The obstruction, found by
Bellman-Ford on the live class graph with the level "walls on the right"
(and "walls on both sides"): positive cycles, and with `n4` the 15-step glider
above. A linear level with constant coefficients on a strongly connected live
graph is a potential plus fixed feature weights, so any class cycle that gains
walls kills it.

`utmost rank` with the nearest 4 cells refined (16 x 16 side states): 17
levels, 601 transitions left, 10 s.

### 3. Prior art from the coordinator [read]

Yokoyama's reversible (4, 2) (`yokoyama-lab/small-machine-zoo` a5f5344)
decides every reversible (4, 2) machine from every finite tape with "a
potential, defined through finite automata that read the two halves of the
tape, that does not increase until the machine halts or reaches a situation
from which it never halts. This bounds the tape." That is weaker than a rank
(non-increasing, not falling) and the decider is bounded simulation with cycle
detection; it needs the tape to stay bounded, which the defect machines
(growing by 2 a round) don't, but the counters (machines 4, 5) nearly do.

### 4. Machines 4 and 5 are binary counters on a frame of period 3 [hand] [ran]

Machine 5, `---1LB_1LC0RA_0RD0LA_1LA1RD`, has macro rules that are exact on
any tape. `A` on 1 at `p` goes to `B` at `p-1`. `B` on 0 writes 1 and moves
left. `B` on 1 does a 3-step dance (`0RA`, `A` reads the 1 at `p`, `1LB`, `B`
now reads 0) that also leaves the cell 1. So:

- `A` on 1 at `p`: cell `p-1 := 1`, `C` at `p-2`. `A` on 0: halt.
- `C` on 1: clear it, `A` at `p-1`. `C` on 0: `D` at `p+1`.
- `D` on 1: right. `D` on 0: write 1, `A` at `p-1`.

A left pass from a fill at `f` reads the cells by residue mod 3. Cells at
`f-1-3j` (`A`) have to be 1, or the machine halts. Cells at `f-2-3j` are set
to 1. Cells at `f-3-3j` (`C`) are cleared while they are 1; the first 0 at a
`C` cell, `c`, is where the pass turns right. From there `D` fills the first 0
to the right, which is the lowest cleared `C` cell. This is a binary
increment. The digits are the cells `c + 3k`, `k >= 1`, the least significant
next to the anchor `c`, and the counter reads `0 (1 1 d)^K` from `c`.

An overflow (every digit 1) sends `D` past the top to the next 0 `g`. The
next pass is then framed by `g mod 3` against `c mod 3`:

- the same phase: one more digit;
- shifted: the pass clears the old `B` cells and reaches the anchor as `A`
  (halt), as `B` (the anchor is filled and the pass runs on into the left
  junk), or as `C` (a new anchor).

Machine 4, `---1LB_0LC0RA_0RD1LA_1LC1RD`, is the same counter with the roles
moved round. Its `C` cells must be 1 (0 is the turn), its `A` cells must be 1
(0 halts), and its `B` cells are cleared (`B` on 1 is the same 3-step dance).
The digits sit at `c + 1 + 3k`, and the frame is `0 (d 1 1)^K`. So both halt
from everywhere: every overflow either halts or uses up junk, and the junk
between overflows is finite. The halting time doubles every two cells (§0)
because of the counter.

The rank this needs is lexicographic:

1. Junk not yet framed, on both sides. This falls at each overflow that runs
   into junk, and at each pass that runs past the anchor.
2. A phase term that falls at each aligned overflow onto the blank. It is
   finite: after an aligned overflow onto the blank, the next overflow is
   shifted by one, and the clean run halts within two or three of them.
3. The counter's capacity left, `sum over digits (1 - d_k) 2^k`. This is an
   exponential level.
4. The position inside the pass.

Level 3 is in the format already, and the solver finds such levels. The two
binary counters the sweep batch closed (`0LB---_1RC1LB_0LD1RD_1RA0RC`,
`1LB---_0RC0RA_1RB1LD_1RC0LD`, both in `4x2-sweep-certs.txt`, decoded with
the scratch `dec.py`) each have a level-2 right automaton of dimension 2 with
spectral radius 2 and 0/1 entries. In the first, `AR[2,0] = [[1,1],[1,1]]`,
which doubles the value on each cell that side state 2 reads as 0. That is an
exponential weight on digits, read by a weighted automaton over ℕ. So
`Rank.lean` carries counter ranks as it stands. The levels are in the format;
what is missing is side automata that know the frame.

Levels 1 and 2 need side automata that know the frame: where the counter's
`(1 1 d)*` suffix starts and in which phase. A DFA reading from the far end
can get this. For each phase, keep how recently a 0 last broke that phase's
frame. The counter's phase is the one whose last break is oldest, so the
recency order of the three phases (6 orders) times the position mod 3 is 18
states. `utmost rank --refine` takes one regex a pattern. The nearest I can
write are the base-phase patterns of §5 (ones since the last 0, length to
the last 1, mod 3), which see a frame of all-1 cells but not one with `d`
digits in it.

[ran] With the base-phase patterns, the SAT search gets close:

| machine | search | levels | transitions left | time |
|---|---|---|---|---|
| machine 4 | plain, budget 5.9M conflicts | 19 | 25 | 400 s |
| machine 4 | default budget | 24 | 25 | 7 s |
| machine 5 | `--sweep` | 20 | 8 | 6 s |

Machine 5's 8 are the pass's `A`-`B` dance and the `D` turns, all in the
left catch-all side state, which is the frame the patterns don't see. My
LP (`dflp.py --exp ez,hz --phases`, exponential features and per-phase
power sums over a mod-3 component) stops after 1 level on both machines.
That LP has one feature coefficient for all classes, so it cannot switch a
level on at the overflow. [dead]

### 5. The 28 left, with base-phase refinements [ran] [dead]

Of the 30, two are no longer holes on main: machine 3 and
`---0LB_1RC0LD_1LB0RB_1RB0LA`, both by the precision lane's `ExtentEsc`. The
sweep batch took none of mine. `dfsweep.py` (here) is `bsweep.py` with
several patterns a try. Over the 28 it ran, per machine, at 20 s each:

1. `--sweep` with `A:(.*0)?1(...)*[0]` and `A:[0](...)*1`;
2. the same with mod 2;
3. set 1 with the one-cell window added;
4. set 1 plain.

No ranks. The closest are `---0LB_1LC1RB_0RC1LD_0RB1LA` (19 left) and
machines 5 and 4 (21 and 25). Then `1LB---_1LC0RD_1LA1LD_1RB0RB` at 95, and
the rest in the hundreds to 10^5 (on the plain try the class sets become
huge).

### 6. The frame patterns, and DefectBatch [ran] [lean]

The base-phase patterns of §5 split side states by the residue of the ones
since the last 0. That does not tell a counter's frame from junk, because a
`d = 0` digit is a 0 too. What does tell them apart is whether the last two
zeros are aligned:

    Z3L  A:.*011(111)*01*[0].*     the left half's last two zeros are 3k apart, ones between
    Z3R  A:.*[0]1*011(111)*0.*     the same on the right (nearest the head first)

Inside a counter's frame `0 (1 1 d)^K`, two zeros with only ones between
them are always `3k` apart. Junk breaks that. So `Z3L` together with the
base-phase pair (`B3`) gives a side automaton of 28 left states and 4 right
states. That automaton reads the frame's phase at the head, and the rank's
levels read the digits. On that automaton the search finds ranks for both
counters, in 5 to 9 s:

| machine | levels | levels with a side matrix of spectral radius 2 or more |
|---|---|---|
| machine 5 | 18 | 9 |
| machine 4 | 25 | 13 |

Both ranks came from `--sweep`, with the frontier level last (the bouncers
lane's §3). Adding `Z3R` gives ranks too, of 64 and 103 levels. The plain
(non-sweep) search with all four patterns leaves 624.

Exponential levels are not optional here [hand]. A rank falls strictly, in
lexicographic order, on every step outside the closed set. If each of its
`k` levels were bounded by a polynomial in the tape length `L`, a run would
be bounded by that polynomial to the power `k`. Both counters' slowest
halts double every two cells (§0), so some level has to reach values
exponential in `L`, and the solver found such levels without being told to.
(Every certificate in the batch has levels of radius 2 or more, so their
presence alone shows little; it is the counters that need them.)

Other variants:

- `Z2L`, `Z2R`: the mod-2 versions, `.*01(11)*01*`.
- `O3`: the version for ones, `.*100(000)*10*` and its mirror. It is the
  same alignment for a frame of zeros with ones in it.
- `WP`: the parity of the alternating stretch since the last wall,
  `.*(00(10)*|11(01)*)` and its mirror.
- `Z2W`: the last two walls at even distance.

Passes over the 28 (`dfsweep.py`, 20 s a try, 6 at once, about 4 minutes a
pass):

- p2 (`B3+Z3L`, `B3+Z3R`, `B3+Z3L+Z3R`, `B2+Z2L+Z2R`): 4 ranks.
- p3 (`WP`, `B2+Z2+W1`, `B3+Z3+W1`, `O3+Z3`; `W1` is the one-cell window):
  2 more, both by `O3+Z3`.
- p4 (`WP+Z2W`, `WP+W1`, `WP+Z3+B3`, `O3+Z3+B3`): none.

**DefectBatch** (`decidability/data/4x2-defect-certs.txt`,
`4x2-defect-proved.tsv`; `python3 decidability/docket4x2/dfsweep.py --emit
... lean`, then `lake build DefectBatch`): 6 machines, 54 jobs, 33 s wall on
the Mac from Utmost's oleans (cloned from the main checkout), 2.6 GB peak
RSS. `#print axioms` on all six `decided` theorems gives `[propext,
Quot.sound]`.

| machine | kind (§0) | set |
|---|---|---|
| `---1LB_1LC0RA_0RD0LA_1LA1RD` (machine 5) | halts everywhere, counter | `B3+Z3L` |
| `---1LB_0LC0RA_0RD1LA_1LC1RD` (machine 4) | halts everywhere, counter | `B3+Z3L` |
| `---0LB_1LC1RB_0RC1LD_0RB1LA` | halt or translated cycler | `B3+Z3L` |
| `0LB---_0LC0RD_1RD1LC_1LA1RB` | slow halter (slowest 275,280 steps) | `B2+Z2L+Z2R` |
| `0LA1LB_1RC0LC_1LA0RD_1RB---` | halt or translated cycler | `O3+Z3` |
| `1LB---_1LC0RD_1LA1LD_1RB0RB` | halt or translated cycler | `O3+Z3` |

`0LA1LB_1RC0LC_1LA0RD_1RB---` is the translated-cycler example that the
bouncers lane's §10 says no split or window enlarges. The frame patterns do,
because the side automata come to know the alignment of the zeros.
`utmost rank 4 2 --certs F` without `--split-out` or `--no-search` is the
class-run form, and it runs a rank search on every machine with no
certificate (all 56 million). The emit form, `--certs F --split-out P --lean
M --lean-root R`, used by `bsweep.py`, `evsweep.py` and the rest, doesn't
search (main's correction). `dfsweep.py --emit` passes `--no-search` as
well, which is harmless.

Against main: `0LB---_0LC0RD_1RD1LC_1LA1RB` is also in
`4x2-counter-proved.tsv` (CounterBatch), so 5 of the 6 are new.

The answer to the format question, then. The format carries these ranks as
it stands. Lexicographic levels already let lower levels reset when a
higher one falls, and exponential weights are ℕ-weighted automata of
dimension 2 that the solver finds unprompted. What the defect and counter
machines lacked was side information: automata that know the phase of the
structure next to the head relative to the last break in it. A regular
pattern passed to `--refine` gives that. No Rust or Lean change was needed.

### 7. The same sets over the other holes [ran] [lean]

The three sets that paid on the slice (`B3+Z3L`, `O3+Z3`, `B2+Z2`) were
run over the 110 holes outside it (main's `4x2-holes-left.tsv` after the
sweep batch), with `--sweep`, 20 s a try and 8 at once: about 19 minutes on
the Mac. They give 14 ranks: 12 in group A and 2 in N. Every one is still a
hole in main's current list (132).

| machine | group | set |
|---|---|---|
| `---0LB_1RC0LC_1RD1LA_1LA0RB` | N | `O3+Z3` |
| `---0LB_1RC1LA_1RD0LC_1RB1LC` | A | `B3+Z3L` |
| `---0LB_1RC1LA_1RD0LC_1RB1RB` | A | `B3+Z3L` |
| `---0LB_1RC1LA_1RD0LD_1RB0LD` | A | `B3+Z3L` |
| `---0LB_1RC1LA_1RD0RB_1RB0LD` | A | `O3+Z3` |
| `---0LB_1RC1LA_1RD1LD_1RB0LD` | A | `B3+Z3L` |
| `---0LB_1RC1LB_1RD0RA_1RB0LD` | A | `B3+Z3L` |
| `---1LB_1LC0RB_1LD1RC_1LB1LA` | A | `O3+Z3` |
| `---1LB_1LC0RB_1LD1RC_1RD1LA` | A | `O3+Z3` |
| `---1LB_1RC0LA_1RD1LD_1RB0LD` | A | `O3+Z3` |
| `1LB---_0RC1LD_0LA1RB_1LC0RC` | N | `O3+Z3` |
| `1LB---_1LC0RB_1LA1RD_1RA0RC` | A | `O3+Z3` |
| `1LB---_1LC1RB_1LA1LD_1LC0RD` | A | `O3+Z3` |
| `1LB---_1LC1RD_1LA0RC_0LC0RB` | A | `O3+Z3` |

`---1LB_1LC0RB_1LD1RC_1LB1LA` and `---1LB_1LC0RB_1LD1RC_1RD1LA` are two of
the holes four entries from the BBB(4) Collatz machine (the bouncers lane's
§9). Each has a rank, so neither is a Collatz-like round map.

**DefectBatch now holds 20 machines**: the 6 of §6 and these 14, in
`4x2-defect-certs.txt` and `4x2-defect-proved.tsv`. `lake build
DefectBatch` runs 156 jobs in 80 s wall on the Mac, from Utmost's oleans,
with 2.9 GB peak RSS. `#print axioms` gives `[propext, Quot.sound]` for
all 20 `decided` theorems. Each theorem is `MachineDecidedBy machine
decider`, by `machineDecidedBy_of_rank`.

Overlap with main as it stands: the two counters are also in
`4x2-span-proved.tsv` (the span lane), and `0LB---_0LC0RD_1RD1LC_1LA1RB` is
in `4x2-counter-proved.tsv`. That makes 17 of the 20 new, and 132 holes
become 115.

The class-run form (`utmost rank 4 2 --certs ... --no-search`) counts 18 of
the 20 as "both checked". The two it leaves out are
`1LB---_0RC1LD_0LA1RB_1LC0RC` and `1LB---_1LC1RD_1LA0RC_0LC0RB`; each,
given alone, gives 0. The split form emits all 20 and the kernel checks
each one, so the 20 theorems stand whatever the reason. Why the class run
skips those two is unknown. One guess is that its enumeration never reaches
them in that form, or that something earlier in it filters them out.

What is open in the slice: 22 machines. The nearest to a rank are machine 2
(`---1LB_1RC0LD_1LD0RB_0LA0LC`, 146 transitions left), machine 1
(`---0LB_1LC1LB_1RD0RA_1LB0RC`, 194), `---0LB_1RC1LD_1LA0RB_1RC1LC` (140),
and the two `0LA1LB_1RC1LA_1RD0RB_1?B---` (103). These are the
period-2 defect movers. For them the analogues of `Z3` I tried (`Z2`,
`WP` for the parity of the stretch since the last wall, `Z2W` for the
last two walls at even distance) don't give ranks. The structure they need
is still unknown; for machine 2, §1's glider is a lead.
