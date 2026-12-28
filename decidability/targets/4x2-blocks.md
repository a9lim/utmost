# (4, 2): the holes after the walk, trail and extent families (2026-12-28)

The class run's 529 open core tables (`4x2-holes.tsv` on the class lane's
branch), less the 84 the extent lane's second round takes
(`4x2-extent-holes.tsv`): 445 orbits. This lane starts from the wall the
walk-precision and extent lanes met from two sides, a walk that pushes a
periodic run on top and eats the word below it (`B: 1^k 0 1^j -> B:
1^(k+2) 0 1^(j-1)`, `A: (100)^j Y -> A: (100)^(j+1) Y'`), and from the
advice to look before designing. Scratch (probes, sweeps) is in the
session scratchpad, `lane-blocks/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.

## Log

### 1. What the walk family says of the 445, by side [ran]

`walkref.analyze` at K = 7 with translated cyclers, both sides of every
hole (20 s a side):

| side verdict | sides |
|---|---|
| V fails: more than 64 tails | 549 |
| A fails | 248 |
| V fails: a visit on a tail does not end | 73 |
| V fails: the visit cell graph has a cycle | 15 |
| W fails | 5 |

By machine: 192 fail V on both sides; 248 have one side where V and W
pass and only the walk fails (134 left, 114 right), the other side failing
V; 5 fail W on one side. So more than half the sides never get as far as
the walk: their visits leave unboundedly many tails.

### 2. What they do from random configurations [ran]

`behave.py` (scratch): 24 random configurations a machine (a random state,
up to 30 random cells, the head in the middle), 100,000 steps, the long
runs classified by their record times (a new cell reached on either side).

| behaviour seen | machines | of them with an A-failing side |
|---|---|---|
| only halts and translated cyclers | 303 | 211 |
| a bouncer (records quadratic in time) | 68 | 5 |
| a counter (records exponential) | 20 | 9 |
| every run halts | 52 | 23 |
| other | 2 | 0 |

So from a random start nearly all of them halt or settle into a
translated cycler quickly; long-lived structure is the exception. What
keeps them open is that some configurations take arbitrarily long to get
there (or never do), and the families cannot bound those transients. The
bouncers are mostly among the machines with V failing on both sides (63 of
the 68).

### 3. Clusters by table distance [ran]

Joining holes whose tables differ in one entry gives 306 clusters, 232 of
them single machines; the largest has 17 (`---?LB_1RC?LB_1LD0RB_?LA0LC` and
neighbours, every random run halting, both sides failing V) and the next 10
(`---?LB_??????_1LA0RD_1RD1RC`, one side failing A). So the holes are not a
few families with many members; whatever takes them has to be a uniform
argument.

The largest cluster's machines halt from every random start, with the
longest halting time from words of length n growing roughly quadratically
(535 steps at n = 12 for `---1LB_1RC1LB_1LD0RB_1LA0LC`). Its space-time
diagram is a bouncer that writes `(10)^k` going right and returns, one
period longer each round, until the end of the input lets it halt. The walk
fails it because the left visits leave the tails `(01)^k`, `1(10)^k 1`, ...
of every length.

### 4. Why V fails: the tail sets are periodic and infinite [ran]

The 549 "more than 64 tails" sides, sampled (14): the tails are a few
shapes with one periodic run whose length grows, `(01)^k`, `(001)^k`,
`(100)^k 1`, `(1)^k`, `(1)^k 0 (1)^4 011`. A visit to the blank region comes
back one block longer each time, so the tail set is a regular language, not
a finite one. Raising the cap to 1000 tails and the visit fuel to 50,000
steps makes 25 of the 637 V-failing sides finite (the rest still pass
1000); five of those then pass the walk (walkref at K = 7), with 88 to 840
tails:

    ---1LB_0LC0LD_1RD0LA_1RC0RD L   840 tails
    ---1LB_1RC0LA_1LD0RD_1RB1LC R    88
    0LA0LB_1RB0RC_0RD---_1LA1RC R   184
    0LB---_1LC0RC_1RD1LA_1LA0RD R   140
    0LB---_1LC1RC_1RD0LD_1LA0RD R   170

These are plain `Walk.Cert`s, and the steps were already enough at 5,000.
`walkcert.py` takes the cap and steps as two more columns
(`../data/4x2-walkV-pass.tsv`). [lean] A scratch module of the five
(`walkcert.py --test`) passes `lake env lean` in 110 s.

Of the other 20, most fail W: the visit's cell process has a cycle (a cell
sends unboundedly many sub-visits down, a counter), which no tail cap
changes.

### 5. Why A fails: periodic prefixes [ran]

The ranked walk (`walkw.py`, K = 8, D = 20) on the 248 sides where only A
fails: 193 unbounded edges, 41 zero cycles, 14 positive cycles. The failing
strongly connected parts sit on periodic prefixes almost every time:
`B:00100100 B:11001001`, `D:10010010`, `C:11011011 B:10110110`,
`D:11111111 C:11111111`, `B:10101010 C:01010101`. That is the wall: a top
run longer than K, whose length the K-prefix cannot see, and either the
bound through it is lost (a visit goes down the run and back, cutting run
cells back below the prefix, one count each) or the run's length matters
(its parity).

`walkwr.py` (prototype) measures a node with a periodic prefix by the 1s
below the run that continues it, with the run's state carried in the table
keys. On the wall machine `---0LB_1LC1RD_1LA1LC_0RB1RB` it still fails, and
the trace shows both halves of the problem:

- A visit that goes past the run's end comes back up through the run
  cutting its cells back below the prefix after the run state was lost, so
  every one counts again (fixable: let the cells cut back start a new run,
  with their count kept so it can be paid if they do not continue it).
- `B:1^8 -> D:1^8` is in the abstract walk, though no real walk from
  `B:1^k 0 1^j` ever reaches `D` (3,000 random walks): whether the visit
  comes back in `B` or `D` depends on the run's parity, which the K-prefix
  does not know. From `D` the walk buries the run under a 0 and grows a new
  one on top, and along that spurious cycle the count below the top run goes
  up. So a ranking on top of the K-prefix abstraction does not get through;
  the abstraction has to know the run's length modulo its period, which is
  what run tokens (`walkabs3.py`) do.

`walkw3.py` (prototype) is the ranked walk on run tokens (walkabs3's
`make`, counts kept modulo P): it fails the same machine with unbounded
edges, because a run token cut past the K-token window holds an unknown
number of 1s; only runs at the top may grow (`-r1`), and it still fails
(`B:(1)^0 0 1` loops: the cut below a token window again).
