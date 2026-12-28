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

With the second fix in (`walkwr.py` as committed: a part-below state that
is a block, the phases its run may continue from, and a bound on the 1s of
cells cut back since the run was last lost, paid if the run breaks), the
prototype still takes none of 32 sampled A-failing sides at K = 6 (24
unbounded edges, 6 zero cycles, 2 over 25 s). An empirical check says why
no measure on top of this abstraction will do much: abstracting real walks
from random words (300 a side, nothing spurious) to K-prefix nodes, with
each edge's largest exact change of the measure, 32 of 40 sampled sides
still have a cycle of weight at least 0 outside the glider under every
measure tried (1s below the prefix, 1s below the top run, cells below the
top run). One node stands for words whose next steps differ, and the
worst case over them does not fall.

### 6. The tails are the wall: 212 machines wait only on V [ran]

The table and the walk do not depend on the tails beyond the halts and
escapes of visits on blanks: the K-prefix least fixpoint covers every visit
that ends, so tails are there only to show that visits end (Walk's
induction on the word above a tail). So W and A can be run on the 549
sides that fail V for want of a finite tail set, with the blank tail's
halts and escapes alone (`aonly.py` in scratch): 207 pass at K = 7, 8 more
at K = 9 and 2 by the ranked walk at K = 9; 239 fail A, 89 have a cell
process cycle, 14 fail W. The 217 sides are on 212 machines, about half of
the 445 holes (185 of them settle into translated cyclers from random
starts, 21 always halt, 6 are bouncers). For those machines the walk
family's whole argument goes through except one claim: that a visit on a
tail ends.

That claim is equivalent to there being no infinite descent other than
the escapes: a visit that does not end makes, at each depth, a sub-visit
that never comes back (the cell processes are finite, so by König an
endless visit goes endlessly deep), and past the original word each of
those sub-visits starts on a tail the earlier ones left. Shapes of the
tail sets (300 tails, 14 sampled sides): mostly many shapes with two or
more growing runs, `(1)^k 0 (1)^k`, `(1)^k 0 (1)^k 0 (1)^k`,
`(1)^k 0110 (1)^k 01`, so the left region is a counter that the visits
increment; only a few are single-run families like `(011)^k`, `(101)^k 1`,
`0 (011)^k`, `(110)^k 11` (`---1LB_1RC1LC_0LA0LD_1RB0RD R`, 19 shapes).
Visits on them take time about linear in the tail (179 steps on 27 cells,
815 on 174), sweeps rather than nested loops.

Two things that do not get around it:

- An induction on the word's length alone breaks on the second sub-visit
  of a cell (109 of the 217 sides have cell processes with two sub-visits,
  the rest more; none with one, which would make the induction go through
  with no tails at all): it runs on what the first left, which can be
  longer.
- The other side's walk family would catch an endless descent as its own
  walk (first arrivals at new depths are its arrivals over blanks), but
  only if that side passes in full, and then it decides the machine alone.

So what these 212 need is a tail argument that is not a finite list: a
regular tail language with a proof that visits on it end and stay in it,
which for counter-shaped tails means symbolic runs with exact counts (shift
rules through a block, as bouncer deciders use) rather than a
simulation per tail.

Bigger caps do not find a finite set. On the 516 sides still past 1000
tails, a cap of 20,000 with 20,000-step visits leaves none finite (260 past
20,000, 256 with a visit that does not end in 20,000 steps). The visits that
do not end are translated cyclers going left whose back-and-forth is wider
than the window of 8 cells (`0LA1LB_0RC1RB_1LA0RD_0RB--- R` writes
`(0)^n 1` at a quarter cell a step), escapes a wider window would catch,
but that only lets the closure run on. Among the 217 sides, 124 have no
tail of 20 cells or more among their first 200 (the set grows in kinds, not
in length: several short runs that vary independently), 31 have one
growing run, 46 two, 16 three or more.

A two-sided argument (not built) would drop the tails altogether. An
endless left visit goes endlessly deep, so the head keeps reaching blanks
with only blanks to its left: those first arrivals are the other side's
walk over blanks, and each of its steps either comes back down (a visit
that ends, so the other side's table covers it, tails or not) or goes back
up past where the endless visit began, which contradicts its being
endless. So if the other side's walk passes A and W, the endless visit
meets that side's glider, which the decider can stop on, and neither
side's tails are needed (nor the other side's visit cell check). It takes
both sides passing their walks, though: 5 of the 445 holes do with tails
left free, 4 of them not already among the five above.

Two more things about that argument and those tails:

- Its proof as written is classical (König: an endless visit has an endless
  chain of sub-visits). A constructive one, as the families here are (the
  theorems rest on `propext` and `Quot.sound`), would induct on the visit,
  and meets the same second sub-visit that breaks the plain length
  induction. So it is not a small change to `Walk.lean` even for its five.
- The tail sets are not a few run patterns. Writing every run of three or
  more copies of a block as `^k`, the first 1,000 tails of 16 sides have
  109 to 722 shapes and the first 3,000 have 295 to 1,952. The left region
  keeps a record whose number of segments grows, so shift rules through one
  run per pattern would not close them; a tail language for these is a
  finite automaton, with a check that visits map it into itself and end.

## Where this leaves the holes

| idea | holes taken | in Lean |
|---|---|---|
| larger tail sets (walk family, cap 1000) | 5 | kernel-checked (scratch module, 110 s); `4x2-walkV-pass.tsv` |
| a run left out of the ranked walk's count (`walkwr.py`) | 0 of 32 sampled | no |
| ranked walk on run tokens (`walkw3.py`) | fails both test machines | no |
| prefixes refined where the walk fails (adaptive K, scratch) | fails all 3 tried | no |
| two-sided walk, tails dropped | 5 candidates (4 new), not built | no |

Of the 445 (529 less the extent lane's 84): 212 pass W and A on one side
once tails are left free, so V (a tail argument) is all that stands
between them and the walk family; 248 have a side with a finite tail set
where only A fails, and there the K-prefix abstraction is the limit (no
measure tried on top of it ranks even the real walks). The groups overlap
in 157 machines, one side of each kind, and together cover 303 of the 445.

Emission: `python3 decidability/docket4x2/walkcert.py --emit
decidability/data/4x2-walk-pass.tsv,decidability/data/4x2-walkref-pass.tsv,decidability/data/4x2-walkK-pass.tsv,decidability/data/4x2-walkV-pass.tsv lean`,
then `lake build WalkBatch` (the new list's rows carry the cap and steps in
columns 6 and 7; rows without them keep 64 and 5,000).

## Lists

`../data/4x2-tailsfree-pass.tsv` (the 217 sides of section 6),
`../data/4x2-afail-holes.tsv` (the 248 A-only sides) and
`../data/4x2-holes445.tsv` (the holes as read here).

## Scratch

Probes and sweeps in the session scratchpad, `lane-blocks/`: `survey.py`
(walkref on both sides), `behave.py` (random starts), `aonly.py` and
`aonly2.py` (W and A with tails free), `tailcap.py` (bigger caps),
`tailshape.py`, `tailclass.py` and `shapes.py` (what the tails look like),
`emp.py` (rankability of real walks), `pdep.py` (sub-visits per cell
process), `wrsweep.py` (`walkwr.py` on a sample).
