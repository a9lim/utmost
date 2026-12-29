# (4, 2): the bouncers among the holes (2026-12-28)

The bouncer slice of the 210 holes of `../data/4x2-holes-left.tsv`: mostly
group N (110 left), whose runs have records growing quadratically, plus the
two T/AT sides of category b in `../data/4x2-toprun-open.tsv`. The aim is a
family for arbitrary input: a bounce as one macro step, repeaters that grow
by a fixed word a sweep, and a measure on the input not yet eaten.

Both category-b machines are already kernel-checked and not in the holes left:
`1LB---_1LC0RD_1RD0LA_1RB0RB` (T) by the restored rank search
(`4x2-refine-proved.tsv`), `0LB---_0RC0LD_1RB0LC_1LB1LA` (AT) by counted runs
(`4x2-mac-proved.tsv`). So the slice is the N bouncers.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean.
Scripts: `../docket4x2/bsurvey.c` (survey simulator), others named `b*.py`.

## Log

### 1. The survey again, over the 110 N holes left [ran]

`bsurvey.c`: per machine, every start of 8 cells (each state and head cell,
100,000 steps) and 100 random starts at each of 8, 16, 32, 64, 128 cells
(1,000,000 steps). A run ends halted, as a translated cycler (two records
beyond the input in one state whose cells back to the farthest cell visited
between them agree, shifted; sound), or is classed by how the time of the
n-th record grows (exponent from the last three quarters of the records:
below 1.4 linear, below 2.6 a bouncer, else a counter). 6 s on the Mac for
all 110. Table: `../data/4x2-bouncers-survey.tsv`.

| kinds seen | machines |
|---|---|
| bouncer only (with halts) | 30 |
| bouncer and translated cyclers | 21 |
| bouncer and something else (BL, BCU) | 2 |
| translated cyclers only (with halts) | 32 |
| halted everywhere | 19 |
| counter, unresolved (CU, CTU) | 3 |
| unresolved (U, TU) | 3 |

So 53 machines with a bouncer run (the N lane's 67 of 142 less those closed
since), 19 that halt everywhere and 32 with cyclers only, for the sibling
lane.

Late shapes (`blate.py`, the configuration at the last records of runs from
random starts, runs of a block folded as `(u)^k`): from 24 random cells
most of the 53 halt every time (16 of 16 for 20 of them), so their bouncers
come from special starts. Where runs from random cells do not halt they
mostly become the clean bouncer of the blank-ish start with blank
surroundings, quickly: `0LB---_0LC0RD_1LD1LB_1RB1LA` (`D: (10)^k [0]
(10)^k`, two-sided) reaches `D: [0] (10)^138` at about 19,000 steps from
every one of 4 non-halting 20-cell starts, the same as from a short start;
`1LB---_0RC0LC_0LA0RD_1RB0LD` (`(100)^k`, two-sided) likewise. Some carry
input-shaped words for longer (`0LA1RB_1LC1RC_1RD0LC_0RA---`: `(1)^a 0
(1)^b 0 ...`, nested runs; `1LB---_0RC0LD_0RD1RC_1LA0LB`), which look more
like counters than bouncers.
