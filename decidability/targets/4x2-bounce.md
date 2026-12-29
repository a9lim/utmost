# (4, 2): the clean bouncers, with one bounce as a step (2026-12-28)

The clean bouncers among the N holes of `../data/4x2-holes-left.tsv` (111
left): machines that eat whatever garbage the input holds and then bounce
for ever, growing at both ends. By the bouncers survey
(`../data/4x2-bouncers-survey.tsv`) the B kind left in the holes is 6
machines plus one BCU:

```
0LB---_0LC0RD_1LD1LB_1RB1LA    (10)^k two-sided, the guess lane's main example
---0LB_1RC0LC_1RD1LD_1LA0RB
0LB---_1RC0LC_0RD0RA_1LA1RB
1LB---_1RC0LB_1LD0RB_0LA0LC
1LB---_1RC0LB_1LD0RB_1LA0LC
1LB---_1RC0RB_1LD1LC_1RB0LA
1LB---_0RC0LD_0RD1RC_1LA0LB    BCU (a binary counter by 4x2-bouncers.md section 9)
```

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch under the session scratchpad `bounce/`.

## Log

### 1. How `0LB---_0LC0RD_1LD1LB_1RB1LA` eats garbage [ran, hand]

The table: `A0 0LB, A1 halt; B0 0LC, B1 0RD; C0 1LD, C1 1LB; D0 1RB, D1 1LA`.

- **Right sweep** `D0 -> 1RB`, `B1 -> 0RD`: reads `0 1 0 1 ...` and writes
  `1 0 1 0 ...`, so it complements (shifts) the alternating stretch it
  crosses. The cell it has just written and the head cell are always equal,
  a wall that rides with the head.
- **Left sweep** `B0 -> 0LC`, `C1 -> 1LB`: read-only over `... 1 0`.
- The right sweep ends at the first wall ahead. At a `00` wall (B sees 0)
  it turns (`B0`, `C1`, then the left sweep), and the `00` wall and the
  riding wall both disappear. At a `11` wall (D sees 1) a four-step zigzag
  `D1 A0 B1 D0` leaves a `00` wall two cells behind and the sweep goes on.
- Halting needs `A` on a 1; the left sweep meeting `1100` (C sees 0, D sees
  1, A sees 1) halts.

With garbage on one side only, the tape at each far turn (scratch
`farturns.py`) is `(10)^k` followed by the garbage, and **each bounce eats
the garbage from its near end, about one wall a bounce**, leaving the part
beyond the first wall or two untouched. From `D:101010[0]10101` + 80
random cells: walls 39, 38, 37, 34, 33, 30, 29, ..., 17, then the last few
at the right end, then the clean bouncer (`len` grows by 3 a bounce).

### 2. The rank format already carries a bounce checkpoint [hand]

A tempting new criterion: a level `G` weak on every step, a regular set `F`
of checkpoints (say, the turns at a blank end), and levels `(G, R...)` good
on every step that does not start in `F`, with no path from `F` to `F` in
the class graph that avoids a `G`-strict transition. Then `R` may jump at a
checkpoint, as "steps left in this bounce" has to. But this is an ordinary
rank already: put between `G` and `R` the class-constant level
`h(class) = 1` if the class reaches `F` by a path of `G`-weak transitions,
else `0`. It is weak on every `G`-weak transition and strict on every step
from `F` (the target cannot reach `F` again). The search's free `d = 1`
levels are exactly these. So the bounce as a step needs no new Lean; what
it needs is a class graph in which every return to a checkpoint crosses a
`G`-strict transition, which is a property of the side automata.
