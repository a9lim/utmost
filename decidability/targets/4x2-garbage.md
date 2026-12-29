# (4, 2): bouncers that eat garbage, ranked through a parse of processed vs garbage (2026-12-28)

The garbage lane. The noclosed lane (`4x2-noclosed.md`,
`../data/4x2-noclosed-exempt.tsv`) gave closed sets and frontier-exempt ranks
for 10 N holes, all bouncers plus translated cyclers, whose frontier visits
grow with the input: a bouncer chewing through garbage, one frontier visit a
bounce. `hE` there wants a measure of the garbage left that falls each
bounce. This lane reads the bounces by hand and tries side automata that tell
the processed part from the garbage, weighted by garbage, through `--sweep`
and `lplevels.py`'s LP (the frontier lane's H5 method, `4x2-frontier.md` §5).

The ten:

```
---0LB_1LC0LC_1RD0LA_1RB0RB   learnt set, learnt sides, left exempt
---0LB_1RC1LD_1LA0RB_1RC0LC   learnt, learnt, right
0LA1LB_1RC0LC_0LA0RD_1RB---   learnt, learnt, left
0LB---_1LC0RD_1RB0LD_1RB0RA   learnt, b1.1.3.f, right
0LB---_1LC0RD_1RB0LD_1RB1LA   learnt, b1.1.3.f, right
1LB---_0RC0LD_1RB1RA_0LB0LC   learnt, b1.1.3.f, both
0LB---_1LC0RD_1LD0LD_1RB1LA   learnt, b10100.1.2.f, right
0LA1LB_1RC0LA_0LA0RD_1RB---   learnt (third candidate), plain, left
---1LB_1RC1LC_0LA1RD_1RB0RB   hand set (docket4x2/noclosed/), right
0LB---_1LC1LB_1RD1LA_1RB0RD   orbit set (docket4x2/noclosed/), right
```

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/garbage/`.

## Collatz watch

Nothing yet.

## Log

### 1. What `hE` asks for here, and the shape of a garbage level [hand]

An exempt rank (levels `R`) falls on every class transition outside the
closed set except those touching the exempt frontier `E`. An ordinary rank
is `[Phi, h, R]` (or `Phi` placed after some sweep levels) if:

- `Phi` is weak on every live transition (not rising, coefficientwise as
  `Rank.check` compares), and
- every cycle of `Phi`-weak class transitions avoids the transitions into
  and out of `E`.

Then `h(class)` = the most `E`-touching transitions on a `Phi`-weak path
from the class is a class-constant level (`d = 1`) that is weak on every
`Phi`-weak transition and strict on each `E`-touching one (the condensation
of the `Phi`-weak graph is a DAG). The SAT search's free `d = 1` levels and
an LP over the constant feature both find such an `h`, so the work is all
in `Phi`. (This is `4x2-bounce.md` §2 in other words.)

For a bouncer eating garbage, `Phi` is a garbage count: weak on every step,
strict where the bounce eats, and a bounce that returns to the frontier
without eating has to be impossible in the class graph. The garbage is what
lies beyond the processed region, and the side automata have to see where
that begins. On the bouncers here the processed region is a periodic
stretch (a factor of `u u u ...` for the bouncer's block `u`), with short
defects near the head (the hole a zigzag carries, the turn's wall), so the
reader is bdom's stretch automaton: the half-tape cut greedily, from its far
end, into stretches that are factors of `u^∞`, keeping the last `K`.

**Weighted stretch features** (scratch `gstretch.py`, to move to
`../docket4x2/` if it pays): per side `G` = support cells before the `K`
tracked stretches, and `m_i` = whole periods of tracked stretch `i` beyond
its exact class (`len_i = E + 1 + r_i + |u|·m_i`, `r_i` in the state; `m_i =
0` while the length is exact). These are canonical (no coordinate affine in
another on a side state), and "cells before the last `k` stretches", any
`k <= K`, is affine in them with the state's constants. The LP
(`lplevels.py`'s, restricted to additive levels `W[i][0]`, `W[0][j]`, one
side's feature at a time, which is all a count of garbage needs) picks per
class which count to use, so a class in a turn can count from a different
stretch than a class in a sweep. Pipeline: `utmost rank --sweep` over the
stretch automaton (`UTMOST_RANK_SIDES`, product with the closed set's
sides) for the partial levels, the projection from the product back to the
stretch states (BFS over pairs), then LP levels over `(G, m)`, then over
`ones, states`.

