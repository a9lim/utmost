# (4, 2): step potentials as a general tool (steppot lane, 2026-12-29)

Two lanes found by hand, on #12 `0LB---_1LC0RD_1LB0LA_1LC1RB` (`4x2-few.md`, lowcell lane) and
#24 `1LB---_0RC0LD_1RB0LA_0LC0RC` (`4x2-growing-tier.md` §6.2), a potential made of a binary
number on the tape and a state term at the head that falls by a fixed fraction of the head's
weight at every step. This lane turns that into a survey over the open holes and a Lean lemma.
Scripts in `../docket4x2/steppot/`; survey table `../data/4x2-steppot-survey.tsv`.

## Collatz watch

Nothing Collatz-like seen. The lane reads tables, not runs.

## 1. What a step potential is [hand]

Oriented to the left (side `L`), with base `b > 1`, tape weight `c` and state term `kappa`:

    Psi = c * sum_i f(i) b^-i + kappa(q) b^-p.

A step `(q, s) -> (w, d, q')` at `p` changes only cell `p` and the head, so

    Psi' - Psi = b^-p * (c (w - s) + kappa(q') b^-d - kappa(q)),

exactly, on every tape. If each of the machine's non-halting transitions has its bracket
`<= -eps`, `Psi` falls by `eps b^-p` at every step of every run, with no invariant. That is one
linear inequality per transition in the four `kappa`s: a 4-variable LP (with `c` fixed to
`+1`, `-1` or `0`, i.e. counting 1s, counting 0s, or no tape term). Side `R` is the mirror
(weights `b^i`), i.e. side `L` of the reflected table.

**What it gives.** While the head stays at cells `>= z`, the tape term over cells `>= z` is
between `0` and `c b^-z b/(b-1)` and the state term is at least `-K b^-z`, so the total of
`eps b^-p` over the steps is bounded by a constant times `b^-z`. The steps taken at cells
`<= z + L` each cost at least `eps b^-(z+L)`, so there are at most `C b^L` of them, `C`
depending only on the certificate. So a run that neither halts nor goes below `z` spends a
bounded time in every window `[z, z + L]`: it drifts right. With two-sided confinement this is a
length bound, `t <= C b^L` for a segment inside `[z, z + L]`. The bound does not depend on the
tape, only on the span `L`.

## 2. The survey [ran]

`steppot/survey.py` (55 s for all 64 holes): for each hole and side, the largest margin at
`b = 2` for `c = +1` and `c = -1`, exactly (vertex enumeration in `Fraction`s), `kappa` at the
optimum, which bases on a grid `1.125 .. 8` admit a potential (HiGHS), and the low-cell table
conditions `Cond`/`IsoCond` of `lean/Utmost/LowCell.lean` on that side.

- It reproduces both hand potentials: #12 side `L`, `c = +1` (best margin 1/9 at `b = 2`,
  `kappa = (-19, -10, -10, -4)/9`; the lowcell lane's `(1, 6/5, 5/4, 1/2)` with margin 1/20 is
  another point of the same polytope, sign flipped by convention), and #24 side `R`, `c = +1`
  (margin 4/27, `kappa = (20, -22, -13, 2)/27`; the lane's `(4/5, -9/10, -1/2, 0)` margin 1/10).
- **48 of the 64 holes have a step potential at `b = 2`, 58 at `b = 2` or `3`.** Larger bases
  add none (checked at 4, 8, 16, 64, 1000, 10^5), and none of the 64 has one with no tape term.
- **The six with none at any base:** T4 `---0LB_1RC0LD_1LA0RB_1RD0LC`, #16
  `0LA0LB_1RB0RC_0RD---_1LA1RA`, #31 `0LA0RB_1RA0LC_1LD---_1LB0LD`, T11
  `0LB---_0LC0RC_0RD1LA_1RB0RB`, T12/#67 `0LB---_0LC0RC_0RD1LA_1RB0RD`, T13
  `0LB---_0LC0RD_1LD1LB_1RB1LA`. By Farkas, no potential on side `L` means some nonnegative
  combination of transitions that returns to its states moves the head toward the heavy end
  without lowering the tape, which is what a left-moving translated cycler (on any tape, reachable
  or not) does; T11 and T12 are the long-glider machines.
- **Cross with the low-cell condition.** 30 holes satisfy `Cond` (13) or `CondR` (17), and
  **every one has a potential on the same side**. That is not luck; see §3.
- The 28 holes with a potential but no low-cell condition are where the potential is new
  information. Side `R` (heavy right): T1, T2, T10, #1, #17, #23, #27, #28, #30, #34, #49, #50,
  #57; side `L`: T5, T8, T14, T17, T27, #5, #20, #36, #43, #48, #55; both: T19, #13, #53, #62.
  The table has the sign, the margin and the bases for each.

## 3. The low-cell condition implies a step potential [hand, ran]

Let `E` be the states some move to the left enters. `Cond` says a state of `E` moves right only
on a non-blank, writing the blank. Take side `L`, `c = 1`, `b = 4`, `kappa = -alpha` on `E` and
`gamma` off it. The brackets are, by the three kinds of transition:

- a move left (into `E`): `(w - s) - 4 alpha - kappa(q) <= 1 - 3 alpha`;
- a move right from `E` (`s = 1 -> w = 0` by `Cond`): `-1 + kappa(q')/4 + alpha <= -1 + gamma/4 + alpha`;
- a move right from outside `E`: `(w - s) + kappa(q')/4 - gamma <= 1 - (3/4) gamma`.

`alpha = 2/5`, `gamma = 7/5` makes all three `<= -1/20`. Scaled by 20: tape weight 20 on every
non-blank, `kappa = -8` on `E`, `28` elsewhere, margin 1, for every table that satisfies `Cond`,
any number of states and symbols. At `b = 3` the same two-valued shape fails (the three
conditions need `2 <= (1 - eps)(b - 1)`), which is why some `Cond` holes show base `2.12` or
`2.25` and up on the grid. A random check: 300 random `(4, 2)` tables with `Cond` all have one
(288 at `b = 2`).

So under `Cond` a run that stays at cells `>= z` drifts right, and with `Cond` alone. This is
the same fact the lowcell lane used on #12 in its own coordinates: the head can only move right
from `E` by erasing a non-blank, so read from the left the tape plus head is a falling number.

## 4. The Lean lemma

(in progress)
