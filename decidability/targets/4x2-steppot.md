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

## 4. The Lean lemma [lean]

`lean/Utmost/StepPotential.lean`, imported by `Utmost.lean` (default build: 206 jobs, 61 s wall,
8.8 GB peak on the Mac from a fresh worktree). Every theorem on `[propext, Quot.sound]`.

- **Certificate.** `Cert m n`: base `b`, symbol weights `phi : Fin n → Nat`, state numbers
  `kappa : Fin m → Int`, bounds `phiMax`, `kMax`. `Valid C M` is `2 ≤ b`, the bounds, and for
  every entry `(q, s) → (w, d, q')` the integer bracket `b (phi w - phi s) + kappa q' - b kappa q
  ≤ -1` (move right) or `b (phi w - phi s) + b² kappa q' - b kappa q ≤ -1` (move left). That is
  `b` times the real bracket of §1 (whose `R` case has `kappa q' / b`), so integral. Decidable;
  `decide` checks a concrete table.
- **`low_le`.** If the run from `c` does not halt in its first `t` steps and stays at cells
  `≥ z` through time `t`, then `low M c z L t` (how many of the first `t` steps start at a cell
  `≤ z + L`) is at most `bound C L = (2 phiMax + 2 kMax) b^(L+1)`. Nothing about the tape: the
  bound depends on `L` alone.
- **`steps_le`, `exits`.** Confined to `[z, z + L]` for `t` steps, `t ≤ bound C L`. From a
  configuration in the window, some `i ≤ bound C L` has the run halting at `i` or outside the
  window at `i + 1` (a decidable search, so no choice).
- **`high_le`.** The mirror: with `Valid C M.reflect`, while the run stays at cells `≤ z`, at
  most `bound C L` steps start at cells `≥ z - L` (`high`, via `iter_reflect`).
- **`valid_of_cond`, `low_le_of_cond`, `high_le_of_condR`.** §3 in Lean: `condCert M` (base 4,
  `phi` 20 on non-blanks, `kappa` -8 on `Entered` states, 28 else) is valid for every table with
  `LowCell.Cond`, any `m`, `n`; so under `Cond` the bound is `96 · 4^(L+1)`, under `CondR` the
  mirror.
- **Worked examples** (`StepPotential.Examples`): #12 with the lowcell lane's `kappa` scaled by
  20 (`cert12`, `valid12`, `low12`: `90 · 2^(L+1)`, plus `cond12`), and #24 with the growing-tier
  lane's `kappa` scaled by 10 on `m24.reflect` (`cert24`, `valid24`, `high24`: `38 · 2^(L+1)`,
  plus `condR24`).

How the proof goes: for a segment of length `t` from `c`, take `N = (c.p - z) + t + L + 1`, so
the head stays in `[z, z + N - 1]`; `val C z N` is `Σ_{j ≤ N} phi (f (z + j)) b^(N - j) +
kappa q · b^(N - (p - z))`, an integer (`tapeVal` by Horner). A step at `z + j` changes the tape
term by `(phi w - phi s) b^(N - j)` (`tapeVal_update`) and the whole by `b^(N - j - 1)` times the
bracket (`step_le`), so by at least `b^(N - j - 1)`, which is at least `Y = b^(N - L - 1)` when
`j ≤ L`. Summed: `val (end) + Y · low ≤ val (start)`; the tape term is in `[0, 2 phiMax b^N)`
(`tapeVal_add_le`), the head term in `[-kMax b^N, kMax b^N]`, and `b^N = b^(L+1) · Y`, so
`low ≤ (2 phiMax + 2 kMax) b^(L+1)`.

Lean notes for whoever extends it: core Lean has no `ring`, and `omega` treats a product of
two variables as an atom without commuting it, so identities go through
`simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
Int.mul_left_comm]` first (all three AC lemmas, or the atoms don't match) and then `omega`.
And `split <;> omega` on a goal `A ∧ B` whose two sides share an `if` brought in
`Classical.choice` (a single `if` didn't); `by_cases` on the decidable condition with
`if_pos`/`if_neg` didn't.

## 5. Certificates for the open holes [lean]

`steppot/emit.py MACHINE` prints the table, a `Cert` from the exact LP optimum scaled to
integers, and `theorem valid : StepPotential.Valid cert machine` (or `machine.reflect` for side
`R`) by `decide`, choosing the smallest base in 2, 3, 4 that works. `emit.py --all-holes` emits
all of them: 58 certificates, one per hole that has a potential, and the whole file checks in
under a second (`lake env lean`; scratch, not committed: regenerate it). `steppot/simcheck.py`
runs the 56 rows with a margin at `b = 2` on random tapes (131,600 steps) and checks the
potential computed from the tape falls by `eps b^-p` each step, which guards the survey's side and
sign conventions independently of the bracket algebra.

A `utmost steppot` command in the crate isn't worth having on this evidence: the LP has four
unknowns, the Python takes seconds, and the crate has no LP. `emit.py` covers what it would do.

## 6. What it gives the open holes, and what it doesn't [hand]

A step potential turns "every run settles" into "every run settles, or leaves through the light
end of every window it is confined in" (drifts). It does not by itself settle a run: drifting
toward the light end, the head lives on blanks beyond the old tape and can do anything there.
It is useful where a second argument says the run keeps coming back to the heavy end, as on #9
(few3: every excursion returns to a fixed cell, so the number of excursions is bounded) and #11
(few5: every pass reaches a fixed cell `P`).

- For the 30 `Cond` holes the potential is a consequence of `Cond` (§3), so it adds nothing to
  what `LowCell` already knows about them except the explicit drift bound, which is what a
  constructive proof needs: under `Cond` a run that neither halts nor goes below `z` takes at
  most `96 · 4^(L+1)` steps in `[z, z + L]` (`low_le_of_cond`). Going below every non-blank in
  a state entered by a left move, a `Cond` run reads blanks and moves left (or halts) for ever,
  so every non-halting run of a `Cond` machine either runs off left over blanks or stays at
  cells `≥ z` (the tape's left end minus one) and drifts right.
- For the 28 holes with a potential and no `Cond` on that side (§2), the drift is new
  information; it is in the same shape as #9's and #11's, so a hand argument that passes come
  back to a fixed cell finishes them the way #9 was finished, with `low_le` supplying the bound.
- The six with none (T4, #16, #31, T11, T12, T13) have, by Farkas, a nonnegative combination of
  transitions that cycles its states while moving toward the heavy end at no cost, on both
  sides.

**Crossed with the frontier [ran].** For the 47 open holes in `../data/4x2-narrow-exempt.tsv`,
the side of the narrowest exemption (a pattern ending `[0]` is a right frontier, one starting
`[0]` a left frontier) against the potential's heavy side:

- **Heavy side opposite the frontier, the #9 shape (37):** #1, #7, #8, #10, #11, #12, #13, #14,
  #15, #17, #18, #19, #20, #21, #22, #23, #24, #25, #26, #28, #29, #30, #33, #34, #36, #38, #40,
  #42, #44, #50, #53, #54, #55, #56, #62, #63, #65 (#15, #17, #20, #23, #28, #30, #34, #36, #50
  have exemptions on both sides, so one of their two frontiers is on the heavy side). Here
  drifting means escaping toward the frontier, and `hE` follows once every pass between two
  frontier visits reaches a fixed window `[z, z + L]` at the heavy end while the run stays on
  the heavy end's far side of `z`: each such pass spends a step in the window, so there are at
  most `bound C L` of them (`low_le`). For the `Cond` ones among them (#7, #8, #12, #14, #22,
  #25, #26, #44, #63, #65 on the left; #10, #11, #15, #18, #19, #21, #24, #29, #33, #38, #40, #42,
  #54, #56 on the right) the heavy end's far side is fixed by `Cond` itself, as in §6's first
  bullet.
- **Potential only on the frontier's side, the #5 shape (6):** #5, #27, #43, #48, #49, #57.
  Heavy toward a frontier that moves, nothing bounds it below; few3 found this dead for #5.
- **None:** #16, #31, #67; #66's exemption is not at an end of the tape.

## 7. Passes that come back: the heavy-end route to `hE` (steppot2 lane, 2026-12-29)

Scripts in `../docket4x2/steppot2/`. The lane's question: on the holes whose step potential is
heavy at the end opposite their frontier, does every pass between frontier visits come back to
a fixed cell, and can that be proved by a mechanical check rather than by hand per machine?

### 7.1 The probe [ran]

`steppot2/ret.py MACHINE SIDE PATTERN...` (reflects the machine for a left frontier, so the
report is always a right frontier with the potential heavy left) runs 200 random exempt starts
of 16, 32 and 48 free cells to a halt, evtc's closed set or 20,000 steps, and measures each
pass (visit to next visit): its lowest cell against the left end of the support when it began
(`gapL`), against the start cell (`gapP`), and how many passes stay right of the start cell
(`ret0`); `below` is how far the run goes left of the starting tape. 36 (machine, side) pairs
(the open #9-shape holes, minus #12 and #24, which other lanes hold), 10 s in all.

- **On #9 itself** `gapL` grows with the word (13, 29, 45) and `ret0 = 0`: passes do not go
  back to the left end of the tape, they go back to the start cell. That is #9's proof: the
  excursions into the counter right of cell 0 return to cell `-1`, and the potential lives on
  the cells left of the start.
- **`ret0 = 0` at every length, `gapP < 0` (every pass returns to or past the start cell):**
  #1, #7, #8, #10, #11, #13, #14, #15 (both frontiers), #17, #18, #19, #20, #21, #22, #23,
  #25, #28, #30, #33, #34, #36, #44 (22 holes). `gapP` is `-1` to `-11`: passes come back a
  few cells into the old tape. `below` is at most 4 cells (8 on #36, once).
- **Passes that stay right of the start:** #26, #29, #40, #42, #62, #63 (a few percent of
  passes, `gapP` 3 to 37) and the long-tier counters/bouncers #38, #53, #54, #55, #56, #65
  (most passes; these run to 20,000 steps with hundreds of visits).
- #50's left exemption `A:[0]0^23.*` halts in 5 steps (a start exemption, not a place runs
  visit); its other frontier is on the heavy side.

### 7.2 What the potential needs is weaker than "passes return" [hand]

With a potential heavy left, valid for `M`, and a run from a frontier configuration at cell
`P` that stays at cells `≥ z`, at most `bound C (P - z)` steps start at cells `≤ P`
(`StepPotential.low_le`). So the run settles as soon as every *excursion* (a maximal stretch
with the head right of `P`) is finite: it comes back to `≤ P` or settles. Each return costs a
step at `≤ P`, so after `bound + 1` of them the run has settled. Frontier visits do not enter
at all; the exempt rank is not needed for this configuration either. Per machine, what is left:

1. **Confinement** (`z`): the run does not go further left than a fixed cell without
   settling. Under `LowCell.Cond` (left version) this is free: a state entered by a left move
   moves right only on a non-blank, so past the left end of the support the head walks left on
   blanks for ever or halts (the evtc set holds the walk).
2. **Excursions return**: from the head at `P + 1`, just stepped right from `P`, the run gets
   back to `≤ P` or settles. The region right of `P` was blank at the start and every symbol
   in it was written by earlier excursions, so this is a property of the words the machine
   writes there, entered from the left in a state that some right move enters.
