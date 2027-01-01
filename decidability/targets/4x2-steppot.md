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

### 7.3 The region right of `P`: small in runs, not small on its own [ran, dead]

Tools in `../docket4x2/steppot2/`: `exc.py` lists the excursions of real runs (entry state,
region word before and after), `region.py` closes the region under excursions entered in every
state some right move enters (any old tape may feed any of them), `advx.py` asks whether every
excursion from every word of that closure, up to a length, comes back. `SIDE L` reflects first.

- **In runs the region stays tiny** (`exc.py`, 1,000 runs at 16, 64 and 128 cells after the
  frontier context): distinct entry words #20 2 (every excursion one step), #7 2–4 (≤ 3 steps),
  #30 2–3, #13 4–6, #8 3–5, #14 4–6, #10 6–7, #36 6, #22 6–8, #11 7–17. The frontier stays
  within a few cells of where the run first met it.
- **Alone it is not** (`region.py`): the closure under every entry state is finite only on #1's
  frontier side (99 words, 23 cells) and #15's right side (the blank word). Everywhere else it
  passes 200 words, and with 1 to 6 cells of the old tape left of `P` added to the state
  (`regk.py`, scratch) on #20, #7, #8, #13, #22, #30 it still does. So what keeps the real
  region small is the order in which the old tape feeds entry states, not the region itself,
  and a certificate for (2) of §7.2 that treats the old tape as free cannot exist [dead].
- **Every excursion of the closure comes back, up to 16 cells** (`advx.py -maxlen 16`): no
  excursion runs off on 34 of the 36 (hole, side) pairs; #38 (142) and #65 (9) have ones that
  leave as translated cyclers. The closures are infinite (words dropped at 16 cells on all but
  #15's right side), and thin on #1 (86 words), #26 (100), #28 and #34 (60), #54 (36), #55
  (66), #56 (70), #62 (66), #63 (45). #63's words up to 20 cells all lie in `(1|011)*`.

### 7.4 The heavy side is free on 26 pairs [ran]

`../data/4x2-heavy-region.tsv`: the same closure on the *heavy* side (beyond the tape's heavy
end) is the blank word alone on 26 (hole, frontier) pairs, #7, #8, #10, #11, #13, #14, #15
(left frontier), #18, #19, #21, #22, #25, #26, #29, #33, #38, #40, #42, #44, #53, #54, #55, #56,
#62, #63, #65: a run that steps off its heavy end never comes back. It halts within 1 to 4
cells or is one of the closed set's walkers (`B:[0].*` on #7, `A:[0].*` on #14, #22, #44, a
`B`/`C` or `C`/`D` pair on the CondR holes). 22 of them have the low-cell condition toward that side, where
this is forced; #13, #53, #55, #62 have it without. The heavy side is open (more than 2,000
words) on #1, #15 (right frontier), #17, #20, #23, #28, #30, #34, #36, #50.

So on those 26 pairs (1) of §7.2 is mechanical, and `hE` is (2) alone.

### 7.5 In Lean: `Utmost/HeavyReturn.lean` [lean]

Default build (imported by `Utmost.lean`; 207 jobs, 60 s wall on the M5 Max), axioms
`[propext, Quot.sound]` for every theorem.

- `stops_of_count`: the counting argument by itself, constructive. `D i` "done by time `i`"
  (decidable), `G i` "time `i` counts"; if at most `B` times count while the run is not done,
  and after every uncounted time a counted one or the end comes, the run is done.
- `stops_left`, `stops_right` (on `PConf`): a certificate valid for `M` (or `M.reflect`), the
  run at cells `≥ z` (or `≤ z`) until done, and every time right of `P` (left of `P`)
  followed by one at `≤ P` (`≥ P`) or the end: done. `bound C (P - z)` steps at the most at
  `≤ P`, so the returns cannot go on.
- `reaches_left`, `reaches_right`: the same for the zipper run with "done" the decider's
  `Rank.settled A`, which is the form of `hE`; `reaches_left_of_cond`, `reaches_right_of_condR`
  take the low-cell certificate.
- `reaches_left_walk`, `reaches_right_walk`: (1) replaced by `hwalk`, "every state a move toward
  the heavy side enters, on a blank with nothing beyond, reaches the stopping set", with `z`
  the tape's own end. The first time a run leaves its tape's end it is exactly such a walker
  (for every table: the cell it lands on and everything beyond are untouched blanks), and
  `Rank.reaches_settled_congr` moves the walker's settling onto the real tape. What remains is
  `hret`, positions only: until the run settles or leaves its tape, whenever the head is right
  of `P` it is at `≤ P` again later.

**#7 as the worked case** (`lean/Decidability/M4N2/Heavy/H7.lean`, root `lean/HeavyBatch.lean`,
`lean_lib HeavyBatch`, 20 jobs, about a second): the extend
lane's `FrontierSettles` (`Extend/Kind2.lean`) follows from `Returns L k`, "some `P` such that
every excursion right of `P` from `C:[L][0]0^k` comes back", by `reaches_left_walk` with the
low-cell certificate (`cond : LowCell.Cond machine := by decide`) and `walkers` (A on a blank
halts, C writes a 1 and halts in A, B is the closed `B:[0].*`; `rfl` and one `decide +kernel`
over the five right classes). `decided_of_returns` decides #7 from `∀ L k, Returns L k`, which
is open. Axioms `[propext, Quot.sound]`. Every pair of §7.4 takes the same few lines once its
exempt rank is emitted, as Kind2's is (an LP certificate from `steppot/emit.py` in place of
the low-cell one on #13, #53, #55, #62).

### 7.6 What is left [open]

(2) for any one machine, on every word the run writes. The probes (§7.1, §7.3) say it holds on
the 22 holes whose passes all come back past `P`, but no region-only argument gives it (§7.3),
so a proof has to carry what the old tape feeds the region, as #9's counter invariant did for
#9 and as #15's three-round hand proof would (`4x2-few2.md` §14). On the fuelled `3/2` machines
of `4x2-open.md` §4–5 (#7, #8, #10, #13, #14, #15, #23, #26, #28, #36) the region right of
`P` is the multiplier's working space and the heavy side the fuel, so (2) is "a multiplication
round ends", which `4x2-open.md` derives by hand for one configuration family per machine and
not for every word a run writes. Candidates with the smallest closures: #63, #54, #26, #62
(heavy side free, frontier closures under 100 words at 16 cells), and #13 (heavy side halts
within 4 cells, 206 words). The long-tier holes, where most passes stay right of `P` (#38,
#53–#56, #65), would need (2) for some `P` far behind the frontier, if at all. Nothing
Collatz-like beyond the fuelled `3/2` rules already in `4x2-open.md`.

### 7.7 #63: the original region lemma [ran, Lean, decided separately in §15]

#63 `1LA1LB_0LC---_1LA0RD_0RC1RC` (long tier, `C:.*[0]` frontier). Unlike the other holes
of §7.3 its region right of `P` has a regular invariant that does not care what feeds it:

- **The lemma [ran].** Over every word `w` of `(1|011)*` up to 18 cells, an excursion entered at
  cell 1 in `C` or in `D` (the only states a right move enters) always comes back to cell 0, never
  halts, and leaves a word of `(1|011)*`: all 3,744 cases. The blank word is in the language, so
  by induction over excursions the region right of the tape's right end `P` always holds a word
  of `(1|011)*` and every excursion returns, from every configuration whatever its tape: `hret`
  with `P` the tape's end.
- **The excursion in macro steps [hand].** `D` steps right keeping its cell, so the excursion
  is a cursor `C` at `x`: on a 1, erase it and hop to `x + 2`; on a 0, write 1 and let `A` turn
  the 0s left of `x` into 1s up to the first 1, at `k`; then `B` at `k - 1` halts on a 1 and on a
  0 sends `C` to `k - 2`. It exits at cell 0 in `A` (no 1 left of `x`), `B` (`k = 1`) or `C`
  (`k = 2`). The hops read every other cell, so parity and the `011` blocks interact: `C` on
  `1^a` exits with `111`, `011`, `011 1 1`, `111 011`, `1^6 011`, `011 1 1 011`, … for
  `a = 1 … 6`. A proof by hand needs the invariant inside an excursion; not done.
- **Everything else is in Lean** (`lean/Decidability/M4N2/Heavy/H63.lean`, in `HeavyBatch`):
  the closed set from `utmost closed` (6 × 5 classes, holding `A:[0].*`), `LowCell.Cond`, the
  walkers (`A` is closed on a blank with nothing to its left, `B` gets there in two steps and
  `C` in one), and `decided_of_returns : (∀ q t, Returns q t) → MachineDecidedBy machine …`
  through `machineDecidedBy_of_reaches`, no rank at all; `code_eq : machine.code =
  3938729981`, `decided_code_of_returns` for `TM.ofCode 4 2 3938729981`. Axioms `[propext,
  Quot.sound]`; `lake build HeavyBatch` 23 jobs. `Returns q t` is `hret` of
  `reaches_left_walk` for `(q, t)`, head on cell 0, `P` the right end.
- **Simulation agrees [ran]:** 12,000 random configurations (random state, head and tape of 8 to
  64 cells, up to 2·10^6 steps) all halt (7,616) or reach `A:[0].*` (4,384), the slowest at
  35,091 steps (64 cells).

What turns this into a closed hole: the lemma for every word (the induction), then a zipper or
`PConf` bridge from "every excursion from a `(1|011)*` region returns with one" to `Returns`
(the region is frozen while the head is at `≤ P`, `LowCell.frame_from`; an excursion begins
with a right move from `P` and ends at the first return, so by strong induction on time the
region at each return is in the language). The bridge is bookkeeping; the lemma is the content.

### 7.8 The same shape on 20 holes: a wall lemma with a 3-factor invariant [ran, open]

`../docket4x2/steppot2/kinv.py MACHINE SIDE -k K -test 16`: take the frontier-side closure of
§7.3 to 16 cells, read off its padded `K`-factors, and check the `K`-testable language they
define on every one of its words up to 16 cells, every entry state: each excursion has to come
back with a word of the language, halt, or enter a free-ended pattern of the closed set (runs
to 200,000 steps or 76 cells). Columns `kinv_*` of `../data/4x2-heavy-region.tsv`. On 20 of
the 26 pairs whose heavy side is free (§7.4) a 3-factor language passes (#26 needs 4); 20 s
for all at 12 cells, 74 s at 16. The languages, by forbidden factor (`^` the start):

| invariant | holes (frontier side) |
|---|---|
| every word | #8 (R), #11 (L), #14 (R), #40 (L), #44 (R) |
| no `000` | #7 (R), #10 (L), #22 (R), #25 (R); #26 (R) with a 4-factor refinement |
| no `00` (isolated 0s) | #18, #19, #21, #29, #33, #42 (L), #62 (R) |
| no `00`, no `01` at the end | #13 (R) |
| no `00`, no `010` | #15 (L) |
| no `00`, no `010`, no `01` at the end: `(1\|011)*` | #63 (R) |

They fail (excursions that run off past 60 cells, perhaps long ones that come back later) on
#38, #53, #54, #55, #56, #65, the long tier.

Random configurations agree (150 per hole, random state, head and tape of 8 to 24 cells, up to
300,000 steps): on all 20 every run halts or enters evtc's closed set, the slowest after 2,650
steps (#62). That is what "no rank needed" predicts, though random short tapes are the easy
part.

**What it means.** For each of the 20, take any configuration, `P` the tape's end on the
frontier side: the region beyond `P` starts blank, which is in the language, and changes only by
excursions; if the *wall lemma* holds, "from a word of the language beyond a wall, entered in
any state a move toward it enters, the machine comes back to the wall with a word of the
language, or halts, or enters the closed set", then every excursion returns, `hret` holds, and
`reaches_left_walk` (or `reaches_right_walk`) settles the run with the heavy side's walkers
(§7.4). So all 20 would be decided by simulation until halt or the closed set, with **no rank**,
as #63 is in `Heavy/H63.lean`. On the "every word" five the lemma has no invariant at all, and it
says only that an excursion cannot drift away from the wall for ever outside the closed set:
inside an excursion the potential again caps the steps near the wall, so the one way to fail is
to run off toward the frontier side.

**What is open.** The wall lemma for every length, for any one of them; it is a one-sided
statement with a fixed regular invariant, which makes it a smaller target than `hE` (a
structural induction over the word, as #9's counter lemma `inc` is), and the bridge from it to
`Returns` (§7.7). Crossing counts inside excursions grow with the word on #8, #11, #13, #14,
#44, #62, #63 (up to 14 to 256 at 14 cells), so Hennie-style bounded-crossing arguments do not
apply; on #26 they stay at 7 (8 to 14 cells), the one place a finite crossing-sequence check
might prove the lemma.

## 8. Wall lemmas (wall lane, 2026-12-29)

Tools in `../docket4x2/wall/` (Python over the steppot2 helpers; `list20.txt` is the 20 holes of
§7.8 with their frontier sides). `probe.py`, `trace.py`, `steps.py`, `turns.py`: excursions over
the kinv words; `clos.py`, `closgraph.py`, `closturns.py`, `subx.py`: the same over the closure
of the blank word (every word an excursion can leave, from blank, under every entry state);
`kturns.py`: k-testable languages of the closure with turn counts; `absint.py`, `congr.py`,
`bisim.py`: abstractions (dead, below).

### 8.1 No constant bound [ran]

- **Overshoot** (furthest cell minus the word's length) grows with the word on every one of the
  20, over the kinv words (n = 15: #13 2, #14 3, #10 5, #22 6) and over the closure words too
  (`clos.py -M 18`: #7 3, #8 6, #10 5, #14 4, #25 7, #29 12, #33 14, #40 24, #44 30; #63
  reaches 11 at 60 cells, `clos63`). Only #26 (5) and #13 (2) look bounded to 18 cells. So
  summaries with a constant overshoot `C` cannot close, and `absint.py` (least fixpoint of
  excursion summaries keyed by a k-cell context and a far type) diverges on #13 at K = 2..6:
  a far type lets the abstracted prefix act adversarially (as in few2b §13-14) [dead].
- **Exact behaviours look infinite-index**: depth-d bisimulation classes of #13's words grow
  with d (11 at d = 0, then 51 .. 786) [dead].
- **Turns per excursion** over the closure (`closturns.py`, to 16 cells): bounded only on #26
  (at most 4 to 26 cells, crossings at most 5); slow on #15 (6), #63 (17 to 19 at 26-30 cells);
  linear on #7, #8, #10, #11, #18, #21, #22, #33, #40, #42; 2^k on #44 (a binary counter).
- **Sub-excursions** (`subx.py`): within one excursion from cell `p`, the head goes on to
  `p + 1` at most twice on all 20 but #62 (three times), as the step potential allows. So every
  excursion is a recursion with at most two calls one cell further, and termination is a
  property of that recursion's arithmetic, not of a finite abstraction.

### 8.2 #63's recursion [hand]

`E_C`, `E_D` the excursion from cell `p` entered in `C`, `D`, results (exit state, new word
from `p`): `E_C(0u) = (A, 1u)`; `E_C(1u) = (A, 1u')` or `(C, 0u')` as `E_D(u) = (A, u')` or
`(B, u')`; `E_D(0u) = (A, 1·E_C(u))`; `E_D(1u) = (B, 1u')` if `E_C(u) = (A, u')`, else (u =
`11v`, `E_C(v) = (A, v')`) `E_D(111v) = (A, 11·c·E_D(E_C(v)))`. `E_C` never returns `B`, so no
excursion of #63 halts on any word; but `E_D(1^k)` grows the word by up to 10 cells at 15, and
no linear numeration makes `E_C`, `E_D` increments (exact rational check, all words and
`(1|011)*` words to 12-14 cells) [ran]. The composition `E_D(E_C(·))` at one level is what makes
it hard. Open.

### 8.3 #44 is a counter with multipliers, and every excursion comes back [hand, ran]

`0LA1LB_1LA0RC_0RD1RC_0RB---`, frontier right. Entered by a right move: `B`, `C`, `D`. With `f =
E_C`: `E_B(0u) = (A, 1u)`, `E_B(1u) = (A, c·u')` for `f(u) = (s, u')` (`c` = 1 iff `s = B`),
`E_D(0u) = (A, 0·E_B(u))`, `E_D(1u)` halts. And `f` reads tokens `1`, `Z = 000`, `O = 001`,
`H = 01`:
- `f(Zr) = (A, Or)`, `f(Hr)` halts, `f(Or) = (A, 00c·u')` for `f(r) = (s, u')`;
- `f(1^k r)`, `r` starting with 0: `(A or B as k is even or odd, 1^k r_N)` with `N = 2^⌊k/2⌋`
  and `r_N` the `N`-th word of `r`'s orbit under `f` (induction on k: `f(1u)` calls `f(u)`, and
  calls `f` once more on its result when it returned `B`).

So a word is a mixed-radix counter: level `i` is a digit `Z`/`O` followed by `1^{k_i}`; a step at
a level `O` carries `2^⌊k_i/2⌋` steps into the next level (and the digit stays `O` when `k_i` is
odd), the blank tail is a plain binary counter, and an `H` halts when a carry reaches it.
Termination for every word: by induction on the word's length, the orbit of a shorter tail
being good for every number of steps, and on the blank tail by induction on the number of
steps (`N` steps carry `⌊N/2⌋`). Checked against the TM on every word to 14 cells and 3,000
random words to 40 (`f`'s law and termination) [ran]. Collatz-like it is not: it is a counter.
Lean in §8.4.

### 8.4 #44 decided in Lean [lean]

`lean/Decidability/M4N2/Heavy/H44.lean` (in `HeavyBatch`; the batch builds in seconds, H44 itself
under a second of elaboration), `H44.decided : MachineDecidedBy (TM.ofCode 4 2 665121464)
decider`, `code_eq` 665,121,464 as in `4x2-holes.tsv`, axioms `[propext, Quot.sound]`; row in
`../data/4x2-heavy-proved.tsv`. The decider simulates until a halt or the closed set, which is
the walker alone (`A` on a blank, blank left half: a hand-made `Mitm.ofTables 4 2 2 1`; `utmost
closed` returns an empty set for #44). No rank.

- `Heavy/Wall.lean`, machine-independent: `RP` / `HP` (reach with positions, through
  `PConf.iter` of zippers; single steps `RP.stepL`, `RP.stepR`, `HP.of_halt`, `RP.trans`), and
  `hret_of_exc`: if from every state a right move enters (`EnteredR`), on any zipper, the run
  reaches a halting instruction or a cell left of its start, then `hret` of
  `reaches_left_walk` holds for any `p ≤ P` (last time at `≤ P` before `i`, the step after it
  moved right, the run from there comes back). So for holes whose excursions come back on
  every word, the wall lemma is all there is; for holes with a region language it needs the
  invariant threaded in (heavy5's `Utmost/WallReturn.lean` took a list beyond the wall; removed on 2026-12-31).
- `H44`: `Ret X u s u'` (`X` on `u`'s first cell, any left half `l`, comes back to `p - 1` in
  `s` with `u'`), `Hlt X u`; composition lemmas `ret_L`, `ret_RL`, `ret_RRL`, `hlt_*`; the
  tokens `tokH`, `tokZ`, `tokO`; `Adv N r o` (N excursions in `C`, or a halt among them) with
  `adv_split`; `ones_law` (`C` on `1^k r` is `Nk k` excursions of `r`); `orbit_token`,
  `orbit_bin`, `orbit_blank`, `orbit` (strong induction on the word's length, and on the step
  count for the blank word); `out_B`, `out_C`, `out_D`, `exc`; then `returns`, `reaches`
  (`reaches_left_walk` with `LowCell.Cond`), `decided`.

Of the other 19 shape holes, the "every word" ones (#8, #11, #14, #40) have no constant depth
either (overshoot over all words 4 → 5, 2 → 3, ... from 11 to 15 cells), so their wall lemmas
need the same kind of arithmetic reading as #44's.

### 8.5 Which other holes might go the way of #44 [ran, hand]

**Excursions on every word, not just the region's** (TM, all words to 10 cells, every entry
state, 20,000 steps or 60 cells past the word): only come back or halt on #18, #19, #21, #29,
#33, #40, #42, #44, #62, #63 (#62 and #63 never halt); the other ten have runaway excursions
(gliders, which need the closed set inside the wall lemma) on some words: #7 964 of 4,094, #8 494,
#10 757, #11 85, #13 153, #14 260, #15 67, #22 505, #25 644, #26 128. On the ten, `Heavy/Wall.lean`
applies as it stands once "every excursion halts or comes back" is proved; #21 and #29 have
constant depth (heavy4), so a danger-machine closed set may do it mechanically.

- **#40** (`1RB---_0RC1RC_1LD0RA_0LC0LD` reflected): from blank under one entry state the orbit is
  unary, `(0001)^k`, `01(0001)^k`, `1(0001)^k`. The right sweep eats triples `0x1 → 1x0`
  (`A` on a 1 halts), turns on `0x0`, and the left sweep's right turns realign the triples by
  two cells, so tokens shift. Recursion: `E_A(1u)` halts, `E_A(0u) = Q1(E_B(u))`, `E_B(xu) =
  Qx(E_C(u))`, `E_C(0u) = (D, 1u)`, `E_C(1u) = Q0(E_A(u))`, with `Q0` flipping the flag (`C`
  writes 1, `D` 0) and `Q1(C, v) = Q0(E_A(v))`, `Q1(D, v) = (D, 0v)`: the nesting is `E_A(0u)`
  through `E_B` back into `E_A` on its result, as #44's `f(1u)`. Not read further.
- **#18, #19, #33** share the orbit from blank (`1, 01, 11, 101, 011, 111, 0101, ...`: Fibonacci
  counts per length, the no-`00` words). On #18, in blocks `a = 1`, `b = 01`: `E_B` is a single
  sweep (`E_B(bv) = (C, aav)`, `E_B(av)` flips the flag of `E_B(v)` and writes it), `E_A(bv)`
  halts, `E_A(av) = A1(E_B(v))`, `E_D(av) = A1(E_D(v))`, `E_D(bv) = A1(A1(E_B(v)))`, `E_D(ε)`
  halts, with `A1(B, w) = A0(E_B(w))`, `A1(C, w) = A0(E_D(w))`. On no-`00` words the results stay
  no-`00` and grow by at most 1 (`B`) or 2 (`A`, `D`) cells (to 14 cells); on other words they
  can grow more. A length measure almost works; the nested `E_D` call can see one cell more than
  its caller. Those three need the region invariant, so they would go through heavy5's
  `Utmost/WallReturn.lean` rather than `Wall.lean` (that module was removed on 2026-12-31 with no
  user left; git history has it).
- **#63** (§8.2): never halts in an excursion on any word to 16 cells, so it needs no language
  either, but its `E_D(111v) = 11·c·E_D(E_C(v))` composition grows words by up to 10 cells at
  15; open.

## 9. The isolated-0s group: wall lemmas for #18, #19, #21, #29, #33, #42 (heavy4 lane, 2026-12-29)

The group of §7.8 whose frontier-side invariant is "no `00`": #18, #19, #21, #29, #33, #42 (left
frontier, heavy right, `LowCell.CondR`) and #62 (right frontier; left to heavy3 for now). Tools in
`../docket4x2/heavy4/`; all of them take `MACHINE SIDE` as `kinv.py` does (`L` reflects, so the
region is right of the wall at cell 0 and an excursion starts at cell 1).

### 9.1 What the excursions look like [ran]

- `kinv.py -k 3 -test 12 -grow 12` on the six: every excursion from every no-`00` word up to 12
  cells exits or halts; none ends in the closed set. #62 likewise (`R`).
- **No invariant is needed for termination.** `allw.py` (every word up to 12 cells, `00`s
  allowed), `randw.py` (3,000 random words up to 200 cells, densities 1/2 and 0.85) and
  `anyconf.py` (20,000 random configurations: any state, any head cell, any contents up to 120
  cells) on all six: every run halts or reaches the wall. The slowest took 1,931 to 5,439 steps.
  So the claim to prove can be the uniform one: **the machine with a wall on its heavy side
  halts or reaches the wall from every configuration**, i.e. every run of the hole halts or moves
  past every cell on its heavy side. With the heavy side's walkers settling (§7.4) that decides
  the hole by itself, without `hret`'s bookkeeping or the step potential.
- Crossing counts inside excursions grow with the word (`cross.py`: 13 to 71 at 14 cells), and
  so does the overshoot past the word's end (`span.py`: #18 2 → 6 over 0 → 16 cells, #33 and #42
  2 → 14 and 3 → 11), so neither a Hennie argument nor a constant fence applies.
- Steps per excursion (`probe.py -stats`): #18 linear (about 11 a cell, a unit that marches one
  cell toward the wall per 8 turns), #19, #21, #42 faster than linear, #33 fastest (819 steps at
  14 cells), #29 flat near 160 at 12 and 14 cells.
- All six also have a step potential on the *frontier* side (survey, `c = -1`: weights on the 0s),
  so a run that stays in a window settles from either end; what neither potential bounds is a
  run that keeps extending the frontier.

### 9.2 A rank for the wall machine [ran, dead so far]

The wall machine of #18 (`---1LB---_1RC0LB---_0RB0LD---_1LA1LD---`, symbol 2 the wall, reading it
halts), with the configurations that have no wall on the heavy side or one on the frontier side
exempt (`ABCD:.*[.](0|1)*`, `ABCD:.*2.*[.].*`): `utmost rank` finds no rank over its own closed
set, over windows of 1 to 3 cells per side (`wsides.py`, through `UTMOST_RANK_SIDES`), or over
run-length sides (`rsides.py`, runs by length exact to 2-3 then mod 2), with or without
`--sweep`; 50 to 470 class transitions left. Not pursued further: the measure has to be read
off the machine.

### 9.3 What the families and termination provers say [ran, dead]

- **Extent and ExtentLex** (`extcert.py -K7`, `lexcert.py … L K dfa2|dfa3 ones`, K 3, 5, 7) on
  #18, #21, #29: extent fails V' on "a sub-visit after unbounded growth on a `+` word"; the
  second stratification fails on "the weight may rise on a cycle".
- **String rewriting.** The macro system of #18 (`heavy4/m18.srs`, 18 rules, `L` the hole that
  walks toward the wall, exact against the machine on all words to 13 cells, `srsrun.py`) and
  #29's pointer system (`heavy4/m29.srs`, 11 rules) have no matrix-interpretation certificate in
  `utmost srs`'s shapes (#18: 8 of 18 rules removed, a 10-rule core; #29: none removed). Those
  certificates prove termination on every string, which is more than an excursion needs.
- **Sub-excursions** (`subexc.py`, #18): after the first block (`1` or `01`) an excursion makes
  at most 4 sub-excursions into the rest, in finitely many patterns, but a later sub-excursion
  can run on a rest 1 to 2 cells longer (`growth.py`: the most a later entry's rest or the exit
  word grows over `|w|`, to 14 cells: #18 2/2, #19 1/2, #21 2/2, #29 7/7, #33 5/5, #42 6/8), so
  induction on length alone does not close. Heavy3's recursion for #18 (§8.5) is the sharper form.

### 9.4 The split: return = depth (safety) + the frontier potential (liveness) [ran, lean]

The frontier-side step potential (§9.1) caps the steps an excursion takes while it stays within
`z` cells (`HeavyReturn.stops_right`). So "every excursion halts or comes back" follows from
"every excursion keeps within some depth", a statement about where the head goes with no claim
that the run ends (`lean/Decidability/M4N2/Heavy/Depth.lean`, `exc_of_depth`, 10 lines; removed
on 2026-12-31 with the `Depth` routes below, once no constant depth held and scans closed #29). Since
heavy3's `Heavy/Wall.lean` takes excursions on *any* tape, a constant depth on every word is all a
hole needs.

**Depth on every word** (`heavy4/entryall.py`: every entry state, every word to 16 cells, `00`s
allowed; the most cells past the word's last 1, then the most steps):

| hole | 4 | 8 | 10 | 12 | 14 | 16 | random to 300 cells (`entryrand.py`, 3,000 words) |
|---|---|---|---|---|---|---|---|
| #21 | 3 | 4 | 4 | 4 | 4 | 4 (272 steps) | 4 (5,752 steps) |
| #29 | 3 | 7 | 12 | 12 | 12 | 12 (214 steps) | 12 (816 steps) |
| #18 | 4 | 4 | 5 | 5 | 6 | 6 | |
| #19 | 4 | 4 | 5 | 6 | 6 | 6 | |
| #33 | 3 | 4 | 5 | 8 | 13 | 14 | |
| #42 | 4 | 7 | 8 | 11 | 13 | 15 | |

#21 and #29 have a **constant** depth (flat from 6 and 10 cells on; #29's no-`00` words stay at 12
to 22 cells, `p29far.py`); the other four grow, #33 and #42 about linearly. From *any*
configuration (any state, any head cell, `overall.py`) the depth grows on all six (#21: 5 at 3 to
8 cells, 6 at 9 to 12), so the constant bound is a property of excursions entered from the wall.

**In Lean** (`HeavyBatch`, built, axioms `[propext, Quot.sound]`; this route was removed on
2026-12-31, and `Heavy/H21.lean`, `Heavy/H29.lean` now hold only the tables and `code_eq`):
`Heavy/H21.lean` and `Heavy/H29.lean` decided the holes given `Depth` (`decided_of_depth : Depth → MachineDecidedBy
(TM.ofCode 4 2 69977620) …`, and 69940772 for #29; `code_eq` by `decide +kernel` on the reflected
table turned back). Each works with the reflected table (frontier on the right), so H44's route
applies: `LowCell.Cond`, the walkers `B`/`C` writing leftward for ever as a two-class closed set,
`Wall.hret_of_exc`, then `machineDecidedBy_reflect`. `Depth` is: from every state a right move
enters, on any tape, until the run halts or steps left of its start, the head stays within 4
(#21) or 12 (#29) cells past the tape's right end. The frontier certificates are
`steppot/emit.py`'s side-`L`, sign-`-1` ones (#21 base 3, `κ = (-51, -99, 213, -115)`, tape
weight 208 on the 0s; #29 base 2, `κ = (-10, -10, -4, -10)`, weight 9).

### 9.5 Toward `Depth` [ran, open]

- **A local fence fails.** The frontier zone (the last 3 cells of the word and 5 past it) holds
  only 28 contents in every #21 excursion to 15 cells (`zone.py`; 27 ways of entering it,
  saturated from 13 cells). But under *arbitrary* returns from the left (any state a right move
  enters), the zone's contents grow without bound (`margin.py`, zones of 1 to 6 cells), and the
  state a visit from the zone comes back in is not a function of the zone and the exit state
  (`zoneret.py`: 12 of 22 keys have two or more). So the constant depth depends on what the
  region behind the zone can send, and needs the region's structure.
- **A closed set for a danger machine** would prove `Depth` mechanically: #21 with the word's 0s
  as a symbol `Z`, a true blank that halts ("danger"), a wall that hands over to an escape state
  (`---2RB2LE3LE_---2RD1LC3LE_---2LB1LB3LE_---1RB2RA3LE_0LE1LE2LE3LE`, reflected, symbol 2 `Z`,
  3 the wall, `E` the escape; 5 states, 4 symbols), and a Mitm set holding every start `B:W[x]w Z^K`. `utmost closed` takes 16
  table cells at most (`enumerate::MAX_CELLS`); raised locally to 32, window sides of depth 3 to 5
  need a derived side of more than 256 states, and the learned sides overrun other fixed arrays.
  The start family is infinite, so the search would also need a membership check over the
  words; neither exists yet.
- **#21 as a recursion** (exact on all 24,573 excursions to 12 cells; the docstring of
  `Heavy/H21.lean` has it): `E_A(0v)` halts, `E_A(1v) = σ E_B(v)`, `E_B(0v) = (C, 1v)`,
  `E_B(1v) = σ E_D(v)`, `E_D(0v) = σ E_A(v)`, `E_D(1v) = (B, 0v')` if `E_B(v) = (C, v')`, else
  `σ E_D(v')` with `(B, v') = E_B(v)`; `σ(s, w) = (s̄, 1w)`. Composed: `E_B(100v)` halts,
  `E_B(101v) = (s̄, 111w)` for `(s, w) = E_B(v)`, `E_B(11v) = (C, 10w)` if `E_B(v) = (C, w)` and
  `E_D(w)` behind `11` if `E_B(v) = (B, w)`; `E_D(00v)` halts, `E_D(01v) = E_B(v)` behind `11`. The
  nested call `E_D(1v) → E_D(v')` is the only one off the tail; `v'` against `1v` is longer by 1,
  equal or shorter, and neither lexicographic order nor a value in base ±2, ±3, ±φ or √2 falls
  on it (`heavy4/r21.py` checks the recursion, `r21m.py` and `r21v.py` the orders, to 14 and 10 cells). A counter reading as for #44 is the
  likely route; not found.
- **#29 in pairs** (`p29rot.py`): on `B` alone, pairing the cells from the pointer's parity, a pair
  `(x, y)` is the digit `x + 2y` and every step adds 1 to the pointer's digit, moving left on a
  new 1 or 3 and right on a new 2 (a rotor walk with cycle L, R, L, stop). So between the `111`
  steps (which zero three cells and shift the pairing by one) each pair boundary is crossed
  rightward at most once and the frontier moves at most one pair. Plain lexicographic order on
  the tape at successive `111` steps falls 2,619 times and rises 353 times in 3,000 random runs.
  The open part is the measure across the shifts.
- Nothing Collatz-like: every excursion probed ends, and the slow ones are counters.
## 10. The no-`000` group: #7, #10, #22, #25 and #15 (heavy5 lane, 2026-12-29)

The lane's piece: the wall lemma of §7.8 for the holes whose frontier-side invariant is "no
`000`" (#7, #10, #22, #25) and #15 (no `00`, no `010`). Probe scripts in
`../docket4x2/heavy5/` (`exc.py` one excursion, `exhL.py` every word of a K-testable
language, `brk.py` structured and random attempts to break the lemma, `cjump.py` an
excursion printed at the pivot state, `allw.py` every word, `grow3.py` long random words). All
in the frontier-right picture (`SIDE L` reflects), wall at cell 0, region from cell 1.

### 10.1 Probes [ran]

- **Excursions are short and local on random words.** Mean 7 to 30 steps at every length up to
  640 cells (`grow3.py`, words drawn from the language's blocks), most reading only a few cells
  next to the wall; #10's longest grow linearly (20,708 steps at 640 cells), the others stay
  under 600 steps.
- **Extensions inside one excursion grow, slowly.** Exhaustive over the language (`exhL.py`):
  the most fresh cells written past the word's end in one excursion is 3 on #7 (7 to 13
  cells), 4 on #10 at 13, 6 on #22 at 12 to 19 and 8 at 20 (`1^16 0111`), 7 on #25 at 13, and
  3 on #15 to 26 cells. Longest exits: #22 343 steps at 20 cells, #15 143 at 26.
- **Termination needs no invariant up to 10 cells.** From every word of up to 10 cells, not
  only the language's, and every entry state, each excursion exits, halts or enters evtc's
  closed set on all five (`allw.py`). The invariant is what keeps the region's words in a
  language a proof can describe, not what makes excursions end.
- **Attempts to break the lemma [ran, none found].** Periodic words built from up to three
  pieces of `1, 11, 111, 01, 011, 0111, 001, ..., 1100`, repeated up to 7 times (to about 80
  cells), and 8,000 random block words of 30 to 250 cells per machine: every excursion exits
  with a word of the language, halts, or runs off as a closed pattern (`brk.py`; the far runs
  re-checked against evtc's set out to 400 cells). #22 never halts inside the region.

### 10.2 The excursions read through one state [hand, checked by `cjump.py`]

Every step of these five belongs to a move of one pivot state, as for #7 in
`4x2-extend.md` §3. Head in brackets, tape order, frontier-right picture:

- **#7** `---0LB_1LB0LC_1LA0RD_1RD1RC` (pivot `C`): right jump `[1] 0^a 1 -> 0 1^a 1 [.]`
  (`D` runs off on blanks: the closed `D:.*[0]`), left jump `1 0^a 1 [0] -> [.] 0 1^a 0 1`,
  halt on `0 [0]`. **#25** `---0LB_0LC1LB_1LA0RD_1RD1RC` has the same right jump; its left jump
  is `0 1^a 1 [0] -> [.] 0 1^a 0 1` (`B` keeps 1s, stops on a 0), halt on `0 [0]`.
- **#22** `1LA0LB_0LC---_1LA0RD_0RD1RC` (pivot `C`): right jump `[1] 0^a 1 -> 0 0^a 1 [.]`
  (`D` keeps the 0s), left jump `0 1 0^a [0] -> [.] 0 0 1^a 1`, halt on `1 1 0^a [0]`.
  **#10** (reflected `0RA1RB_1LC0RA_1LB0LD_0LB---`, states renamed `A->D, B->C, C->A, D->B`)
  differs from #22 in one entry, `A0 = 1LC`: its left phase alternates `A`/`C` over 0s.
- **#15** (reflected `---0RB_0RC1RC_1LD0RA_1LC0LD`, pivot `C`): hop `[1] 1 z -> 0 0 z [.]`
  (halt on `[1] 0`), jump `0 1^a [0] -> [.] 1 0^a 1`. In two-stack form (half-tapes outward from
  `C`) the hops pop `1 z` from the right and push `z 0 0`, the jumps pop `1^a 0` from the left
  and push `1 0^a 1`. Entering at cell 1 in `A`, `B`, `C` is a hop that began at cell 0, -1,
  -2; exits are a jump whose `D` walks onto the wall (`D`) or whose `C` lands on it (`C`).
  Leftward from a turn the jumps read the hops' kept cells `z` as a two-state scan: in state 1,
  `z = 1` leaves the block `1 1 0` and stays, `z = 0` leaves `1 1 1` and goes to state 3; in
  state 3, `z = 0` leaves `1 1 1` and goes back to state 1, `z = 1` turns right and hops on, two
  cells out of the old alignment.

The walls make one difference from the frontier problems the extend and few2 lanes met: the
cells beyond the wall are never read during an excursion, so there is no junk. The old tape
enters only through the region word, which is in the language.

### 10.3 The bridge: `Utmost/WallReturn.lean` [lean]

Removed on 2026-12-31: its one user was §10.4's conditional route for #7, which §11 closed another
way. The description below is of the module as it was; git history before that date has it.

The bookkeeping of §7.7, done once for every hole of this shape (on main since 0e1bbc06, in the
default build). The lemma per excursion is stated on zippers, the way macro moves are proved:

- `WallR M A Lang`: from `q` (some move right enters it) on the first cell `h` of a region word
  `h :: r` with `Lang (h :: r)`, the wall cell `a` and everything beyond it `L` arbitrary, there
  is a `k` with the left half `X ++ a :: L` before `k`, and at `k` the run has settled (halted or
  in `A`, which covers the runaway walkers heavy3 found inside excursions) or is back on the wall,
  `⟨L, a, r'⟩` with `Lang r'`. `WallL` is the mirror.
- `reaches_left_wall hC hwf hwalk (h0 : Lang []) (hS : BlankStable Lang) hW : ∀ c, Reaches`, and
  `reaches_right_wall` from a certificate for `M.reflect`. `hret_left`/`hret_right` give the bare
  `hret` for any `P` at or past the head with blank cells beyond, for `Returns`-style
  hypotheses.
- Inside: positions follow the zipper (`track`: while the head stays at or right of the tape's
  left end its cell is that end plus the left half's length; `track_ne` from an excursion's
  start), `exc` reads one excursion, `inv` is the induction over time (the region is in `Lang` at
  every time the head is at `≤ P`), all `[propext, Quot.sound]`. With `Lang = fun _ => True` it
  contains heavy3's `Heavy/Wall.lean` `hret_of_exc` and adds the settled outcome.

### 10.4 #7 through the bridge [lean, open]

Removed on 2026-12-31 with §10.3 (`Wall`, `Wall000`, `certR`, `validR`, and `Returns` of §7);
`Heavy/H7.lean` now holds `hwf`, `walkB` and `code_eq` for §11's proof.

`Heavy/H7.lean` now also has `Wall := WallR machine machineClosed (fun _ => True)` and
`decided_of_wall : Wall → MachineDecidedBy machine …` (through `reaches_left_wall`, no rank, no
`FrontierSettles`), the same over no-`000` words (`No000`, `Wall000`, `decided_of_wall000`, the
likelier target after §10.5), `code_eq : machine.code = 62771087`, and the potential for the mirror image,
`certR` (base 3, weight 3 on a blank and 0 on a 1, `kappa = (5, 3, -1, -2)`, `validR` by
`decide`; `../docket4x2/heavy5/cert.py` solves the integer LP). `validR` with
`StepPotential.high_le` bounds the steps of an excursion confined to `[1, z]` by `bound certR z`,
so `Wall` is equivalent to a depth bound: an excursion that does not settle stays within a
bounded number of cells. `HeavyBatch` 24 jobs, `[propext, Quot.sound]`.

### 10.5 Depth per excursion, and which words occur [ran]

Depth is the furthest cell past the word's last 1 over the excursions that come back or halt
(`depth.py`; the ones that run off are checked against evtc's set and are all closed):

| hole | every word | language words |
|---|---|---|
| #7 | 2, flat from 8 to 18 cells; 3 on a 30-cell word with `000000` | 2, to 22 cells and on 15,000 random to 250 |
| #10 | 4 (13 to 15 cells; 8,000 random to 200) | 4, to 22 cells and on 8,000 random to 250 |
| #22 | 6 (12 to 15) | 8 at 20 (`1^k 0111`, `k` even, 16 to 38: 8) |
| #25 | 8 (13 to 15) | 7, 19 to 22 |
| #15 | 3 from 14 | 2 to 21, 3 at 22 |

(`depthL.py` draws random language words from their blocks.) So #7 and #10 look like constant
depth on their languages (not on every word: #7's `001001000000101001000100000111` from `D`
reaches 3), the case heavy4's split (liveness from
the frontier-side potential, safety from a depth bound) is made for, while #22, #25 and #15 grow
slowly, against heavy3's finding that the overshoot grows on all 20 (it counts the runaways). On
#7 the runaways are the `D` glider and the cycler `C:.*111[0]`: `1001001001` from `C` turns into
`111[0] <-> [1]00100` gliding right.

From the blank region, excursions with any entry state reach every no-`000` word on #7, #10 and
#22 (counts 1, 1, 2, 4, 7, 13, 24, …, tribonacci, `reach.py`), so their languages are as small as
they can be; on #25 (1, 1, 2, 4, 6, 8, 12, 21, 35, 53, …) and #15 (1, 1, 2, 3, 4, 6, 9, 13, 19, 28,
… = `a(n-1) + a(n-3)`, exactly its 3-factor language) fewer.

### 10.6 Dead ends [dead]

- **Walled ranks.** `utmost rank` on the machine with a third symbol, a wall that halts, and
  `--exempt 'ABCD:(0|1)*[.].*'`: NO RANK on all five (#7 13 levels, 132 s, 1.3 GB; #10 41
  levels, 115 s, 3.1 GB; #15 22 levels, 90 s; #22 2 levels; #25 none, 30 s).
- **A danger machine for #7** (heavy4's safety route): symbols `0 1 W X`, `X` three cells past
  the last 1, the wall and the real halt sent to a sink, `D` on `X` to the sink (the `D` glider),
  `C` on `X` to a three-state check of `111` on its left (the cycler) that halts otherwise. That is
  8 states by 4 symbols, 32 table cells; `utmost closed` takes at most 16
  (`MAX_CELLS`, `src/enumerate.rs`), and with only 4 states there is no sink that leaves the
  machine's own moves alone. Not tried; it needs the tool widened first.

### 10.7 What #7's wall lemma needs [hand, open]

Every excursion is a sequence of sweeps by two transducers (`4x2-extend.md` §1, §3). Rightward,
from `D`: `0 -> 1` stays `D`, a 1 is kept and passes to `C`, `C` zeroes a 1 and passes to `D`, and
`C` on a 0 turns. So it stops at the first 0 after an odd 1-run, and reaches the end in `C` (an
extension) only if every 1-run before the last is even. Leftward, from `C` on a 0: `C 0 -> A`
(writes 1), `A 1 -> B` (writes 0), `A 0` halts, `B 0 -> B` (writes 1), `B 1 -> C` (writes 0),
and `C` on a 1 turns. At the end, a right jump onto the last 1 with gap `a`:

- `a >= 2`: `0 1^a 1 [0]` is the cycler at once, in the closed set;
- `a = 1`: the left jump leaves the tail `1 0 0 1`, and the next jump onto its last 1 has gap 2;
- `a = 0`: it leaves `1^k 0 1`, `k >= 1`, and the next jump onto the end has gap 1, then
  `1 0 0 1`.

So two extensions are easy to get and a third needs a gap below 2 onto a tail that was
`1 0 0 1`, which means a sweep has rewritten the tail in between (a left sweep turning the `0 0`
into `1 1`, or a right sweep leaving `1 0 1`). The depth bound is the statement that this never
happens outside the closed set. A proof would be an invariant on the last four or five cells,
under the sweeps that cross them, plus `validR` for liveness. Not done.

## 11. #7 by a weighted scan on three letters [Lean, closed]

`---0LB_1LB0LC_1LA0RD_1RD1RC`, code 62771087, is decided for all
states and finite tapes by `Decidability.M4N2.Heavy.H7.decided`.
The rank in `Extend/Kind2.lean` leaves C on a blank with only blanks
to its right. This is a useful starting point for the proof, because
the word to the right starts empty. We can maintain a word over
`X = 1`, `Y = 01`, `Z = 001` throughout the scans. There is no bound
on excursions assumed here. In particular the depth-2 conjecture of
§10.7 fails on the word `0011110011011011110011011111` entered in D.

### 11.1 The recursive calls

Start D at the first bit of a word, with an arbitrary left half.
The scan can settle or reach A, B or C on the nearest cell to the left.
A halts on a zero, and every pending recursive call supplies such a
zero. A B return records the whole word. A C return starts with Y or Z,
and the two phases `cy`, `cz` record the word after that letter.
Define an auxiliary scan `V(w) = D(Z X w)`.

* D on the empty word glides. D on Z alone reaches the cycler. On X,
  XY or XZ the scan returns in B with Y, YX or YY respectively. On Y,
  YY or YZ it returns in C with Z, ZX or ZY. The two-letter cases here
  leave any remaining suffix alone.
* XX and YX first run D on the remaining word. For XX a B return
  becomes C and a C return becomes B, each with Y prepended. For YX
  a C return stays C with Z prepended. A B return with word `z`
  restarts D on `Y z`.
* ZX, ZY and ZZ run V on the remaining word and prepend zero, one or
  two copies of X to its B result. V itself first runs D on its input.
  A C return with `Y z` or `Z z` restarts V on `z` and prepends two
  or three copies of X to its B result. A B return with `z` restarts
  D on `Y z`, just as for YX.

`Heavy/H7/Rules.lean` gives the return rules, `Tape.lean` their
realization in individual steps. The cases ending in A or in the
closed set are handled in `Total.lean`.

### 11.2 Two termination arguments

The restart on `Y z` can increase the cost. Every B return from D
either starts with Y or has the form `X^n Y Z t`. This follows by
induction on the return rules, with the stronger second form for V.
In the first case YY returns immediately. In the second, for positive
`n`, YX calls D on `X^(n-1) Y Z t`. Pairs of X reduce this to YZ or
XYZ. Every B result along that chain starts with Y, so even a further
restart now has the immediate YY case. This proves `finishB` by
induction on the initial X run, independently of the cost.

For the other calls, `Cost.lean` gives a 23-state automaton reading
from the right, with a nonnegative integer weight per transition.
It was found by starting with the first four letters padded by Z,
merging states and solving linear inequalities for the weights and
the change in cost for each possible return. The Lean proof checks
the resulting numbers directly. A five-bit field for each phase and
pair of input and output states is either zero (this combination is
excluded) or a credit `c` giving

```
cost(output) + c ≤ cost(input) + 15.
```

`Bounds.lean` proves this invariant by induction on the return rules.
Both C phases have credit greater than 15, so V can restart on the
shortened return word. Removing any of XX, YX, ZX, ZY, ZZ also
strictly decreases cost. Strong induction first proves D total at
the current cost, then V total there. Finally `Decided.lean` processes
the arbitrary left half by induction, calling the scan at C on a 1
with a zero waiting on its left. This proves `FrontierSettles`.

Run `cd lean && lake build HeavyBatch ExtendBatch`. The decider and
its correctness theorem use only `propext` and `Quot.sound`.

## 12. #25 reduced to a three-visit map [Lean, open]

For `---0LB_0LC1LB_1LA0RD_1RD1RC` (code 53416735), the reduction
`Decidability.M4N2.Heavy.H25.decided_of_termination` in
`Heavy/H25/Decided.lean` applies to every initial state and finite tape.
It uses only the closed set `D:.*[0]`. The remaining hypothesis is
`Termination` in `Heavy/H25/Round.lean`. Run `lake build HeavyBatch`.

**Two left scans.** Write the word nearest first, including the cell
under the head. B starts in B on w, E in A on 1w. On reaching the first
unprocessed cell of the arbitrary right tape they return in D with left
word x (write d(x)) or in C with left word 1x (write c(x)). A scan can
also stop. Processing a waiting 1 on the right gives
`T d(x) = c(x)` and `T c(x) = d(01x)`. A stop propagates. The full
rules, with unlisted cases stopping, are

```
B(1w)   = T B(w)
B(01w)  = d(10w)
B(001w) = d(101x)     if E(w) = c(x)
        = T E(x)      if E(w) = d(x)
E(w)    = d(1x)       if B(w) = d(x)
        = T E(x)      if B(w) = c(x).
```

Counting the 1 stripped from c(x), B preserves length and E adds one.
Thus both scans terminate by induction on length, B first at each
length. `Scan.lean` proves this and `Tape.lean` realizes the rules
on the tape.

**Visits.** Let P(w) be x when B(0w) = d(x), and R(w) be x when
E(w) = d(x). A visit to C on blank with left word 1w and blank
right half starts E(w) with a 1 waiting on the right. A c return
leads to the D glider. A d return gives the next visit with payload
R(w). Every R output starts with 11, 101 or 01. From 01w the next
payload is 110w. From 11w the only possible successor is 101x,
where B(w) = d(x). Hence a continuing run reaches 101w. From there
three further visits are possible only along

```
101w → 01y → 110y → 101z,    y = R(P(w)),   z = P(y).
```

Each of the three calls increases length by one. It suffices to
prove well-foundedness of the relation taking w to z. This also
settles finite right halves by induction on the unprocessed cells.

**Checks.** With w = `01111011111010111011`, the raw run from
the visit with left word 1w has visits at steps 0, 7, 18, 139,
146, 289, 330, 337 and 348. Abstracting each B and E input and
return by its first 13 bits still leaves cycles. The example gives
a lower bound on visits, with no upper bound asserted.

## 13. #29 by counting adjacent 11s [Lean, decided]

`---0LB_1RC0LD_0RB1RB_1LB0LA`, code 69940772, is decided for all
starting states and finite tapes in `Heavy/H29/Decided.lean`. Work
on the original table. The proof does not need the earlier depth
hypothesis in `Heavy/H29.lean`. The bound of 12 cells past the end
of the word on the reflected table still fails at 22 cells.

**The right scan.** Start in B on 0w and write q(x) for a return to
the first unprocessed cell on the left in q, with right word 0x.
The other outcomes are halting and the B,C walk off the blank right
end. Write L = 0, K = 10, S = LL and let T cycle D → B → A → D.
With stops propagated and omitted cases stopping, the rules are

```
P(01w) = D(Kw)
P(11w) = B(Sw)
P(Kw)  = (Tq)(Sx)       if P(w) = q(x)
P(Sw)  = D(Kx)          if P(w) = D(x)
       = (T⁻¹q)(Ly)     if P(w) = B(x) and P(Lx) = q(y).
```

A return preserves length. Even the second call on Lx is shorter
than Sw. The number of adjacent 11s in x is at most that in w,
strictly less for 11w and 011w. Append one spare blank to both
words when recording a return which preserves the count. The only
base case needed there is now P(LKw) = D(KLw).

**Two output forms.** For returns preserving the count, the possible
state and word are contained in the following two families with
arbitrary v and nonnegative h, j, k.

```
T^h D    S^h K^(j+1) L v
T^h A    S^h L K^(3k+2) L K^j L v
```

To see the constraint in the second line, consider the nested call
on Lx after B. In the first family h = 3k+1, so that call gives
D(K^(3k+2) L K^j L v). Turning D back one step and prepending L
gives the second family with h = 0. In the second family a B has
h = 3m+2. Then Lx starts with at least three S blocks, followed
by K^(3k+2) and an L. In the restricted rules an L can only
return D or A, and the 3k+2 turns send those to A or B. Two S
blocks require a D underneath them. This rules out the nested
return. Formally, `Clean` only allows a D from the nested call.
`Clean.shape` proves the two forms and `Scan.cert` proves by
induction that the restriction holds on every count-preserving
return, using the result for both shorter calls.

**The frontier.** On blank left, A halts, B restarts on Lx and D
on Kx. At most seven consecutive restarts preserve the count.

- A B with x = S^(3k+1) K³ v allows at most two further restarts.
  They are both D. The next scan would need a D from KLKv,
  which gives B.
- A D with x starting with at least three S blocks can only
  continue via a B of the preceding kind. This costs at most
  four restarts counting that D.
- Any B that continues goes to the nested D form above. Its next
  scan starts with 3k+3 K digits and an L, giving A or a D
  covered by the four-restart bound. This costs at most six.
- An arbitrary D needs at most one more. Initial S blocks force
  B on continuation, using the second family if there is just
  one. Otherwise the restart begins with at least two K digits
  and an L. A D result requires at least three K digits and is
  covered by the four-restart bound.

`Clean.budget` checks the bound. The word `10001000010` attains
seven with D B D D B D D (`¬ Ready 6` in `Decided.lean`). Thus
eight times the pair count plus the remaining allowance decreases
at each restart. Induction on the unprocessed left half settles
all other starts. Run `cd lean && lake build HeavyBatch`. The
decider and theorem use only `propext` and `Quot.sound`.

## 14. #63 reduced to a three-letter transduction [Lean, completed in §15]

For `1LA1LB_0LC---_1LA0RD_0RC1RC`, code 3938729981,
`Heavy/H63/Decided.lean` proves `decided_of_digits` for every
starting state and finite tape. The one hypothesis is termination
of the following map F on **all finite words over h, i, j**.
Read from the left. A missing case ends the iteration. R is a
second mode within a single application of F.

```
F(i v)   = h v
F(j v)   = j F(v)
F(h v)   = i h R(v)
F(h h v) = j i i R(v)

R(h h v) = i i i R(v)
R(i v)   = F(v)
R(j v)   = i F(v)
```

The two rules starting with h have disjoint domains since R
requires an even initial run of h before an i or j. One pass
always finishes. The question is whether every orbit runs out
of passes. Leading j's can be discarded between passes.
`Digits.lean` names the relation `Move main` and the hypothesis
`DigitTermination`. For example the first five steps on `iiiiii` are

```
iiiiii → hiiiii → ihhiii → hhhiii → ihiiihi → hhiiihi
```

**Tape reduction.** Write K = 10, L = 0, H = 000 and J = 0010.
Start in A, with word w including the current cell, nearest
first. Record the first return to the arbitrary right tape as
D(x) for left word 0x and C(x) for 10x. Recursion is on length,
since both returns preserve the length including those prefixes.
Stops propagate. The other rules are

```
A(Lw)   = M A(w)            M D(x) = C(x),  M C(x) = D(Kx)
A(K1w)  = D(00w)
A(KLw)  = D(Jx)             if A(w) = C(x)
        = D(Ky)             if A(w) = D(x), A(Kx) = D(y).
```

At the frontier C faces a blank right half and writes a 1
before calling A. On D(x) the next visit has left word Kx.
On C(x) it has Jx. An A scan of Jx, if it returns, returns
in D. This leaves only visits on Kw, which go to Kx if
A(Kw) = D(x). Induction on the unexamined right half covers
all other starts.

**Eliminating the nested call.** The map taking w to x at
those visits satisfies `Pass` in `Pass.lean`. With n ≥ 0,

```
P(1w)              = 00w
P(0Kw)             = K P(P(w))
P(0^(2n+2) K w)    = J K^n P(w)
P(0^(2n+3) K w)    = K H K^n P(w).
```

Count gaps congruent to 1 modulo 3 immediately before a 1.
Start the counter at zero and reset to −1 after each 1, so the
zero in K is excluded. No rule increases this count. The second
rule decreases it strictly, as does each other rule consuming an
exceptional gap. Therefore it suffices to prove termination for
`Flat`, the subrelation omitting those cases. This descent also
handles adjacent 1s.

**Why three letters suffice.** A Flat step replaces a prefix p
by q, copying the entire remaining suffix. The output prefix q
with one blank appended belongs to `((J|KH)K*)*H`. Termination on
these words implies termination on q alone, since a step still
works with any suffix appended. Now start with a prefix already
known to terminate (initially empty). Steps reading within it
are covered by accessibility of the prefix. A step reading past
it gives another terminating prefix q and shortens the remaining
suffix. This proves `termination_iff` in `Prefix.lean`.

All the emitted words with that blank are over H, K, J. On this
language, encoding h as H, i as K and j as J gives exactly the
two modes above (`termination_iff_digits`). R reads 2n zeros
followed by K, with n ≢ 2 modulo 3, and emits n copies of K
before resuming F. Build with `cd lean && lake build HeavyBatch`.
Both the equivalence and the conditional decider use only
`propext` and `Quot.sound`.

## 15. #63 decided by a stack of pending passes [Lean]

`Heavy/H63/Termination.lean` proves that every finite word in
§14 admits only finitely many main passes. This discharges the
last hypothesis of `H63.decided_of_digits` and gives `H63.decided`
for all states and finite tapes.

**Read one input letter at a time.** A stack P denotes a test on a
word v. The empty stack ε tests termination of iterating F.
Appending a on the right tests P on hv. Appending f tests P on
F(v), succeeding if the pass is undefined. Thus the rightmost
operation is performed first. Write T(P) and J(P) for stacks whose
success on v suffices for P on iv and jv respectively. A third
operation C(P) handles hv when v starts with an even number of h's
followed by i or j. Here it suffices to pass C(P) on R(v), with
an undefined R again counting as success.

The rules in `Context.lean` follow by inspecting one pass. Each
equation specifies a sufficient stack. For example, on hhv with
v as above the only possible first step is to jiiR(v). This gives
the rule for C(Pfa).

```
T(ε)   = a                J(ε)   = ε
T(Pf)  = Pa               J(Pf)  = J(P)f
T(Pa)  = C(P)f            J(Pa)  = T(C(P))f

C(ε)   = aa               C(a)   = aaf
C(Pf)  = T(P)a
C(Pfa) = T²(J(P))
C(Paa) = T³(C(P))
```

**Charge only the suffix.** Give a weight 3 and f weight 1.
With the full stack weight, the base cases would violate the
bounds below. Instead allow a zero-cost prefix from these families
(`Atom` in `Atoms.lean`, k ≥ 0).

```
X(k) = aaff(af)^k       Y(k) = aaaa(fa)^k

ε, a, aa, aaa, aafa
X(k), X(k)a, X(k)aa, X(k)aaa, X(1)fa
Y(k), Y(k+2)f, Y(k+2)a
```

T adds at most 2, J and C at most 4. For a zero-cost prefix P
one also checks C(Pa) costs at most 7, since two-symbol rules can
straddle the boundary. The checks are symbolic in k. In particular
C(X(k)) = Y(k) and T(Y(k)) = X(k+2) by induction, so the alternating
part can grow without increasing the charge.

On a stack of cost n the recursion measures for T, J and C are
2n, 2n+4 and 2n+5 respectively. For instance C(Paa), with P of
cost m, has measure 2m+17. The last T in its rule gets a stack
of cost at most m+4+2+2, so even this call has measure at most
2m+16. The same induction proves the stated output bounds.

Now induct on the input word for every stack with a cost bound.
For h append a. For i and j use T and J. On empty input even
arbitrarily many prepended h's admit no pass. Taking the empty
stack proves termination. Build with `cd lean && lake build HeavyBatch`.
The termination proof, executable and correctness theorem depend
only on `propext` and `Quot.sound`.

## 16. #21 on two digits [Lean reduction, open]

`---0LB_1RC0LD_1RB0RB_0LA1LB`, code 69977620.
[`Heavy/H21/`](../../lean/Decidability/M4N2/Heavy/H21/) uses the
original orientation. Start B on the zero of `0w`. A scan goes
off the right end in B or C, or crosses the starting cell to the
left in B with right word x or D with right word 0x. The B payload
has length |w|+1 and the D payload has length |w|. Even the second
call in the nested rule uses an input shorter than w. On a blank
left half a D return halts and a B return restarts on x. Induction
on the unexamined left half handles other starts.

Count overlapping pairs of ones in w. No return increases this
count. For equal counts, parse until the first 11, using X for 0
and Y for 10, with one extra blank at the end. Write B(s) or D(s)
for the payload of the corresponding return on digits. Each is
partial. The following rules give all digit returns.

    D(XY s) = YX s
    Q(XX s) = Y Q(s)                  Q = B or D
    B(Y s)  = XXX D(s)
    D(Y s)  = B(B(s))
    B(Y s)  = Y D(B(s))

Every digit derivation lifts to a real scan with any additional
suffix. Thus termination of B iteration is equivalent to termination
of the physical restart relation (`termination_iff`).

Every B payload starts with Y or XXX. In the latter case the rest
has D shape, so a further B is possible only if the word starts
with six X's. Three XX rules then give a Y prefix. On words Y s
the first return to a Y prefix, with that Y stripped, is

    s → u       if D(B(s)) = u
    s → YY u    if D(s) = XXX t and B(t) = u.

These are one and two restarts respectively (`Round.jumps`).
It suffices to prove accessibility for s with Y s of B shape
(`Remaining`, `remaining_iff`, `decided_of_rounds`). Each round
increases physical length by one or two, so length alone cannot
give this descent.

`Example.five` checks five B returns starting from the 21 digits
`000010101101010110001` (0 for X, 1 for Y). The 30-cell encoding
works before every suffix. On the blank background direct simulation
finds the returns at steps 17, 42, 195, 420 and 793. The last return
reaches the closed rightward walk 91 steps later, proved in Lean
(`Example.never_halts`). No upper bound of five is assumed.
Build with `cd lean && lake build HeavyBatch`.
