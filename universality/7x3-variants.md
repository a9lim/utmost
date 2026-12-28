# `(7, 3)` and `(3, 7)` from the systems side: working notes

Started 2026-12-28, one of four lanes. Inputs: [`after-14x2.md`](after-14x2.md),
[`strict-chase.md`](strict-chase.md), [`strict-device.md`](strict-device.md),
[`13x2.md`](13x2.md) sections 6 and 7. The question: is one of the systems
that the 20-instruction + halt tables at these cells run universal, or is a
small edit of one of those tables a known universal system?

Marks as in those notes: **[ran]**, **[hand]**, **[open]**, **[dead]**.

## 0. Log

- (start) Read the notes above and the esolangs Genera Tag page.
- (second round) Tried to build section 8's self-rebuilding `N1` layout as
  balanced segments (section 10). It can't close, and the reason is a
  weight of the queue that the data can't move (section 9, proved in Lean).

## 1. One form for the four normalizing tables **[hand]**

Every bit read at a run `k` emits a *base* word, and the *marker* bit emits
one `0` more in front of it:

| table | base at `k` | marker | halts on |
|---|---|---|---|
| `N0` | `1^k` | `1` | marker at `k = 0` |
| `M1` | `1^k` | `0` | marker at `k = 0` |
| `N1` | `1 (0 1)^(k-1)` | `1` | non-marker at `k = 0` |
| `M0` | `1 (0 1)^(k-1)` | `0` | non-marker at `k = 0` |

(For the grill base the marker at `k = 0` emits `0 · 1(01)^(-1)`, the empty
word.) So the output of a pass is the program text written out (in unary or
as grills), with a `0` put in front of the text of each run that read a
marker. The data is only where those `0`s go.

**The phase is a residue of a count.** In `N1`, bit `n` of the stream
emits at stream position `L0 + 2F(n) − Z(n)`, with `F` the prefix sum of the
runs and `Z(n)` the number of zeros before bit `n`. So the next pass reads
the emission of bit `n` at a program offset that depends on `Z(n) mod P`;
its parity is the parity of the zeros so far, the quantity the parity queue
writes into its token types. `N1` keeps it as a phase and forgets nothing.

## 2. Bench **[ran]**

[`scripts/7x3var/systems.py`](scripts/7x3var/systems.py): the four
normalizing systems run by runs, in the form of section 1, checked against
`strict.py`'s `Norm` (the reference the tables were run against) on 166,719
runs, every queue equal. [`scripts/7x3var/v37b.py`](scripts/7x3var/v37b.py):
`V37b` at the command level (its gate table) and in *group form*, checked
on 3,000 random programs and queues (498 to the limit, 2,307 halts, all
equal). `systems.py`'s `weight_check` is section 9's bench and
[`scripts/7x3var/segments.py`](scripts/7x3var/segments.py) section 10's.

## 3. `V37b` in group form **[ran]**

Read the queue as groups `s^a t`. A run of `j` ones takes one group and
appends `t^(q − a) s`, `q = j − 1`; `a > q` is the halt. So every `t` takes
one program entry and every `s` takes one `1` from the run of the next `t`.
(This is the form of strict-chase section 4 read the other way round: the
output's `t`-runs between `s` are `q − a`, the next input's `s`-runs between
`t` are its `a`.) Call `α` the `s`-runs between `t`s and `β` the `t`-runs
between `s`s of a word; then a pass is

    α'  =  T(q − α),        T = α ∘ β⁻¹ (the conjugate composition),

injective because both steps are. In marks: every input position `i`
produces one mark at `Q(i) − (marks before i)`, `Q` the prefix sum of `q`;
coinciding marks are the carries. The vacuum `q ≡ 2`, `α ≡ 1` is a fixed
point, with holes (`α = 0`) moving right a place a pass and doubles
(`α = 2`) standing still, as strict-chase section 7 found in block form.

## 4. How much survives a dead entry **[ran]**

Random programs with at least one dead entry (`k = 0`), random words, 40
passes: `N0`, `N1`, `M0` halt in 1,199 of 1,200, 1,199 and 1,200 trials;
`M1` in 1,185 (the rest outgrow the cap). `V37b`, whose halt is an
inequality (`a > q`), not a placement, halts in about 85 to 92 percent and
the rest run on or grow. So the three placement-halting systems are rigid
and `V37b` is not.

All words of length up to 14 on 24 small programs, 7 passes: `N0`, `N1`,
`M0` keep at most 9 survivors per length, and the survivors of `N1` on
`(0, 1, 1)` are the stationary memory of strict-chase section 8 (units
`ST`, `TS` on `(1, 1, 0)*`, which swap every pass).

**Growth with a dead entry exists, but as trees.** Over every program of
period 2 to 6 with entries up to 3 and a dead entry (1,364 up to rotation),
words of length up to 10 that survive 8 passes and triple: 24 programs for
`N1`, 26 for `N0`, 28 for `M0`. On `N1` with `(2, 1, 2, 0, 1)` the survivors
of each length grow like `2^(L/2.7)` (64 of length 16), so there is room
for data. But the run looks like this: from the second pass the queue
doubles and its start phase stays put, every period-wide chunk has two
zeros and a `1` on the dead entry, and every chunk emits `2·6 − 2 = 10`
bits, two chunks. A layout in which every packet has the same width and
emits a whole number of packets has no interaction: each packet's
descendants depend on that packet alone, a finite tree automaton, so
halting there is decidable. Interaction needs packets of different widths
whose displacements close again (a chunk with three zeros next to one with
one: `9 + 11 = 20` bits, the middle chunk straddling two emissions), the
"displacement the cell to its left left open" of the `(13, 2)` proof.

## 5. `V37b` as a self-describing staircase **[hand, ran]**

Draw the whole stream (the initial word, then everything appended) as a
monotone lattice path `Γ`: `t` a step right, `s` a step up. The `i`-th `t`
ends at the corner `c_i = (i, A(i))`, `A(i)` the `s` before it. Its group
emits `t^(q − a) s`, so after it the stream has `X0 + Q(i) − A(i)` `t` and
`S0 + i` `s` (`X0`, `S0` the letters of the initial word, `Q` the prefix sum
of the program from the start pointer). So

    Γ is carried into itself by   Φ(x, y) = (X0 + Q(x) − y,  S0 + x),

and the run halts exactly when the image would step left (`a > q`).
Checked exactly on 389 streams of 200 groups (`v37b.py`,
`staircase_check`): the `(S0 + i)`-th `s` of the stream has
`X0 + Q(i) − A(i)` `t` before it, every time.

Write `Q(x) = μx + e(x)`, `μ = σ/P` the mean of the program and `e` periodic
and bounded. Then `Φ` is the linear map `M = [[μ, −1], [1, 0]]` (determinant
1, trace `μ`) plus a translation and a bounded error. This is strict-chase
section 7's size map `(W, S) ↦ (S, cS − W)` lifted from the totals to every
point of the stream, so it says where each group goes, not only how many
there are. Three regimes (the critical one is strict-chase's; the other two
are new here):

- **`μ < 2`: elliptic, and every run ends.** `M` is a rotation by
  `arccos(μ/2) ≤ π/2` in a suitable norm. A non-halting run has every
  `a ≤ max q`, so `Γ` is a staircase with bounded `s`-runs and the
  `Φ`-image of a corner is a bounded distance from another corner. Follow a
  far corner of an infinite `Γ` through `Φ`: within about `π / arccos(μ/2)`
  steps the rotation carries it out of the quadrant by more than the
  accumulated error, while `Φ` keeps it on `Γ`. So `Γ` is finite: the run
  halts or empties. In table terms (`j = q + 1` ones a run), **a `V37b`
  program with fewer than three ones per run on average decides itself.**
  [hand, a sketch; ran: `v37b.py` `regimes`, 1,500 random sub-critical
  programs and queues, every one halts (1,471) or empties (29), none cycles
  or runs on; a separate 3,000 gave 2,944 and 56.] **[Lean]** since: a
  counting proof with an explicit bound, `2^(P+1)` times a linear function
  of the program and the initial word's `t`, is
  [`v37b-mean.md`](v37b-mean.md), and `lean/Utmost/V37b.lean` proves it
  (`halt_or_empty`, `halts_iff`, and at the command level of the gate
  `cmd_halt_or_empty`; axioms `propext`, `Quot.sound`).
- **`μ = 2`: parabolic.** `M` is a shear along `(1, 1)`, so the queue grows
  linearly and the vacuum `α ≡ 1` is the diagonal. Holes and doubles are
  kinks of `Γ` that the shear moves at speeds set by their offset. Random
  critical programs: 1,415 halt, 36 run on, 25 cycle, 24 empty of 1,500.
- **`μ > 2`: hyperbolic.** `Γ` follows the expanding eigenline (slope
  `1/λ`, `λ` the larger root of `λ² − μλ + 1`), and a deviation `δ` at `x`
  reappears as `δ/λ` at `λx`: the shape of `Γ` above a given height is a
  Pisot-like contraction of the shape below, plus the program's bounded
  error. The data survives (the map is injective) only in the rounding, as
  digits in base `λ` do. Random super-critical programs: 864 halt, 628
  outgrow the cap, 8 empty of 1,500.

So `V37b` is a one-slope map too, the family the Collatz lane
(`collatz-route.md` section 6) put strict Grill Tag in, with one difference:
strict Grill Tag merges twins and keeps one point, while `V37b` moves a
whole staircase and forgets nothing. Universality would have to live in the
super-critical rounding or in the critical shear's particles; I found a
mechanism for neither.

## 6. Defects in `N0`, `N1`, `M0` under a dead entry **[hand]**

The Collatz lane's closed form for `N0` (`collatz-route.md` section 6,
`scripts/collatz/n0form.py`) is section 1's form with base `1^k` and marker
`1`. Two consequences of it, which hold for `N1` and `M0` the same way:

- **A defect is global.** Every bit's emission lands at the prefix sum of
  the runs plus the number of markers before it (section 1). One missing or
  extra marker shifts every later bit by one cell, so every later dead entry
  is met by the wrong bit (a dead entry takes a zero exactly, adjacent dead
  entries can't both be fed). Information has to sit in neutral pairs, a
  marker taken out and another put back, so that only the stretch between
  them is shifted.
- **Pairs widen.** The stretch between the two ends of a pair is multiplied
  by the runs it crosses (the "no contraction" of the Collatz lane), so a
  pair that fits between two dead entries this pass doesn't next pass,
  unless every run under it is 1. Where every run is 1 the systems are the
  bit queue (`N0` on 1s, `N1` on 0s), and the dead entries are what makes
  them halt. So localized information can live only in stretches of runs
  of exactly one, between dead entries it must never cross, and everything
  that grows (section 4's survivors) grows as equal-width packets, which is
  a tree. That is not a proof that these systems are decidable, but it is
  the obstruction a reversible counter machine compiled into them would
  have to get around: its counters can't be the queue length (section 1's
  sizes are autonomous) and can't be defect positions without widening.

## 7. Prior art, and why the echo here is a length **[read]**

A search through neon (Gemini, 2026-12-28; pages it says it opened are
listed in its reply, nothing below is re-verified by me except Insercle):

- **No universality result for a reversible tag or cyclic tag system without
  a finite control**, and none for a cyclic tag system whose two bits both
  append. Morita's small reversible UTMs simulate cyclic tag systems with a
  halting condition, which are not reversible; the garbage is left on the
  tape behind a marker and never goes back into the queue. Kutrib, Malcher
  and Wendlandt's reversible queue automata are universal, but have a
  finite control.
- **Insercle** (ais523, 2026, esolangs.org/wiki/Insercle, which I read): a
  finite-state transducer on its own queue, where every transition writes a
  copy of the symbol it read and then one symbol of its choosing. So nothing
  is forgotten and the queue doubles every pass, which is the shape of the
  systems here. It is universal even on two symbols: the copies sit at the
  odd places, and the control, counting places, reads every copy with a
  transition that does the same thing whichever symbol it is, so the copies
  are carried and ignored.
- **Celaya and Ruskey 2012** (arXiv:1203.0586): whether a particular nested
  recurrence is defined for every `n` is undecidable (from Post 2-tag
  systems). `V37b`'s halt is the same kind of event, a self-describing
  sequence that stops being monotone (section 5), so a universality proof
  there would look like theirs.
- Nothing on "strict" Grill Tag, on tag systems where a 0 at a live entry
  writes output, or on undecidability for Kolakoski-like run-length maps.

What Insercle has that `N0`, `N1`, `M0` lack: its copy of a symbol is a
letter at a place the control can predict. Here the two bits differ by one
leading cell, so the copy is a *length*, and it moves the phase of
everything after it (section 6). A transition that does the same thing for
both bits doesn't exist, and nothing can be ignored.

## 8. Dual rail: copies with a fixed length **[ran, hand]**

Write a bit `x` as the pair `x x̄`. In `N1` the pair, read at runs
`k1, k2 ≥ 1`, emits

    (x̄ x)^k1  ·  1 (01)^(k2 − 1),

checked for all `1 ≤ k1, k2 ≤ 7` and both `x` (`systems.py`,
`dual_rail_check`; in `M0`, which is `N1` on the complemented input, the
copies are `(x x̄)^k1`, not negated, and the assertions below swap). So a pair writes `k1` copies of itself, negated,
then a word that does not depend on `x`, of length `2·k2 − 1`; the length
of the whole is `2(k1 + k2) − 1` either way. At `k1 = 0` the pair asserts
`x = 1` (`x = 0` halts), at `k2 = 0` it asserts `x = 0`. In `N0` the pair
puts its one `0` at either end of a block of `k1 + 1` cells, which is a
pair again only when `k1 = 1`.

Dual rail turns the copy back into a letter, so the layout (which places
hold pairs and which hold the fixed words) no longer depends on the data:
this is Insercle's even/odd bookkeeping, and the one part of `N1` with a
predictable phase. What it gives is copy, negate and assert, and nothing
else. A pair's output is a fixed-length word of pairs and fixed words that
depends on its own bit alone, so a queue of pairs and fixed words stays one
forever, its pairs never meet, and it is a tree (section 4); I expect its
halting to be decidable.

**Interaction comes from nesting.** A marker emits the non-marker's word
with one `0` in front, so a single bit `c` shifts everything after its
emission by `c` cells, and the next pass reads that stretch one run later.
Enclose a pair in another, `c (y ȳ) c̄`: after one pass the emission of
`(y ȳ)` sits between a `0` present iff `c` and a `0` present iff `c̄`, so
the second pass reads it at shift `c` while everything outside the four
cells keeps its phase. Read at shift `c`, a pair takes the runs one place
on, and the program decides what that does. With runs `1, 2, 1`, the pair
`(u ū)` writes `ū u 1 0 1` at shift 0 and `ū u ū u 1` at shift 1, the same
length and the same count of markers, so cells 3 and 4 are a pair holding
`u ∧ c` (`dual_rail_check`: `u = 1` gives `01101` and `01011`, `u = 0` gives
`10101` both times). One example of the whole nesting, `c y ȳ c̄` at runs
`1, 1, 2, 1` and then a fixed program, gives four different words of the
same length 19 for the four `(c, y)`.

So `N1` has a controlled copy whose length doesn't depend on the data,
which is the gate a reversible circuit needs, and it is a lookup by
alignment, the mechanism of the `(13, 2)` Device. What is missing is a
layout that rebuilds itself, so that the nesting of one pass reappears,
with new contents, two passes later, at a growth the dead entries tolerate.
I did not build it, and its balanced form can't exist (sections 9 and 10). It is the most concrete route to `(7, 3)` I found: the
system is reversible already, garbage rides along as pairs, and the gate is
known.

## 9. A weight of the queue that the data can't move **[hand, ran, Lean]**

In all four systems of section 1 the base word at a run `k` has `k` ones
and the marker adds a `0`, so a bit read at `k` writes exactly `k` ones
whatever it is. The ones written are the program's, and with them one
weight of the queue is a function of time alone. With `K(n)` the sum of the
runs of the first `n` reads, `w` the initial word, `q` the queue after `n`
reads, `σ` the sum of the program and `P` its length:

| system | weight | after `n` reads | drains when |
|---|---|---|---|
| `N1` | `\|q\| + #1(q)` | `\|w\| + #1(w) + 3K(n) − 2n` | `3σ < 2P` |
| `N0` | `\|q\| + #1(q)` | `\|w\| + #1(w) + 2K(n) − n` | `2σ < P` |
| `M0` | `#0(q)` | `#0(w) + K(n) − n` | `σ < P` |
| `M1` | `#0(q)` | `#0(w)` | never |

Any `P` consecutive reads cover the program once, so `K(aP) = aσ` exactly,
from any pointer. Where the last column holds, the weight falls by at least
one every `P` reads and can't go below zero, so every run halts or empties
within `(|w| + #1(w))·P + 1` reads (`N1`, `N0`) or `(#0(w) + 1)·P` (`M0`;
`runs = [2, 0, 0]`, `w = [1]` shows the `+ 1` is needed). For `N1` that is
a program mean below 2/3, for `N0` below 1/2, for `M0` below 1.

- **[Lean]** [`lean/Utmost/BitRuns.lean`](../lean/Utmost/BitRuns.lean):
  `weight` (and `weight_N1` … `weight_M1`), `halt_or_empty` and `halts_iff`
  under `Drains`, with per-system forms such as
  `halt_or_empty_N1 (h : 3 * runs.sum < 2 * runs.length)`. Axioms `propext`
  and `Quot.sound`; its `trace` agrees with `systems.py`'s `Queue` on 300
  random cases.
- **[ran]** `systems.py`, `weight_check`: the four identities at every read
  (4,062,086 checks) and 264 draining runs, each ended by its bound.

At the threshold the weight stays within a constant. `N1` at mean exactly
2/3 keeps `|q| ≤ |w| + #1(w) + 3D`, `D` the largest `K(n) − 2n/3`, so it has
finitely many configurations and is decidable; `N0` at 1/2 likewise. `M1`
keeps its zeros, and below mean 1 a generation of `q` cells leaves at most
`μq + C` (`C` the spread of `K(n) − μn` plus `#0(w)`), so its queue stays
under `max(|w|, C/(1 − μ)) + C` and it is decidable as well (**[hand]**;
`weight_check` checks both bounds on 257 runs). In the machine, `N1`'s and
`N0`'s thresholds can't be hit exactly: the command string has length
`P + σ = 2^e`, and mean 2/3 would need `5P = 3·2^e`, mean 1/2 `3P = 2^(e+1)`.

Above the threshold the weight grows by `3μ − 2` a read on average, and as
`#1(q) ≤ |q|` the queue after `n` reads holds at least
`((3μ − 2)n − c)/2` cells: each generation is longer than everything read
before it by a fixed fraction, so the queue grows geometrically at a rate
the program fixes. This is the exact form of strict-chase section 7's
`(s, t) ↦ (t, k(s + 2t) − t)`, whose eigenvalue 1 at `k = 2/3` is this
weight. In `N1` the data chooses which cells are `0`, and moves the length
of the queue only within a factor of two of a schedule set by the program.

## 10. Balanced layouts can't be the self-rebuilding layout **[hand, ran]**

The natural shape for section 8's layout: cut the stream into segments of
one period, all read at phases `0 … P − 1`, each with `m` markers, and have
every letter emit exactly `P` cells. A pass then shifts each emission `δ`
cells along, and the next letter `j` is the last `δ` cells of letter
`j − 1`'s emission followed by the first `P − δ` of its own. With letters
cut as `(A, B)` at `δ`, a pass is a two-part one-way reversible partitioned
automaton (`B` stays, `A` moves one segment right), the form of Morita's
universal one-way RPCAs, with section 8's gate inside a letter and the
garbage kept in the letter as pairs.

It can't work, for reasons that don't depend on a search:

- **Critical letters force mean 2/3.** Every emission has `σ` ones
  (section 9). The head of each emission is a `B` with `m_B` ones, so the
  tail has `σ − m_B` and the next letter `σ`: `m = σ`. Emitting `P` cells
  means `2σ − (P − m) = P`, so `σ = m = 2P/3`, the stationary weight of
  section 9. The ring of letters is then finite and decidable; it never
  halts on its own, since its letters have no `0` on a dead run; and it
  can't grow, since a block `G` with `e(G) = h G t` would raise the weight
  by `|h| + #1(h) + |t| + #1(t) > 0`. The machine can't run mean 2/3 at all.
- **Letters that emit `rP`, `r ≥ 2`,** need `σ = rm` and so a mean of
  `r(r + 1)/(2r + 1)` (6/5 at `r = 2`, strict-chase's doubling point).
  Each output segment comes from at most two parents (the straddling one
  and its own), so a letter of any generation depends on at most two
  letters of the first: no interaction at range, and which letters ever
  appear is reachability in a finite set of maps.
- **One segment type can't both keep and double** once it has a dead run.
  Its emissions range over `[2σ − P + d, 2σ]` with `d` dead runs, a width
  `P − d < P`. With no dead run the only pair is `0^P ↦ 1^P` and
  `1^P ↦ (01)^P` at runs all `1`, and `1^P` is what `0^P` becomes.

The search agrees (**[ran]**, [`segments.py`](scripts/7x3var/segments.py)).
It covers every program with a dead entry up to `P = 12` with runs at most
2 (up to `P = 6` with runs at most 3), every rotation, cut and split of the
markers, and closed product sets from every seed. Closed layouts exist only
at `P = 3, 6, 9, 12` (4,274 at `P = 12`, counted by seed), all with
`σ = m = 2P/3`, the largest with 16 letters (8 × 2). Every one is affine
over GF(2) under some labelling. The letters are dual rail at the level of
tokens (`T S = 011` against `S T = 101`, between fixed tokens), and the map
moves bits along wires with negations. At `P = 12`, program
`1 0 1 2 0 1 1 0 0 1 1 0`, cut 8: `A = T {TS, ST} {TS, ST}`,
`B = S {TS, ST}`, new `b = ¬a₁`, new `a = (¬a₂, ¬b)`, so each bit travels two
segments every three passes. No layout up to `P = 9` has a growth block of
up to 4 segments, nor the `P = 12` example one of up to 5, as the weight
says. At `r = 2` the closed layouts are at `P = 5` (21, `σ = 6`, `m = 3`,
at most 4 letters). `segments.py check` asserts all of this up to `P = 9`
in two seconds; `segments.py affine 12 2` takes about four minutes.

**What is left [open].** A self-rebuilding `N1` layout has to grow
geometrically on a schedule it can't choose (section 9), compute in a
sparse part of the queue, keep its filler off the dead runs, and let
computing regions talk through filler that grows between them. Geometric
growth isn't fatal by itself: Insercle's queue doubles every pass, the
copies are the filler, and its even/odd bookkeeping keeps the computation
on the chosen symbols. In `N1` the copy is a length rather than a letter,
so the analogue would use dual-rail pairs as the filler (a pair writes `k1`
copies of itself, section 8) and section 8's gate on the chosen part. What
isn't there yet is the bookkeeping that Insercle does by parity: a way for
the chosen part to find its phase again after the filler around it has
grown.
