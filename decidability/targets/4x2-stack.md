# (4, 2): ranking restarts by a stack of pending passes (stack lane, 2026-12-31)

Question (a9, 2026-12-31): the unification survey (`4x2-unify.md` §5) found one kind of outer
argument among the closed hand proofs that is neither length nor an additive cost on the word:
a cost on a *stack of pending passes* (#63's `Context`/`Atoms`/`Termination`, #50/#55/#56's
weighted stacks of tests, AT2's suffix closure). Does it reach any of the 23 open holes, and
why or why not?

Marks: [ran], [hand], [read], [lean], [open], [dead]. The scripts named below are in
`decidability/docket4x2/stack/` (plain Python; the LPs use `scipy`'s HiGHS; words go in as
arguments, and #43's witness is `witness` in `Narrow/N43/Example.lean`).

## 0. What #63's argument is [read]

`Heavy/H63/Context.lean`, `Atoms.lean`, `Termination.lean`. The iteration is `Move main` on
words over `h, i, j`, and `DigitTermination` is `∀ v, Acc (Move main)⁻¹ v`.

- `Test p v` is a predicate on the *rest* of the word. `root` is accessibility, `a p` is "prepend
  `h`, then `p`", `f p` is "every main pass of `v`, then `p`". So `f (f root)` on `v` says that
  two passes of `v` are accessible.
- For each letter `l` and each stack `p` there is a stack `q` with `Test q v → Test p (l :: v)`
  (`Tick` for `i`, `Jump` for `j`, `Carry` for an `h` under a tail pass). Then `total` is a
  *structural induction on the word* from its left end: the stack is a continuation that the
  letters transform one at a time.
- The stack cost is there only to make the mutual recursion that *builds* those `q` terminate.
  It is nested (`Carry.pair` feeds a `Carry` result through three `Tick`s), so it needs
  `cost q ≤ cost p + δ` with `δ_Tick = 2`, `δ_Jump = δ_Carry = 4`, and phase offsets
  `2n, 2n+4, 2n+5` that make each nested call fall. The zero-cost `Atom`s (two infinite
  periodic families `X k`, `Y k` that the transports permute) make the bound hold near the root.

#63's pass is *streaming*: the effect of a pass on the first letter, and
what it leaves pending on the rest, is determined by a bounded prefix. The iteration's
termination is then one left-to-right reading of the word by a transducer whose state is an
unbounded stack, and the measure is on the stack, not the word.

#50 (`Narrow/N50/Stack.lean`) is the same argument with a linear stack of ops `f, t, e, q` over
bases `A` (iteration), `B`, `any`. Its pass is *nested* (`E(00w) = F(F(w))`), so nesting by
itself is not the obstacle. Its costs are additive (`f, q = 1`, `t = 2`, `e = 0`, `A = 1`), with
block transports (`011` read at once for 1 unit, where `0` then `11` would cost 3).

## 1. The open holes' passes [read]

A survey of the open hypotheses (scratch notes of a reading subagent; verbatim rules for 15
holes). None of the open passes is streaming in #63's sense: every one has a rule that calls the
pass on the answer of another call. So what matters is whether the stack can still be ranked, as
#50's is, and the hole's *answer tags* matter more than the nesting:

- tag-free, ops only: #43 (`Digit a/s/f/d`), M6/M7 (`CDScan` `Act` with ops `wall/inner`);
- two or three tags: #21 (B/D), M3 (b/d), #8 (b/d/halt), #13 (b/d), T24 (b/d), #38
  (go/high/low), #33 (a/b/c), #25 (stop/d/c), #10 (stop/a/b), #12 (done/three/four);
- tags plus an unbounded counter: #5, #14/T19/T20 (`chunk k`).

A tag that later rules branch on turns a left-to-right stack into a tree: the continuation
must hold one branch per tag, since the tag of a pass is only known when the pass ends.

## 2. #21: the tag is not regular from the left [ran]

For #21's digit `Read`, the tag of `Read s` as a function of a prefix of `s` (Myhill–Nerode
classes of prefixes, residuals over every suffix to 10 letters) has 1, 2, 4, 7, 10, 16, 26, 45,
73, 123, 194 classes at prefix lengths 0–10: growth by about 1.6 a letter, no sign of saturating.
So no finite automaton reading from the left can predict which rule a pending pass will take,
and a stack proof for #21 has to carry both branches, `Run(kB, kD)`:

    Run(kB,kD)(Y s)  ⟸ Run(Run(kD, Y·kB), XXX·kB) s
    Run(kB,kD)(XX s) ⟸ Run(Y·kB, Y·kD) s
    Run(kB,kD)(XY s) ⟸ kD (YX s)
    Acc              ⟸ Run(Acc, ⊤)

with `l·k` the continuation `k` after `l` is prepended. Flushing `Y·Acc` eagerly loops at once
(`Acc(Y s)` needs `Acc(Y v)` for `v = f(f(s))`: that is `Round`), so the prepended letters must
stay lazy. The additive version of the cost runs into the same 3-against-2 conflict as the word
cost of `4x2-calls.md` §7: a buffered letter must weigh more than the growth its transport
causes, `Y` creates `XXX` in one step and `XX` creates `Y`, which forces
`δ_XX > δ_Y > 3δ_X ≥ (3/2)δ_XX`. Not pursued further yet; #43 is tag-free and went first.

## 3. #43 as a stack [hand, ran]

`Narrow/N43/Example.lean`'s `step` is already a stack machine: a state is a list of commands
(`call a/s/f/d`, `cons i`) and the word, a `cons` cell is an output letter waiting for the op
below it, and `Witness.lean` runs it from `A^25`. With an unbounded root `R` (`R` on a nonempty
word pushes `call a`), absorbing the input one letter at a time gives the continuation after each
prefix. On the 95-digit witness (`ev43.py`): 26 unfoldings of `R` (25 jumps, then a
stuck pass) and 66,293 machine-free steps; the stack is 93 cells after 73 letters, almost all
`S` and `cons 0`:

    F 0^19 S 00 S 000 S 0000 S 00 S 00 SSSS 0 SS 00000 S 0 S 00 SSS 000000 S 0 S 000 S ... SS R

So the pending jumps live as `S` blocks: the continuation is a composition of `σ_k = S ∘ (0^k ·)`.

Transports, one letter at a time (top of stack first; `T_l` the transport of letter `l`):

| cell | on 1 | on 0 |
|---|---|---|
| `A` | `F S` | `A0` |
| `A0` | stuck (`⊤`) | `A S` |
| `F` | pops; the tail reads `1 0` | `F c0` |
| `D` | pops; the tail reads `0` | `D0` |
| `D0` | stuck | `D c1` |
| `S` | `F S c0` (via `A c0`) | `Both(A0 c0, D c1 c1)` |
| `R` | `F S R` | `A0 R` |
| `c_i` | the tail reads `i`, then `l` | same |

`S` decides by the parity of the coming run of zeros. Both branches can be kept (`Both(p, q)`
tests both) because the wrong one always gets stuck inside the same run: in a run of odd length
the `D` branch ends on `D0` before the 1, in an even one the `A0` branch ends on `A0` before it.
So the stack needs no parity guard, as #63's `Even` was.

**Additive stack costs fail [hand].** Cell weights `c(·)`, letter growth `δ_0, δ_1`, asking
`cost(T_l s) ≤ cost s + δ_l`:
- `c_i`: `δ_i ≤ c(c_i)`; `F` on 0: `c(c0) ≤ δ_0`; `F` on 1: `δ_0 ≤ c(F)`.
- `S` on 1: `c(F) + c(c0) ≤ δ_1`, so `δ_1 ≥ 2δ_0`; `D0` on 0: `δ_1 ≤ 2δ_0`. So `δ_1 = 2δ_0` and
  `c(F) = δ_0`.
- `R` on 1: `c(F) + c(S) ≤ δ_1`, so `c(S) ≤ δ_0`.
- `S` on 0, `D` branch: `c(D) + 2δ_1 ≤ c(S) + δ_0`; `D` on 1: `δ_0 ≤ c(D) + δ_1`. So
  `c(S) ≥ 2δ_0`.

Hence `δ_0 ≤ 0`: everything is zero and nothing can fall. The same happens with block letters
`0^k 1` and affine `δ(0^k 1) = ka + b` (`b ≤ c(S)` from an odd block under `S`, `c(F) + c(S) ≤ b`
from an even block under `R`, `c(F) ≥ a`). The conflict in words: a new jump spawns an `S` that
has to be cheap, and an `S` can later turn one 0 into `11`, so it has to be expensive. It is the
stack-side twin of the emit/pass conflict on words. #63 got past the same kind of wall with its
zero-cost `Atom`s, two infinite families near the root, so what is left to try is a non-additive
cost: a weighted automaton on the stack, read from the root.

## 4. #43: eager emission is not even well-founded [ran]

In the eager form (output letters pushed into the tail at once, `S` kept as `Both(A·0, S_odd)`),
the transport recursion of #43 *cycles*: `T_1(F S S R)` calls itself after two odd-branch
speculations (`eg43.py`, `dbg43.py`, on the witness's fourth letter). Each `S_odd`
speculation emits `11` into the tail before the run's parity is known; the emitted `1`s
re-enter fresh `S`s that speculate again, and the state comes back with no input consumed.
`Both(p, q)` is still sound as a predicate, but a definition by this recursion would not be. So
`S` has to buffer its zeros until the run ends, as #63 buffers `h` in `a p` and resolves the
parity in `Carry` with `Even`.

With lazy `S` (cells `A, A0, F, S_m, R`, `S_m` = an `S` that has read `m` zeros; `lz43.py`) the
recursion is well-founded on every input tried, and the stack has a clean shape: `F` on top, a
list of `S_m` counters, and `A S0 R` at the root for long stretches. After 74 letters of the
witness:

    F S19 S2 S3 S4 S2 S2 S0 S0 S0 S1 S0 S5 S1 S2 S0 S0 S6 S1 S3 S4 S1 S1 S3 S1 S0 S0 S2 S0 R

An input 0 adds one to the top counter. An input 1 drops `F` and sends `1 0` down: an even
`S_{2j}` splits into `F S0^{j+1}` and sends one 0 further down, an odd `S_{2j+1}` vanishes and
sends `1^{j+2} 0` down. So the continuation is a counter whose carries can multiply on the way
to the root.

**Additive costs still fail with lazy `S` [hand].** Even allowing every `S_m` its own weight and
a weight `π_l` for a pending letter (the role of #63's offsets `2n, 2n+4, 2n+5`):
- `R` on 1 gives `F S0 R`, so `w(F) + w(S0) ≤ δ_1`;
- `S0` on 0 gives `S1`, so `w(S1) ≤ w(S0) + δ_0`;
- `S1` on 1 sends `1 1 0` down, so `2δ_1 + δ_0 ≤ w(S1) + δ_1`.

Together these give `w(F) ≤ 0`, but `F` on 0 recurses on its tail and must weigh more than 0.
In words: `101` at the root becomes `1100` (`A(101z) = 1100z`), and a cost that charges the
letters of the word once cannot also pay for the extra 1 the first jump makes.

## 5. #43: window and structured costs on observed recursions [ran, dead]

A cost that ranks the transport recursion has to fall on every recursive call it makes. So
record the calls: every `T(l', s')` made while computing `T(l, s)` on random words and on the
witness, and ask an LP for a measure `Φ(l, s) = cost(s) + π_l` that drops by at least 1 along
each. Failure on observed calls refutes a family; success only makes a candidate.

- **Windows** (`lp43.py`): each cell weighs by itself and the `width - 1` cells below it, with
  `S_m` read as `S_min(m, K)`.
  - Width 1 and 2 (K = 8): infeasible.
  - Width 3, K = 8: feasible on 66,505 calls (989 features) and on 294,957 (1,093), with 734 of
    989 weights nonzero, no visible pattern and `π_0 = -37`. On 911,074 calls HiGHS stopped
    without an answer.
  - Width 3 with K = 4 or K = 2: infeasible on the same 294,957 calls. So the feasible fit lives
    on telling `S_5 … S_8` apart, where the sample is thin. Read as overfit.
- **Costs linear in the counters** (`lp43b.py`): `S_m` weighs `α[ctx]·m + β[ctx, m mod 2]`,
  every other cell `w[type, ctx]`, `ctx` the 0 to 3 cells below abstracted by type, by parity
  or by type with `m` capped at 3. Infeasible on 93,132 calls at every depth and abstraction
  run: (0, type), (1, type), (1, parity), (2, type), (2, parity), (2, capped), (3, parity).
  (3, capped), 540 variables, came back undetermined.

So no cost of bounded context that is linear in the counters ranks the recursion.

## 6. M6/M7: additive costs are pinned to a conserved quantity [hand]

`Gliders` `CDScan`'s `Act` (survey, verbatim): `inner(0^{2k+1} 1 x) = lead · 1^{2k+2} 0 x`
(`odd`), `inner x = 0 · wall x` (`even`), `wall(1 x) = inner x` (`one`),
`wall(00 x) = inner(wall x)` (`pair`), with `Jump = wall`. It is #43's shape with two ops:
`inner` is #43's `S` (a lazy zero counter that splits on parity) and `pair` spawns a new one.
As a stack with lazy cons cells `c_i` and cell weights `w`:

- `odd` at `k`: `w(I) + (2k+1)δ_0 + δ_1 ≥ δ_lead + (2k+2)δ_1 + δ_0` for every `k`, so
  `δ_1 ≤ δ_0` and `w(I) ≥ δ_lead + δ_1`;
- `even`: `w(W) + w(c_0) ≤ w(I)` and `w(c_0) ≥ δ_0`; `one`: `w(I) ≤ w(W) + δ_1`; so
  `δ_0 = δ_1 =: δ`, `w(I) = w(W) + δ`, `w(c_0) = δ`;
- `pair`: `w(W) + w(I) ≤ w(W) + 2δ`, so `w(I) ≤ 2δ`; with `odd`, `w(I) = 2δ` and `w(W) = δ`.

Every inequality is tight: the only additive cost is the length of the pending output, which
every transport conserves (`odd` writes two more letters than it reads, and `I` weighs two).
The call through a cons cell needs `w(c_0) > δ_0` to fall, so it cannot be ranked, and the
eager form without cons cells is the one that cycles on #43 (§4). Nothing was run on M6/M7.

## 7. #13: its stack already exists; the open bound is a counter [read, ran, hand]

`Few2/F13/Requests.lean` and `Layers.lean` (`4x2-few2.md` §19) are a stack proof waiting for
its cost: products of requests `b d h i j u v` with raw blocks `z p` (weights 1 and 2), read
from the right; layer `n+1` appends a start (`zpphd` or `ppphdh`) to a product of layer `n` and
normalizes; `chain_iff` says `n` restarts exist on `w` iff some layer-`n` product runs on `w`,
and `Runs.le` says a running product costs at most the weight of the word. The open hypothesis
`Escapes` is that layer costs go to infinity.

- **What the cost counts [hand].** `costOf` is an exact invariant of the local rules when a raw
  counts minus its weight (`b = 2`: `bp → pphd` is `2 - 2 = -4 + 1 + 3`). So a layer step
  `t ∈ Strip(s ++ a)` has `cost t = cost s - 1 + (weight pushed out at the left end)`: a layer
  gains cost only by what the new restart's blocks push all the way through the product.
- **Layer minima [ran]** (`f13c.py`; cost pruning is sound since `cost t ≥ cost s - 1`; a
  length cap is needed because a mixed product's cost does not bound its length, raws counting
  negative, and without one even layer 2 at cost ≤ 5 did not finish): layers 1 to 8 have least
  cost 4, 7, 11, 14, 20, 23, 30, 37, and layer 9 has nothing of cost ≤ 39 (length cap 50).
  Caps 28, 40 and 60 give the same minima through layer 6. Products beyond the cap could be
  cheaper, so this is not a bound.
- **Word side [ran]** (`f13w.py`, every word of weight ≤ 31): the least weight of a word with
  `n` restarts is 9, 16, 23, 29 for `n = 1 … 4`.
- **Steps that push nothing out [ran]** (`f13d.py`): at layers 4 to 6, 12 to 19 steps have
  cost change -1. So cost is not a ranking of single layer steps; layers gain it in bursts.
- **Additive potentials fail [hand].** Take any weights `φ` on requests and `ρ` on raws with
  every rewrite `a c → t` non-decreasing (`φ_a + ρ_c ≤ Φ(t)`) and dropping a head raw
  non-decreasing (`ρ ≤ 0`), and ask each start to add at least 1. The cycle
  `bz → i`, `iz → u`, `up → ppb` (`b` lets `zzp` through as `pp`) gives `2ρ_z ≤ ρ_p`;
  `ip → z`, `hz → zi`, `dp → h` bound `φ_i, φ_h, φ_d` by the raws, and the start `zpphd` then
  needs `ρ_p ≤ 3ρ_z - 1`. Together `ρ_z ≥ 1`, against `ρ_z ≤ 0`. No bound on the weights was
  used, so this holds for every additive potential, not just `costOf`.
- **Windows [ran]** (`f13lp.py`, potentials on ready products that must rise by 1 on each
  observed layer step): letters alone fit 195 steps and fail on 751 and 1,386; pairs and triples
  fit 1,386 steps with weights at the LP's bounds. The same signature as §5.

## 8. What this says, and what looks most promising

Nothing closed; no Lean was written. The three cases worked (#43, M6/M7, #13) share one
obstruction, which #50 does not have: an op that each restart pushes has to be cheap, and the
same op can later emit more letters than it read (`S` turns one 0 into `11`, `inner` writes
`1^{2k+2}`, `b` passes `zzp` as `pp`), so it has to be expensive. #50's emissions are bounded,
which is why its additive cost works. #63 got past the same wall with zero-cost atoms near the
root. In #43 the pending `S` cells are counters whose carries multiply toward the root (§4);
in #13 cost arrives only when a restart's blocks carry all the way out of the product. Both
read as counters, and a counter is ranked by its value, with positional weights, not by a sum
of weights on its digits, which is all that §§3–7 tried. (Synthesis, not tested.)

What looks most promising, in order:

1. **#13, a positional or lexicographic potential on products.** Its formulation is done and
   exact (`chain_iff`), the data is clean (least layer costs 4, 7, 11, 14, 20, 23, 30, 37), and
   a potential only has to bound cost from below and rise once per layer. It could also aim at
   `Missing` directly: a potential below the least weight of a word that runs the product
   (`Runs.le` is one such with `costOf`), which is weaker than `Escapes`.
2. **#43, the counter's value.** The lazy-`S` stack of §4 is exact, well-founded on every
   input tried, and its arithmetic is simple (an even `S_{2j}` becomes `F S_0^{j+1}`, an odd
   `S_{2j+1}` sends `1^{j+2} 0` down). Reading it as a number with carries, by hand, is the
   short probe most likely to show what the ranking is; M6/M7 would follow by the same shape.
3. **#21 and the other tagged holes** need a branching continuation (`Run(kB, kD)`, §2), and
   their additive versions fail as the word costs did. They come after the tag-free ones.
