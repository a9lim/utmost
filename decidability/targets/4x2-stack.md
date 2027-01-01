# (4, 2): ranking restarts by a stack of pending passes (stack lane, 2026-12-31)

Question (a9, 2026-12-31): the unification survey (`4x2-unify.md` §5) found one kind of outer
argument among the closed hand proofs that is neither length nor an additive cost on the word:
a cost on a *stack of pending passes* (#63's `Context`/`Atoms`/`Termination`, #50/#55/#56's
weighted stacks of tests, AT2's suffix closure). Does it reach any of the 23 open holes, and
why or why not?

Marks: [ran], [hand], [read], [lean], [open], [dead].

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

So the argument needs the pass to be *streaming*: the effect of a pass on the first letter, and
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
prefix. On the 95-digit witness (`ev43.py`, scratch): 26 unfoldings of `R` (25 jumps, then a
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
speculations (`eg43.py` / `dbg43.py`, scratch, on the witness's fourth letter). Each `S_odd`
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
