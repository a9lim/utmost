# `V37b` below mean 2 decides itself

`V37b` is the `(3, 7)` table of `strict-chase.md` section 4; its queue
system in group form is `7x3-variants.md` section 3 and
`scripts/7x3var/v37b.py` (`group_run`). This note proves that a program of
mean below 2 halts or empties on every queue, with a bound on the number of
steps, replacing the rotation sketch of `7x3-variants.md` section 5 by a
counting argument.

Status: **[Lean]** `lean/Utmost/V37b.lean` (`halt_or_empty`, `halts_iff`,
and `cmd_halt_or_empty` at the command level), axioms `propext` and
`Quot.sound` only; **[ran]** the proof's bookkeeping on 4,000 random runs
(`scripts/7x3var/mean_probe.py`) and the Lean model against `v37b.py`.

## The system

The queue is a word over `{s, t}`, the program a cyclic list
`q[0 .. P−1]` of naturals, `σ = Σ q`, and a pointer `p`. One step, with
`e = q[p mod P]`:

- if the queue holds a `t`, it is `s^a t r`: halt if `a > e`, else the queue
  becomes `r t^(e−a) s` and the pointer `p + 1`;
- if it holds no `t`, it is `s^k`: halt if `k > e`, else the run *empties*.

## Statement

**Theorem.** If `σ < 2P`, then from every word `w` and pointer `p` the run
halts or empties within `N` steps, where, with `X0` the `t` of `w`,
`D = Pσ`, `C = P(X0 + 1) + D`, `B = X0 + D`, `L = (P + 1)C + X0 + 1`,

    N = 2^(P+1) (L + B).

The bound does not depend on the `s` of `w`. So halting is decided by
running `N` steps: below mean 2, `V37b` decides itself.

## Proof

Suppose the run makes `N` group steps (the first case above) without
halting, and number them `1 .. N`; step `i` uses the entry `e_i` and reads
`a_i ≤ e_i`. Put

- the *stream* `Str(k) = w E_1 ⋯ E_k`, `E_i = t^(e_i − a_i) s` the emission
  of step `i`;
- `Q(m) = e_1 + ⋯ + e_m`, `A(m) = a_1 + ⋯ + a_m`, `T(k)` the `t` of
  `Str(k)`, and `S0` the `s` of `w`.

**(1) The queue is a suffix of the stream.** After `k` steps,
`Str(k) = u_k · queue_k` with `u_k = s^(a_1) t ⋯ s^(a_k) t`. (Induction:
`queue_k = s^(a_{k+1}) t r` and `queue_{k+1} = r E_{k+1}`.) So
`T(k) = X0 + Q(k) − A(k)` (each `E_i` has `e_i − a_i` `t`), and step `n`
reads the `n`-th `t` of the stream, `t_n`, with `A(n)` `s` before it.

**(2) Where `t_n` was written.** Step `n` reads `s^(a_n) t_n` off
`queue_{n−1}`, so `u_n` is a prefix of `Str(n − 1)`. If `n > X0`, `t_n` is
not in `w`, so it lies in a unique emission `E_f`, and since the `t` of an
emission precede its `s`, the `s` before `t_n` are all `S0` of `w` (the
ones after its last `t` included, since all of `w` comes first) and one for
each of `E_1 .. E_{f−1}`:

    F(n) := f,   1 ≤ f < n,   A(n) = S0 + f − 1,   n ≤ T(f).

(`f < n` because `t_n` is in `Str(n − 1)`; `n ≤ T(f)` because `t_n` is in
`Str(f)`. The sharper `T(f − 1) < n` holds too and is not needed.)

**(3) The program's mean, one-sided.** Every `P` consecutive entries sum to
`σ`, so `P·Q(m) ≤ σm + Pσ = σm + D`, and with `σ ≤ 2P − 1`,

    P·Q(m) + m ≤ 2P·m + D   for all m.                         (★)

Only this upper bound is used: nothing below needs the entries bounded or
the mean bounded from below.

**(4) Two inequalities.** Let `X0 < n ≤ N` and `f = F(n)`.

- *`F` at most halves:* `n ≤ T(f) ≤ X0 + Q(f)`, so by (★)
  `P·n ≤ P·X0 + 2P·f + D ≤ P(X0 + 2f + D)`, and `n ≤ 2f + B`.
- *The recurrence:* if also `f > X0`, let `g = F(f)`. Then
  `n ≤ T(f) = X0 + Q(f) − A(f) = X0 + Q(f) − S0 − g + 1`, so
  `n + g ≤ X0 + 1 + Q(f)`, and by (★)

      P·n + P·g + f ≤ 2P·f + C.                                (R)

  This is the brief's `n = μF(n) − F(F(n)) + E_n` scaled by `P`, with the
  error one-sided: `S0` and the slack `T(f) − n` only help.

**(5) The chain.** Let `c_0 = N` and `c_{j+1} = F(c_j)`, and `J = P + 1`.

- *It stays high.* For `j ≤ J`: `c_j ≤ N` and
  `2^j (c_j + B) ≥ c_0 + B = 2^J (L + B) + B`, hence `c_j ≥ L > X0`.
  (Induction: `c_j > X0`, so `F` applies, `c_{j+1} < c_j`, and the halving
  bound gives `c_j + B ≤ 2(c_{j+1} + B)`; then
  `2^(j+1)(c_{j+1} + B) ≥ 2^J (L + B)` and `2^(j+1) ≤ 2^J` give
  `c_{j+1} ≥ L`.)
- *Its gaps grow.* For `j ≤ J`:

      P·c_{j+1} + j·c_j + P ≤ P·c_j + j·C.                      (G)

  `j = 0` is `c_1 < c_0`. From `j` to `j + 1 ≤ J`, add (R) at
  `n = c_j` (both `c_j` and `c_{j+1}` exceed `X0`): the `P·c_j` cancel and
  `P·c_{j+2} + j·c_j + c_{j+1} + P ≤ P·c_{j+1} + (j + 1)C`; then
  `j·c_j ≥ j·c_{j+1}`.

  In the brief's terms, with `d_j = c_j − c_{j+1}`, (G) is
  `P·d_j ≥ P + (c_1 + ⋯ + c_j) − jC` with the sum bounded below by
  `j·c_j`: each step adds `(2P − σ)·c_{j+1} ≥ c_{j+1}` to `P·d`.
- *Contradiction.* (G) at `j = J = P + 1` reads
  `P·c_{J+1} + (P + 1)c_J + P ≤ P·c_J + (P + 1)C`, so
  `c_J + P ≤ (P + 1)C < L ≤ c_J`.

So no run makes `N` group steps without halting; one of the first `N`
steps halts or finds no `t`, and that step halts or empties. ∎

## Lean

`lean/Utmost/V37b.lean`, imported from `lean/Utmost.lean`, no Mathlib. It
follows the proof above in four layers:

- **the program** (`entry`, `psum_window`, `mean_bound`): every `P`
  consecutive entries from any pointer sum to `σ`, hence (★) with
  `D = Pσ`;
- **the chain** (`chain`): the arithmetic of (4) and (5) for abstract
  `T`, `A`, `Q`, `F` satisfying (1), (2) and (★), with `N = chainBound`;
- **the stream** (`stream`, `emit_prefix`, `stream_prefix`): a prefix of
  `Str(k)` followed by a `t` past the initial word ends inside an emission
  `E_{j+1}`, `j < k`, with the `s` count and `t` bound of (2);
- **the run** (`lead`, `step`, `trace`, `invariant`, `written`): after `k`
  steps `Str(k) = u_k · queue_k` with the counts of (1), and step `k + 1`
  reads a `t` of `Str(k)`.

`not_run` puts them together: `trace q (.run w p) (bound q w)` is never a
running state. `halt_or_empty` restates it, and `halts_iff` gives the
decision: a run halts at some point iff it has halted at `bound q w`. The
command level (`Cmd`, `cmd`, `cmds`, `cmdTrace`) is the gate of
`v37b.py`'s `cmd_run`; `cmds_run` shows that a run `1^(e+1) 0` from a closed
gate is one group step, for any program, so `cmd_halt_or_empty` carries the
theorem to it. The `(3, 7)` machine itself is not modelled.

Checked: `lake build Utmost.V37b` and `lake build Utmost` (from the cloned
cache); `#print axioms` on `halt_or_empty`, `halts_iff`, `chain` and
`cmd_halt_or_empty` gives `propext` and `Quot.sound`. `#eval` of the Lean
model against `v37b.py`: `trace … (bound q w)` agrees with `group_run` on 60
random sub-critical runs (44 halt, 16 empty), and `cmdTrace` with `cmd_run`
on 200 random runs of any mean (92 halt, 39 empty, 69 compared queue by
queue).

## What changed from the brief's sketch

The sketch is right in shape (the relation, the gap recursion, `J ≈ 1/λ`
steps) and the index conditions it names are the right ones: the relation
at `n` needs `n > X0` and `F(n) > X0`, and the chain needs
`c_0 .. c_J > X0`. Three repairs:

- **The lower bound on `n_{j+1}` was circular.** It came from the relation
  at `n_j`, which needs `n_{j+1} = F(n_j) > X0`, the thing being shown. It
  also divides by `μ`, which fails at `μ = 0`. The bound in (4),
  `n ≤ 2F(n) + B`, comes from `n ≤ T(F(n)) ≤ X0 + Q(F(n))` alone and needs
  no hypothesis on `F(n)`.
- **Only an upper bound on the error is needed**, so the constant loses
  `S0`, the slack `T(F(n)) − n < qmax` and the entry bound: (R) uses
  `A(f) ≥ S0 + g − 1` in the direction `S0 ≥ 0` and `n ≤ T(f)` without its
  partner `T(f − 1) < n`.
- **`μ = 0` and the empty queue need no separate case.** The chain argument
  never divides by `μ`; a queue with no `t` is the second case of the step
  and ends the run at once.

With `λ = 2 − μ ≥ 1/P` the chain needs `J = P + 1` steps (the sketch's
`⌊1/λ⌋ + 1`, at its worst), and each step can halve, hence the `2^(P+1)`.

## Probe

`scripts/7x3var/mean_probe.py` (4,000 random programs, `P ≤ 6`, entries `≤ 4`, words of length
`≤ 10`, 300 steps): for every processed `n > X0`, `F(n) = A(n) + 1 − S0`
satisfies `1 ≤ F(n) < n`, `T(F(n) − 1) < n ≤ T(F(n))` (214,485 checks), and
(R), the halving bound and (★) hold wherever they apply (205,103 relations),
super-critical programs included for (2) and (3).
