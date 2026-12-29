# `V37b`'s medium, and where `(3, 7)` could still be universal: working notes

Started 2026-12-28, one of about ten lanes. Inputs:
[`reversible.md`](reversible.md) sections 5 and 6, [`v37b-mean.md`](v37b-mean.md),
[`7x3-variants.md`](7x3-variants.md) sections 3 and 5,
[`strict-chase.md`](strict-chase.md) sections 4 and 7. Scripts:
[`scripts/v37b/`](scripts/v37b/). Marks: **[ran]**, **[hand]**, **[lean]**,
**[open]**, **[dead]**.

`V37b` (`0RB1LA2LA5LA6LA3LA4LA_4LA1RB2RC5RB6RB---3RC_3LA2RC1RB5RC6RC5RA4RB`)
in group form: the queue is groups `s^a t`, the program a cycle of entries
`q`, a group read at `q` halts if `a > q` and otherwise appends
`t^(q - a) s`. The register makes the command string `σ + 2P` long, a power
of two, so `μ = σ/P = 2^e/P − 2`.

## 0. Log

- (start) Read the inputs. Wrote the stream form (section 1) and its
  simulator `scripts/v37b/stream.py` (checked against `7x3var/v37b.py`).
- Section 2: two runs with the same initial counts differ by a field that
  is pushed along `D` and never grows. Checked on 3,000 pairs.
- Section 3: the carry is finite-state when `λ` is a whole number or `P | σ`
  (the inheritance test closes with no conflicts), and not otherwise. With
  entries 0 and 1 it closes on a small window in every finite-carry program
  that has a surviving start (31 programs at `P = 4, 6, 8, 12`).

## 1. The stream form **[hand, ran]**

Number the groups of the whole stream (the initial word, then everything
appended) `n = 1, 2, …`. Group `n` is read at `q_n = q[(p0 + n − 1) mod P]`
and emits `t^(b_n) s`, `b_n = q_n − a_n` (`b_n < 0` is the halt). With
`X0`, `S0` the `t` and `s` of the initial word (trailing `s` included),
`D(0) = X0`, `D(n) = D(n − 1) + b_n` and `A(n) = a_1 + ⋯ + a_n`:

    a_m = #{k ≥ 1 : D(k) = m − 1}          (m > X0; plus the trailing s at m = X0 + 1)
    A(m) = S0 + #{k ≥ 1 : D(k) < m},   D(k) = X0 + Q(k) − A(k).

So `V37b` is one self-generating sequence: the `s` of the stream sit at the
values of `D`, and `D` is the program's prefix sum less the count of `s`.
The children of `k` are the groups `m = D(k − 1) + j`, `1 ≤ j ≤ b_k`; the
first has `a = 1 + L` (`L` the number of `b = 0` immediately before `k`), the
others `a = 0`, and **every child of `k` has `A(m) = S0 + k − 1`** (all of
`1 … k − 1` and none of `k, k + 1, …` have `D < m`).

`scripts/v37b/stream.py` checks the identity at 185,273 places and agrees
with `7x3var/v37b.py`'s `group_run` on 500 runs.

## 2. Two runs in one sector differ by a field pushed along `D` **[hand, ran]**

Call `(X0, S0, p0)` the *sector* of a run. For two runs of one program in
one sector, `Δ(m) := D'(m) − D(m) = A(m) − A'(m)` (same `X0`, `Q`), and for
`m > X0` the formula for `A` gives

    Δ(m) = Σ_k ( [D(k) < m ≤ D(k) + Δ(k)] − [D(k) + Δ(k) < m ≤ D(k)] ).

Each `k` pushes its `|Δ(k)|` units onto the places just above or below
`D(k)`, independently of every other `k`. So:

- **the `l1` norm of `Δ` per generation never grows** (units only cancel),
  and in practice it is constant (`transport.py`: on `2 4 4`, `3 3 4`,
  `2 2 7 2 4 5`, `1 3 6 2 2 6`, `1 4 5`, 5,160 generation steps, the count
  stays put up to a unit crossing a generation boundary);
- in the staircase picture of `7x3-variants.md` section 5 this is area:
  `Σ |A − A'|` is the area between the two lattice paths, and `Φ` has
  determinant 1;
- **a unit follows the corner it sits on.** With no `b = 0` along the way,
  a unit at `k` goes to `k' = D(k)` (or `D(k) + 1`), and `A(D(k)) = S0 + k − 1`,
  so `k'' = X0 + Q(k') − S0 − k + 1`: the orbit of the twist map
  `Φ(x, y) = (X0 + Q(x) − y, S0 + x)`, the same for every background.

What it means. Inside a sector nothing is copied: two runs that differ by
`d` units differ by at most `d` units for ever, while every generation is
`λ` times longer. All amplification goes through the sector itself (a
different `S0` shifts every later `D` by a bounded amount everywhere, which
is the carry). In the medium of `reversible.md` section 6 (every entry at
least 2), two units at distance `d ≥ 1` are at distance
`Σ_{x1 < i ≤ x2} b_i ≥ d` a generation later, and further apart as soon as
one `b ≥ 2` lies between them, so units interact only when they share a
site: **the immortal medium is a free gas over its background.** A
collision timed to the end of a computation (lead 2 of the brief) would
need two units held at bounded distance for as long as the computation
runs, and that happens only along stretches where every `b` is 1
(entries 2 read with `a = 1`), the parabolic sub-medium.

`scripts/v37b/transport.py` asserts the identity at every place of 3,000
random pairs of runs (programs of mean above 2, `P ≤ 6`).

## 3. When the carry is finite-state **[hand, ran]**

The phase of a child `m = D(k − 1) + j` is `D(k − 1) mod P`, the carry.
In general it is not a function of anything local: `Q(k) mod P` needs `k`
mod `P²/gcd(σ, P)`, and that needs the parent's position to a finer
modulus again, one factor of `P/gcd(σ, P)` per generation back (the shape
of Mahler's `3/2` problem). Two cases close:

- **`P | σ` (integer mean).** `Q(k) ≡ Qp(k mod P) (mod P)`, so
  `D(k − 1) mod P = X0 + Qp((k − 1) mod P) − A(k) + a_k`, and the child's
  `A(m) mod P = S0 + k − 1` by section 1. The state
  `(k mod P, A(k) mod P, a_k)` determines the states of all children.
- **`λ` a whole number `r` (mean `r + 1/r`).** Put `u(k) = D(k) − r k`.
  With `Q(m) = μm − μ(m mod P) + Qp(m mod P)` and `A(m) = S0 + k − 1`,

      u(m) = X0 − S0 + (u(k − 1) + j)/r + h(m mod P),   h(x) = Qp(x) − μx,

  an integer that the division by `r` keeps in a bounded range, and
  `D(k − 1) mod P = (r(k − 1) + u(k − 1)) mod P`. The state
  `(k mod P, u(k), a_k)` closes.

What is left of the state is short-range: the first child's `a = 1 + L`
needs the run of `b = 0` to the left of the parent. In the immortal sector
`L = 0` after the transient, and the stream is a D0L system on finitely many
states with finitely many excitations on top, so whether a halting state
appears is decidable. With entries 0 or 1 the runs of `b = 0` give a
bounded left context; a window of the last `W` values of `a` closed in every
case tried (below), which makes it D0L on windows, but I have no bound on
`W` for every program.

`scripts/v37b/inherit.py` builds the map (parent state, `j`) → child state
over 20 to 30 runs of 60,000 groups each, keyed by the run's sector, and
counts conflicts:

| program | `P`, `σ` | `λ` | state | conflicts / pairs |
|---|---|---|---|---|
| `2 10 6 6` | 4, 24 (`P \| σ`) | 5.83 | `k`, `A` mod 4, `W = 1` | 0 / 1,758,208 |
| `2 4 4` | 3, 10 | 3 | `k` mod 3, `u`, `W = 2` | 0 / 1,793,529 |
| `2 4 4` | | | `k` mod 3, no `u`, `W = 2` | 9,760 / 1,793,529 |
| `1 3 6` | 3, 10 | 3 | `k` mod 3, `u`, `W = 3` | 0 / 179,940 |
| `1 3 6 2 2 6` | 6, 20 | 3 | `k` mod 6, `u`, `W = 4` | 0 / 360,287 |
| `6 10 10` | 3, 26 | 8.55 | `k`, `A` mod 9, `W = 6` | 663,718 / 1,112,812 |
| `4 4 5 4 5` | 5, 22 | 4.16 | `k`, `A` mod 25, `W = 6` | 730,259 / 1,186,834 |
| `2 2 7 2 4 5` | 6, 22 | 3.37 | `k`, `A` mod 36, `W = 8` | 594,890 / 1,790,581 |

With entries 0 and 1 (`closure_scan.py`: random programs, runs from short
words that survive 3,000 groups, 20,000 groups each; most programs with a 0
have no surviving start in 4,000 tries): every program with a surviving
start closes at a small window, and the irrational controls don't.

| sizes | programs with a surviving start | closes at `W` |
|---|---:|---|
| `P = 4, σ = 24` (`P \| σ`) | 13 of 30 | 1 to 4 |
| `P = 8, σ = 48` (`P \| σ`) | 11 of 25 | 2 to 4 |
| `P = 6, σ = 20` (`λ = 3`, `u` in the state) | 6 of 25 | 2 to 4 |
| `P = 12, σ = 40` (`λ = 3`) | 1 of 25 | 5 |
| `P = 6, σ = 52` (`λ` irrational), control | 3 of 12 | none up to 6, conflicts 37 to 60 percent |

On `2 2 7 2 4 5` the modulus can be raised instead: at `N = 6, 36` the
conflicts are 66 and 49 percent, and at `N = 216` every key is new (1,193,960
states for 1,193,960 pairs), so nothing repeats to conflict. That is the
expected signature: each generation back needs one more digit.

At register lengths (`σ + 2P = 2^e`) the finite cases are `P = 2^k`
(`μ = 2^(e−k) − 2`, integer; `μ = 2` is the parabolic one, where windows
don't contract and this argument says nothing) and `P = (2^j − 1)·2^k` at
`e = 2j + k` (`λ = 2^j − 1`: `μ = 10/3` at `P = 3·2^k`, register
`16·2^k`; `μ = 50/7` at `P = 7·2^k`, register `64·2^k`). Of the brief's
three places, `P = 8, σ = 48` (`μ = 6`) and `P = 12, σ = 40` (`μ = 10/3`)
are finite cases, and `P = 6, σ = 52` (`μ = 26/3`) is not.

## 4. The irrational sizes: a one-slope lattice map **[hand; heuristic where marked]**

What sections 1 to 3 add up to. Every group of the stream is a corner
`(x, y) = (k, A(k))` of the staircase, and its children are the corners
`(D(k − 1) + j, S0 + k − 1)`, `D(k − 1) = X0 + Q(k − 1) − y + a_k`. So the
stream is a tree of `Φ`-orbits with branching, and a group's content is its
`j` (only the first child has an `s`) and the left context `L`. Nothing else
crosses between lineages: a block passes to everything on its right only its
sizes, which evolve by the block's own size map
`(X, S) ↦ (Q_p(X) − S, X)` driven by the phase `p` it is read at. A row of
blocks is a row of transducers in series, each with a state in `Z²` and the
outgoing carry `X mod P`.

When `λ` is irrational and `P ∤ σ`, that state is not finite: the residue of
a block's size `d` generations on depends on its size to a modulus `P'^d`,
`P' = P/gcd(σ, P)`, the digit structure of rational-base numeration and of
Mahler's `3/2` problem. Halting then asks whether some lineage's digits ever
put a first child on a dead entry, or an excitation on a small one. Two
consequences, the first proved, the second heuristic:

- **[hand]** No construction there can be checked by a finite state of the
  kind in section 3; any proof has to control the digits of a one-slope map
  (the same linear part `[[μ, −1], [1, 0]]` everywhere, translations by
  residue). Conway-type universality of Collatz-like maps uses a different
  slope on each residue class; I know of no mechanism for one slope.
- **[heuristic]** If the digits are equidistributed, a dead or small entry is
  met at a positive rate in every generation and almost every run halts.
  Runs that never halt need digits that avoid a set for ever, which is the
  shape of Mahler's `Z`-numbers, whose existence is open. On the other side,
  a program whose small entries are never met by the medium is immortal and
  halts only by collisions, which section 2 makes rare. Neither regime looks
  like a computer, and deciding either looks as hard as Mahler-type
  questions. (`dead_survival.py`: with one dead entry, runs from random
  words of up to 30 groups survive 5,000 groups in none of 62 sampled
  programs at `P = 3, 5, 6, 7, 10` with irrational `λ`, but also in only 1 of
  34 at the finite sizes, so random words don't separate the classes.)

## 5. What is left: mean 2 **[hand]**

The arguments above use expansion (`λ > 1`): windows contract, units
separate, collisions are early. At `μ = 2` (`P = 2^k`, `σ = 2P`, register
`4P`) none of that holds. The vacuum on entries `2` has every `b = 1`, each
group has one child, units keep their distances, and information moves at
bounded speeds through the runs of `b = 0`. The carry is finite (`P | σ`).
So at `μ = 2` `V37b` is a one-way, cellular-automaton-like system on finitely
many states, with cells inserted at holes (`b = 2`) and removed at doubles
(`b = 0`), a periodic background (the program), and a queue that grows by
`δ = X − S` a generation (`δ` itself moves by bounded kicks, so growth is at
most quadratic; with `δ = 0` throughout the length is bounded and the run is
decidable). In coordinates `w = x − A(x)` a corner moves by
`w' = w + e(x) + X0 − S0`, `x' = x + w' + S0`, `e(x) = Q(x) − 2x` periodic:
a kicked shear. This is the one size where lead 2 of the brief (a signal
machine, with a collision as the halt) is not ruled out by the free-gas
argument.
