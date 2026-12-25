# Slow halters of (2,3): halting sets and ranks

A hand analysis of the six exponential-time `(2,3)` machines (and a first look
at one `(4,2)` machine), 2026-12-24: how each computes, which configurations
halt, and a rank that falls at every step. It was written before the automatic
rank search existed and independently of it; the search has since found ranks
for all six, M3 and M6 included ([`../certificates.md`](../certificates.md)).
The scripts beside this file reproduce every numerical claim.

Marks used throughout:

- **[P]** proved by an argument given here (elementary, but not formalized);
- **[N]** verified numerically only, with the range stated;
- **[C]** conjecture or expectation.

Conventions: `L` is the word left of the head read **from the head outwards**,
`R` the word right of the head read from the head outwards, `s` the head symbol,
`w = s·R`. Blank tails are implicit.

## 0. Headline

1. **Four of the six halting sets are not regular** (M1, M2, M6 by proof, M3
   numerically). In each case membership turns on comparing two unbounded
   counts on opposite sides of the head. For these machines there is no regular
   `N` with "`N` closed and halt-free, everything outside `N` halts", because
   that `N` would have to be the exact non-halting set. M4 and M5 are regular
   (3 left classes × 2 right classes) and fit the plan as it stands.
2. **The repair that worked for M1 and M2**: replace the exact non-halting set
   by a small regular *attractor* `N'` (closed, halt-free) and prove "from every
   configuration outside `N'`, each step halts, or enters `N'`, or lowers the
   rank". The rank is then defined on the regular set `¬N'`, including the
   non-halting configurations that have not reached `N'` yet. Both ranks below
   are of this kind and were tested on every configuration outside `N'`.
3. **Ranks found and tested for M1, M2, M4, M5**, each lowered by every single
   machine step:
   - M1: a lexicographic 7-tuple of plain cell counts. No exponential weights.
   - M2: lexicographic triple whose last entry is an exponential positional sum
     (the exact remaining time).
   - M4, M5: one natural number, exponential on both sides of the head and
     bilinear in the two.
4. **What the machines demand jointly**: lexicographic combination *and*
   exponential (doubling) weights, both evaluated per regular class, relative to
   an attractor. Neither ingredient alone covers the set (section 7).

| Machine | Halting set | Space | Rank (tested) | Status |
|---|---|---|---|---|
| M1 `1LA0RA1LB_2RA0RB---` | not regular **[P]** | exponential | lex ℕ⁷ of counts | set + rank complete |
| M2 `---0LA1RB_2RB1LA0LB` | not regular **[P]** | linear | lex (ν, phase, T), T exponential | set + rank complete |
| M3 `1LB---2RA_1RA2LB1RB` | not regular **[N]** | exponential | none | partial |
| M4 `1LA1RB---_1LB2LA0RB` | regular, 3×2 classes **[N, effectively P]** | linear | ℕ, bilinear exponential | set + rank complete |
| M5 `1LA---2RB_1LB2LA0RB` | regular, 3×2 classes **[N, effectively P]** | linear | ℕ, bilinear exponential | set + rank complete |
| M6 `1LA0RB1LB_2RA0RA---` | not regular **[P]** | exponential | none | partial |
| `---0LB_1LC0LA_0LD0LC_1RD1RB` | no verdict | exponential | none | first look only |

## 1. How things were checked

- `brute.c`, `brute2.c`: plain simulators (halt transition = one step, tape
  unchanged). `data/M*_L*.txt` holds the halting time of every start
  configuration of span 1..8 for the six machines; the per-span maxima
  reproduce the slowest-run table in [`../survey.md`](../survey.md) exactly.
- `harness.py`:
  - `check_halting_set(pred)`: for every configuration of each span, (a) every
    predicted halter is simulated until it halts, (b) no predicted non-halter
    halts within a cap, (c) the predicted non-halting set is closed under one
    step and contains no configuration on a halt transition. (c) is the part
    that makes non-halting rigorous; it is checked exhaustively up to the span,
    with the successor allowed to be one cell longer.
  - `check_rank(rank, inN)`: from every configuration outside `N'` of the given
    spans, follow the run until it halts or enters `N'`, and require the rank to
    drop strictly at **every machine step**. Visited configurations are
    memoized, so "steps checked" counts distinct steps.
- `nerode.py`: number of Myhill–Nerode classes of half-tapes visible in the
  span ≤ 8 data. It saturates at 3 (left) and 2 (right) for M4 and M5 and keeps
  growing along the diagonal for M1, M2, M3, M6. That was the first hint; the
  repo's own `utmost closed --experiments 1,2,3` shows the same thing (side
  automata 3,4,5 states for M1; 6,8,10 for M2; stable 3×4 / 3×3 for M4 / M5).
- `grid.py`: halting grid of a two-parameter family.

## 2. M1 = `1LA0RA1LB_2RA0RB---`

`A0→1LA  A1→0RA  A2→1LB  B0→2RA  B1→0RB  B2→halt`

### 2.1 How it computes

**Invariant [P].** `c = (#2 on the tape) + [state = B]` never changes: `A2`
removes a 2 and enters B, `B0` writes a 2 and leaves B, the rest touch neither.
The only halt is B reading 2, so `c ≤ 1` never halts.

**Macro steps [P]** (each is a direct simulation; `L`, `w` as above). B only
ever moves right; the head is a frontier that advances over `w` once and never
re-reads it.

- *A reads 1*: erase, step right. `L := 0·L`.
- *A reads 0* (a "fuel" cell): A runs left writing 1s until the nearest nonzero
  cell on the left, then:
  - `L = 0^d 1 L'`: that 1 is erased, A returns erasing what it wrote.
    `L := 0^(d+2) L'`, `2d+3` steps.
  - `L = 0^d 2 0 L''`: the 2 moves one cell left. `L := 0^(d+2) 2 L''`.
  - `L = 0^d 2 1 L''` ("flight"): the 1 is erased, B carries the 2 to the right,
    erasing every 1 it passes (the ones A just wrote and a further `1^k` of the
    unread input), and drops it on the first 0: `L := 2 0^(d+3+k) L''`. If B
    meets a 2 first, **halt**.
  - `L = 0^d 2 2 …`: **halt**.
  - `L` blank: A runs left forever.
- *A reads 2*: `L = 0L'` gives `L := 0 2 L'` (the 2 slides in behind the head);
  `L = 1L'` is a flight; `L = 2L'` halts.
- *B at `1^k x`*: erases the 1s; `x = 2` halts, `x = 0` becomes A with
  `L := 2 0^k L`.

So the nearest 2 left of the head (the **runner**) walks left one cell per fuel
cell, eats each 1 it bumps into by flying back to the frontier, and halts when
it touches the next 2 (the **target**). Once the input is used up every frontier
cell is fuel. If the gap between runner and frontier is `d` and the runner sits
on a block `1^k`, one flight turns `d` into `2d+5`: `d+5` doubles per 1 eaten.
That is the known `5·2^k − 4` and makes space `Θ(2^k)`, time `Θ(4^k)`.

The number of fuel reads left in the final phase is exact and has a small
closed recursion **[P, and N: 508 cases, `m1_macro.py`]**: with `G` the cells
between runner and target read from the runner outwards and `d` blanks between
runner and head, set `x = d+6, N = 0`; a `0` in `G` does `N += 1, x += 2`; a `1`
does `N += x−2, x *= 2`; finally `N += 1`.

### 2.2 Halting set

Let `u` = number of 1s left of the head, `z` = number of 0s in `w` before the
first 2 of `w`.

> **Theorem [P].** A configuration halts iff `c ≥ 2` and one of: the state is
> B; or a 2 lies left of the head; or `z ≤ u`.

Proof sketch. `c ≤ 1` never halts by the invariant. If the state is A and a 2
lies left of the head, the macro rules never remove "a 2 left of the head"
(a flight ends in a halt or re-plants it), so no fuel read can run away; `w` is
finite, so eventually all `c ≥ 2` twos are left of the head, and from then on
each fuel read lowers `(#1 in G, |G|, #1 in W)` lexicographically (`W` = cells
between runner and head), ending with runner next to target: halt. State B
plants a runner or halts at once. With no 2 on the left, each fuel cell costs
exactly one left 1 regardless of spacing, 1s in `w` are free, and the first 2
of `w` becomes a runner; so the run survives to that 2 iff `z ≤ u`, and
otherwise A reaches a 0 with a blank left side and runs away.

> **Corollary [P]: not regular.** `A: 1^u [0] 0^(v−1) 2 2` halts iff `u ≥ v`.

Direct check of the two branches: each fuel cell erases one left 1 and returns;
if the ones last, the two 2s get slid together behind the head and the next
fuel read halts; if not, A stands on a 0 with nothing to its left.
`m1_nonreg.py` shows the triangle for `u, v ≤ 12` **[N]**.

The set is a deterministic one-counter language. Checked **[N]** with
`python3 m1.py set 9`: all 249,318 configurations of span 1..9; every predicted
halter halts (longest 692,945 steps); no predicted non-halter halts within
400,000 steps; closure violations 0. Non-halter counts per span match the
brute-force data (… 2332, 6196 at spans 7, 8).

### 2.3 Attractor and rank

`N' = {c ≤ 1} ∪ {state A, head 0, left side blank}`. Regular, closed, halt-free
**[P]**; every non-halting run is in it or enters it **[P]**.

**Rank** on `¬N'`, a tuple in ℕ⁷ compared lexicographically:

`rank = (ρ, ζ + ι, k, g, ω, φ, χ)`

- `ρ` = number of 2s strictly right of the head.
- `ζ` = number of 0s strictly right of the head and left of the rightmost 2
  (0 if `ρ = 0`).
- State A. *Runner* = nearest 2 at or left of the head; *target* = next 2 left
  of the runner; `W` = cells strictly between runner and head (all cells left of
  the head if there is no runner); `G` = cells strictly between target and
  runner.
  - `k = #1(G)`, `g = |G| + 1` if a target exists, else `k = g = 0`.
  - `ω = #1(W)`.
  - `ι = 1` if `ρ ≥ 1` and `s ∈ {0, 2}`, else 0.
  - `(φ, χ)` = `(2, length of the run of 1s starting at the head)` if `s = 1`;
    `(1, e+1)` if `s = 0`, `e` = number of 0s immediately left of the head;
    `(0, 0)` if `s = 2`.
- State B, `s = 2`: rank `(0,0,0,0,0,0,0)` (it halts next step).
- State B otherwise: `j` = length of the run of 1s starting at the head;
  if a 2 lies left of the head, `t` = number of cells strictly between the
  nearest such 2 and the head, `k` = number of 1s among them, `g = t + j + 1`;
  else `k = g = 0`. Rank `(ρ, ζ, k, g, 0, 3, j)`.

The B values of `(k, g)` are exactly the A values after the 2 has landed, which
is why landing costs nothing above the phase entry.

**Why each step lowers it [P sketch, N tested].**

| Step | What drops |
|---|---|
| `A0`, cell to the left is 0 | `χ` |
| `A0`, cell to the left is 1 | `ω` (and `ι` when `ρ ≥ 1`) |
| `A0`, cell to the left is the runner | `φ`: 1 → 0 |
| `A1`, next cell 1 | `χ` |
| `A1`, next cell 0 | `φ`: 2 → 1 (when `ρ ≥ 1`, `ζ−1` and `ι+1` cancel) |
| `A1`, next cell 2 | `ρ` |
| `A2` on the runner | `ρ = 0`: `g` by 1 (cell left of runner is 0), or `k` by 1 (it is 1), or to zero (it is the target); `ρ ≥ 1`: `ι` |
| `B1` | `χ`; `ρ` if it steps onto a 2 |
| `B0` (landing) | `φ`: 3 → 2 or 1; `ρ` if it lands beside a 2 |

**Growth.** Every component is at most the current span + 1, so the rank is an
ordinal below `ω⁷` with coefficients linear in the *current* tape. It is the
tape that is exponential. Along `B:2 1^k [1]` (the slowest family) the maxima
are `k`-component `= k`, `g = 2^(k+2) − 2`, `χ = 2^(k+3) − 5` **[N, k ≤ 6]**.

**Tested [N]** with `python3 m1.py rank 0 7`: every configuration outside `N'`
of span 1..7, 424,588 distinct configurations and 419,776 steps, plus the runs
from `B:2 1^k [1]` and `A:2 1^k [2]`, `k ≤ 5`; 0 violations (`m1_rank7.log`).

### 2.4 Ingredients

- Lexicographic combination, depth 7. The essential pair is `(k, g)`, i.e.
  `ω·k + g`: `g` is reset to an arbitrarily larger value each time `k` drops.
- Additive counters only (count cells of one kind in a region bounded by the
  nearest and second-nearest 2), with reset/copy at each 2.
- Dependence on a regular class: which 2 is runner and target, phase from
  (state, head symbol), `ι` from `ρ ≥ 1`.
- No exponential weights. An ℕ-valued alternative exists for the macro part
  (the three-register recursion of 2.1 has a `×2`), but I did not build a
  single-number rank for all of `¬N'` **[C that one exists]**.

## 3. M2 = `---0LA1RB_2RB1LA0LB`

`A0→halt  A1→0LA  A2→1RB  B0→2RB  B1→1LA  B2→0LB`

### 3.1 How it computes

**Macro steps [P].**

- *B reads 0*: writes 2, steps right ("fill").
- *B reads 2* ("sweep"): erases it and the run of 2s to its left, reaching the
  first non-2 cell `x`. If `x = 0`, B writes 2 there and refills everything on
  the way back, ending one cell right of where it started: net effect, **the
  nearest 0 on the left has become a 2**. If `x = 1`, B becomes A on the cell
  left of that 1.
- *B reads 1*: A on the left neighbour; that 1 is from now on the **marker**.
- *A reads 0*: halt. *A reads 1*: erase, step left.
- *A reads 2*, right side `0^j 1 …`: flips it to 1, B fills `2^j`, bounces on
  the marker, and A has to clear those `j` cells again before it comes back to
  erase the flipped 1. Clearing a 2 that has `j` blanks between it and the
  marker takes `E(j) = 2^(j+2) − 1` steps (`E(j) = 2E(j−1) + 1`, `E(0) = 3`).
- *A reads 2*, right side `0^j 2 …`: both 2s vanish and the left one becomes a
  1 adjacent to A, a marker at gap 0.
- *A reads 2*, right side blank: B runs right forever.

So the cells between the first blank on the left and the marker are a binary
counter (2 = pending, weight doubling with distance from the marker), and a
block `2^k` in front of B first doubles in length through `k` sweeps. From
`B:[2]2^(k−1)1`: block `2^(2k)`, then `Θ(4^k)` steps, on `2k+2` cells.

### 3.2 Halting set

> **Theorem [P].**
> - State A halts iff the right side is not blank, or `s·L ∈ 1*0…`.
> - State B halts iff `w` contains a 1, or (`L` contains a 1 and
>   `#2(w) > a`), where `a` = number of 0s in `L` before its first 1.

Proof sketch. A with a nonblank right side acquires a marker with only blanks
between (directly, or by annihilation), after which clearing terminates by
induction on the gap and A walks to the first 0. B never halts itself; it turns
into A exactly when it reads a 1, in `w` or at the left end of a sweep; each 2
of `w` uses up one left 0, each 0 of `w` is free.

> **Corollary [P]: not regular.** `B: 1 0^a [2] 2^(b−1)` halts iff `b > a`.

Checked **[N]** with `python3 m2.py set 9`: 249,318 configurations, spans 1..9;
longest halter 262,262 steps; no predicted non-halter halts within 300,000;
closure violations 0.

### 3.3 Attractor and rank

`N' = {state B, head and everything to its right blank}`. Closed, halt-free,
and every non-halting run enters it **[P]**.

**Rank** on `¬N'`, a triple compared lexicographically. Let `v` = cells strictly
right of the head (state A) or at and right of the head (state B), and
`ν` = number of 2s in `v` before the first 1 of `v`.

- `ν ≥ 1`:
  - A: `(ν, 2, number of consecutive 1s from the head leftwards)`;
  - B on 0: `(ν, 1, number of consecutive 0s from the head rightwards)`;
  - B on 2: `(ν, 0, number of consecutive 2s immediately left of the head)`.
- `ν = 0`: `(0, 0, T)` with
  - A, right side blank: `T = i + 1`, `i` = consecutive 1s from the head
    leftwards;
  - A, right side `0^j 1 …`: with `x_1 = s, x_2, x_3, …` the cells from the head
    leftwards and `z` the index of the first 0 among them,
    `T = 1 + Σ_{i<z} ( [x_i = 2]·(2^(j+i+1) − 1) + [x_i = 1] )`;
  - B, `v = 0^p 1 …`: `T = p + 1 + T_A` evaluated at gap 0 on the cells
    `2^p · L`.

`ν` never increases **[P]**; within `ν ≥ 1` a run does at most one leftward
erase, one fill and one sweep before `ν` drops; for halting configurations with
`ν = 0`, `T` is the **exact** number of remaining steps **[N: 10,571
configurations up to span 7, 0 mismatches]**.

**Growth.** `T < 2^(span+2)`; the other entries are at most the span.

**Tested [N]** with `python3 m2.py rank 0 7`: every configuration outside `N'`
of span 1..7 (99,218 configurations, 94,237 steps) plus the runs from
`B:[2]2^k 1`, `k ≤ 8` (1,470,848 steps in total); 0 violations.

### 3.4 Ingredients

- **Exponential weights by position**, base 2, measured from a marker on the
  *right* and summed over cells on the *left*: `Σ 2^(i) · 2^(j+1)`, a product of
  a left sum and a right factor.
- Cut-off at the first 0 on the left and anchoring at the first 1 on the right
  (regular class dependence).
- One lexicographic level above it (`ν`) for the polynomial pre-phase, which is
  where the count comparison lives.

**Exponential weights cannot be avoided here [P].** The run from
`B:[2]2^(k−1)1` stays within `2k+2` cells and takes more than `4^k` steps. A
rank into lexicographic ℕ^d whose entries are bounded by a polynomial `p` of
the span takes at most `(p(2k+2)+1)^d` values on that run. Same argument for M4
and M5. M1 escapes it only because its tape grows.

## 4. M4 = `1LA1RB---_1LB2LA0RB` and M5 = `1LA---2RB_1LB2LA0RB`

M4: `A0→1LA  A1→1RB  A2→halt  B0→1LB  B1→2LA  B2→0RB`
M5: `A0→1LA  A1→halt  A2→2RB  B0→1LB  B1→2LA  B2→0RB`

### 4.1 How they compute

M4 **[P]**. A on a 1 (the **pivot**) steps right as B. B erases 2s rightwards;
on the first 1 it writes 2 and A walks back over the blanks writing 1s to the
pivot. That is a binary increment of the block right of the pivot, least
significant bit next to the pivot, `2 = 1`, `1 = 0`. When B reaches a 0 instead
(overflow) it writes 1, walks back writing 1s, turns the pivot into 2 and A
moves one cell left: a 0 there is overwritten with 1 and skipped, a 1 is the
next pivot, a 2 halts. Each pivot costs a full count of a counter that is two
cells wider than the last. From `A:2 1^k [1]`: `Θ(4^k)` steps on `2k+3` cells.

M5 is the same with pivot symbol 2 and halting symbol 1; on overflow B erases
the pivot, sets the first counter cell, and A rewrites the pivot cell as 1.

### 4.2 Halting sets (regular)

M4. Left classes of `L`: `c0` no 2; `c1` `L ∈ 0* 2 {0,1}*`; `c2` everything
else containing a 2 (two 2s, or a 1 nearer than the first 2). Right classes:
`r1` `R ∈ 2*1…`, `r0` otherwise.

> Halts iff `c2`; or `c1` and (state A, or B on 1, or B on 2 with `r1`); or
> `c0` and A on 2.

M5: identical with the roles of 1 and 2 on the left exchanged (`c1` is
`0* 1 {0,2}*`, and `c0` halts only for A on 1).

Checked **[N]** with `python3 m45.py 9`: 249,318 configurations each, spans
1..9; longest halters 87,359 and 87,347 steps; no predicted non-halter halts
within 100,000; closure violations 0. Since the sets are unions of 3 × 2 Mitm
classes and every class transition occurs at small span, the closure check is
in effect the Mitm check; the non-halting half is a certificate the existing
checker can take.

### 4.3 Rank

One natural number, on the halting set. For M4:

- A on 2: `Φ = 1`.
- A on 1: `Φ = K(R) + G(|R| + 2, L)`.
- every other configuration: `Φ(c) = 1 + Φ(step c)`. This unfolds within one
  sweep right and one sweep left to one of the two lines above (A walking left
  over blanks, B erasing rightwards, B walking back), so it is a finite case
  split with closed forms, e.g. A on 0 with `d` more blanks and then `y` on the left:
  `Φ = d + 1 + Φ_A(y, right side 1^(d+1)·R)`.

with `i₀` = index (from 0) of the first 0 of `R`, `|R|` = length of `R` up to
its last nonblank cell, and

- `K(R) = Σ_{i < i₀, R_i = 1} (2^(i+2) − 2) + 2i₀ + 3` — the exact time until A
  stands left of the pivot **[P]**;
- `G(m, x) = 1 + Σ_j c_j` over the cells `x_1, x_2, …` before the first 2 of
  `x`, where a 0 costs `c_j = 1` and raises `m` by 1, and a 1 costs
  `c_j = 4·2^m` and raises `m` by 2. Equivalently
  `G = 1 + #0 + 2^m · S(x)` with the Horner recursion `S(0x') = 2S(x')`,
  `S(1x') = 4 + 4S(x')`, `S(2…) = 0`.

M5: pivot symbol 2, halting symbol 1, `K` ends in `+ 2i₀ + 5`, a future pivot
costs `4·2^m + 2`.

`Φ` is exact inside the current counter round and a geometric upper bound on
the rounds still to come. The only step where it is not "minus one by
definition" is A leaving the pivot, where the bound `K(R') ≤ 4·2^(|R'|) − 1`
with `|R'| ≤ |R| + 2` closes the induction **[P sketch]**.

**Growth.** `Φ < 2^(|R| + |L| + #pivots + 4)`. It is tight: on `A:2 1^k [1]`,
`k = 1..8`, `Φ` is 20, 84, 340, 1364, 5460, 21844, 87380, 349524 against true
times 17, 78, 331, 1352, 5445, 21826, 87359, 349500 **[N]**.

**Tested [N]** with `python3 m45rank.py 8`: every halting configuration of span
1..8 plus the slowest family to `k = 8`; M4 611,770 steps, M5 613,385 steps;
0 violations.

### 4.4 Ingredients

- Exponential weights on the right (`2^(i+2) − 2` per pending counter bit).
- Exponential weights on the left with a **symbol-dependent base** (×2 per
  blank, ×4 per pivot symbol), cut at the first halting symbol.
- Their **product** `2^(|R|+2) · S(L)`: the rank is bilinear in a left vector
  and a right vector, not a sum of one-sided position weights.
- An invariant relating two right-side quantities (`K ≤ 4·2^|R| − 1`).
- No lexicographic level.

**The exact halting time is probably not usable as the rank [C].** The cost of
the `j`-th future pivot is `2^(position of the j-th blank on the right)`, and
those functions of `R` are linearly independent, so the exact time is not a
two-sided weighted automaton of finite dimension. Consistently, the Hankel rank
of the exact time in the span ≤ 8 data keeps growing (`hankel.py`, up to 10 at
word lengths 4 and 3) — small matrices, so a hint only. An upper bound is what
has finite description.

## 5. The rest (partial)

### M6 = `1LA0RB1LB_2RA0RA---`

M1 with the two erase transitions swapping state (`A1→0RB`, `B1→0RA`), so the
state after erasing a run of 1s is its parity. Same runner-and-target picture,
same exponential tape (`A:21[1]` ends as `[2]1^16`), slowest runs growing
roughly ×4.6 to ×4.9 per two cells. `#2 + [B]` is **not** conserved.

> **Not regular [P].** `A: 1^u [0] 0^v 2 2` halts iff `v < u`.

Each round erases one left 1: A writes `2i+1` ones, erases the 1 (now B), and
erases the `2i+1` ones back, an odd number, so it is A again at the next cell.
With ones left over, `0[2]2` in state A halts in four steps; otherwise A stands
on a 0 with a blank left side. Grid for `u, v ≤ 12` in `grid.py` **[N]**.

Not obtained: the full halting set (Nerode count reaches 36 at depth (4,3), so
parities of gaps enter as well as counts) and a rank. Expectation **[C]**: the
M1 rank with parity-refined classes.

### M3 = `1LB---2RA_1RA2LB1RB`

B sweeps left turning 1s into 2s and right turning 2s into 1s; A skips 2s
rightwards and halts on a 1. From `B:1 0^k [1]` the final span is `2^(k+2) + 3`
and the time grows ×4 per cell (67, 212, 757, 2870, 11191, 44216, 175801,
701114 for `k = 1..8`) **[N]**.

> **Not regular [N].** For odd `u`, `B: 2^u [1] 0^v 1` halts iff `v` is odd or
> `v ≥ u`.

Checked for odd `u ≤ 11`, `v ≤ 14` (`m3fam.py`): the halters stop within 313
steps, the others do not stop within 10⁸. `utmost closed --side left
--experiments 2` certifies `B:2[1]1`, `B:222[1]1`, `B:222[1]001`,
`B:22222[1]001` as non-halting; no learned side up to `--experiments 3`
contains `B:22222[1]00001`, which is what a non-regular set looks like from
that tool. Mechanism not worked out; no halting set, no rank.

### `---0LB_1LC0LA_0LD0LC_1RD1RB` (4 states, 2 symbols)

From `B:[0]1^k 01`: 1174, 10083, 89300, 799345, 7181010, 64589759 steps for
`k = 2..7`, ratio → 9, with sweeps that grow threefold per round (exponential
space), ending in an alternating A/B erase whose parity decides the halt, on an
empty tape. Nerode counts at span ≤ 8 are still growing (27 left classes), too
small a window for a verdict. Expectation **[C]**: M1-like, counts plus parity.

## 6. What a proof of the halting half has to contain

1. **For M1, M2, M3, M6: a different statement.** "Everything outside `N`
   halts" with regular `N` is unobtainable. Two ways out:
   - *Attractor*: regular closed halt-free `N'`, and a rank on `¬N'` with
     "every step from `¬N'` halts, enters `N'`, or lowers the rank". The decider
     is "run until halt or `N'`", total by well-founded recursion on the rank.
     The non-halting half stays a Mitm check. The rank has to be defined and
     decreasing on non-halting configurations that are still on their way to
     `N'`; the M1 and M2 ranks are.
   - *Counter invariant*: keep an exact `N`, but let the certificate carry an
     integer per side and a threshold (`z > u` for M1, `#2(w) ≤ a` for M2). The
     closure proof is then linear arithmetic per transition, not `decide` over
     classes. The exact sets of 2.2 and 3.2 pass the closure test to span 9.
2. **The regular skeleton.** Left and right automata that determine `N'`
   membership and which case of the rank applies (nearest/second-nearest 2;
   first 1 to the right; first 0 to the left; state and head symbol).
3. **Registers per side**, updated cell by cell by nonnegative integer affine
   maps: `+1`, reset, copy (M1); `×2`, `×4` (M2, M4, M5).
4. **Invariants on the registers** (`g ≥ 1`; `K ≤ 4·2^|R| − 1`), themselves
   inductive along cells.
5. **Per transition, neighbour symbol and class**: an inequality between
   polynomials in the registers saying the tuple drops lexicographically.
6. For the regular machines only: the exact-time identity is not available
   (4.4), so these are inequalities, not equalities.

## 7. Cross-machine conclusion

What each machine forced:

| | lexicographic levels | additive counts with reset | doubling weights | left × right product | attractor in place of exact `N` |
|---|---|---|---|---|---|
| M1 | 7 (essential: 2) | yes | no | no | yes |
| M2 | 3 | yes | yes (base 2) | yes | yes |
| M4, M5 | 1 | yes | yes (bases 2 and 4) | yes | no |

- **Doubling weights are necessary** for M2, M4, M5 under any rank of bounded
  lexicographic depth with polynomially bounded entries **[P]** (3.4). The only
  substitute is an ordinal of unbounded depth (compare the digit string, `ω^n`
  for `n` cells), which is the same information.
- **Lexicographic depth without doubling suffices** where space is exponential
  (M1; expected for M3, M6 and the `(4,2)` machine **[C]**).
- **Whether doubling weights alone suffice** — one ℕ-valued two-sided weighted
  automaton for all of `¬N'` with no lexicographic level — I did not settle.
  M4 and M5 show it for the regular machines. For M1 and M2 the levels I used
  sit on the polynomial phases where the count comparison happens; they might be
  absorbed by larger weights, or not **[open]**.

So the smallest family I can vouch for, because every machine treated here has
a tested rank in it:

> a lexicographic tuple (length ≤ 7 here) of values `λ(L) · H[class, q, s] ·
> ρ(R)`, where `λ` and `ρ` are vectors of natural numbers computed cell by cell
> by matrices with entries in {0, 1, 2, 4} chosen by (side-automaton state,
> symbol); defined on the complement of a regular attractor; checked by one
> polynomial inequality per (transition, neighbour symbol, class) under
> inductive register invariants.

Lexicographic tuples of counts alone miss M2, M4, M5. A single weighted
automaton without levels is unproven for M1 and M2. Exact step counts miss M4
and M5.

**Negative results looked for.** Non-regular halting sets: found, four of six.
A machine admitting no rank of a simple kind: none found; the two complete
non-regular cases have simple ranks once the attractor replaces the exact set.

## 8. Files and commands

All in this directory. The `cc` lines below build the simulators, and `mkdir data && ./gen.sh M1 1LA0RA1LB_2RA0RB--- 3000000 8` (likewise `M2` to `M6`) writes the halting times the scripts read (7 MB in all, not kept in the repo).

| File | Purpose |
|---|---|
| `tm.py`, `harness.py` | simulator, enumeration, the two checkers |
| `brute.c`, `brute2.c`, `gen.sh`, `data/` | brute force; halting times, spans 1..8 |
| `m1.py`, `m1_nonreg.py`, `m1_macro.py`, `m1_rank7.log` | M1 set, rank, family, macro count |
| `m2.py` | M2 set, rank, exact-time check |
| `m45.py`, `m45rank.py` | M4, M5 sets and ranks |
| `m3fam.py`, `m3look.py`, `grid.py` | M3 and M6 families |
| `nerode.py`, `classes.py`, `hankel.py`, `w42.py` | class growth, class tables, Hankel ranks, `(4,2)` look |

```bash
cc -O2 -o brute brute.c && cc -O2 -o brute2 brute2.c
python3 m1.py set 9      # ~20 s      python3 m1.py rank 0 7    # ~2 s
python3 m2.py set 9      # ~13 s      python3 m2.py rank 0 7    # ~5 s
python3 m45.py 9         # ~15 s      python3 m45rank.py 8      # ~10 s
python3 m1_nonreg.py; python3 m1_macro.py; python3 m3fam.py
python3 grid.py M6 'A:(1){u}[0](0){v}22' 12 12
python3 nerode.py M1     # likewise M2..M6
```

## 9. Limits of this report

- No argument here is formalized. **[P]** items are case analyses short enough
  to check by hand; the rank-decrease tables for M1 and M2 are sketches backed
  by exhaustive tests to span 7, not written-out proofs.
- Rank tests cover spans up to 7 (M1, M2) and 8 (M4, M5) plus the slowest
  families; halting-set tests cover spans up to 9.
- M3, M6 and the `(4,2)` machine have no halting-set description and no rank.
  M3's non-regularity rests on a numeric pattern and four certified instances.
- The span-9 non-halter cap for M1 (400,000) is below the longest span-9 halter
  (692,945); for those configurations non-halting rests on the closure check
  and the argument, not on the cap.
