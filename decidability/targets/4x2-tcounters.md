# (4, 2): the T-side counters M2 to M7, by hand (2026-12-28)

**Update.** M2 (#20) is now [decided in Lean](4x2-few6.md#3-20-m2-decided-by-a-two-state-cost-lean-2027-01-01)
by a leftward scan. The rightward growth questions below are separate.

One of about ten parallel lanes. The slice: the content lane's counters other
than M1 (`4x2-content.md` §1; M1 is the nested lane's, `4x2-nested.md`), M2
first. Probes in `../docket4x2/tcounters/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

Nothing Collatz-like on M2: its visits are a bouncer whose rounds move the
tape down a lexicographic order (section 3), with Fibonacci carries
(`110 -> 001`) at the far end; no residue-class round map.

## Log

### 1. M2's right visits as a recursion, checked [ran]

M2 `---1LB_0RC1RD_1RB0LC_1LA0LD`, right side (deeper = R). A visit `V(q, w)`
starts with the head entering the first cell of the right word `w` (near
cell first) in state `q` and ends when the head steps back left off it, or
halts, or escapes (`B`/`C` past the last 1 write `0101...` for ever). The
table is the same from above and below: `A0` halts, `A1 -> 1 up B`,
`B0 -> 0 down C`, `B1 -> 1 down D`, `C0 -> 1 down B`, `C1 -> 0 up C`,
`D0 -> 1 up A`, `D1 -> 0 up D`. Write `beta = V(B, .)`, `gamma = V(C, .)`.

- `D(0u) = (A, 1u)`, `D(1u) = (D, 0u)`; `gamma(1u) = (C, 0u)`;
  `beta(10y) = (B, 11y)`, `beta(1) = (B, 11)`, `beta(11y) = (D, 00y)`.
- `gamma(0x) = postC(beta x)`, `beta(0u) = postB(gamma u)`, where
  `postC(A, v) = (B, 1v)`, `postC(B, v) = beta(1v)`, `postC(C, v) = (C, 0v)`,
  `postC(D, v) = (D, 0v)` (the cell is 1, written by `C0`) and
  `postB(r, v) = V(r, 0v)` (the cell is 0), with `V(D, 0v) = (A, 1v)`.
- `beta` comes back only in `A`, `B`, `D`, with words starting `10`, `11`,
  `00`; `gamma` only in `B`, `C`, `D` (starting `11`, `0`, `0`). So no visit
  halts (`A` only ever returns into a cell holding 1).
- Unfolded: `beta(01y) = postC(beta(0y))`, and
  `beta(00x) = (A, 10v)` if `beta x = (D, v)`, `(A, 100y)` if
  `beta x = (B, 11y)`, `postC(beta(0v))` if `beta x = (A, v)`. The last case
  is the only nested one; through two more levels it reads
  `beta(0000x) = postC^2(beta(0000 z))` where `beta x = (D, 00z)`: the
  `D`-map `x -> z` feeds the next call, shifted two cells deeper. A
  McCarthy-91 shape, like M1's.
- Each cell process makes at most three sub-visits (`B` on 0: `gamma`, then
  `gamma` on a word starting with 1, which returns at once, then `beta`;
  `C` on 0: `beta`, then `D`; `B` on 1: `D`). So a visit runs for ever only
  if its tree is infinite, which by Konig needs unbounded depth, i.e. the
  word growing without bound.

`m2v.py` is this recursion; it equals the machine on every word to 13 cells
in `B`, `C`, `D` (49,149 visits, 0 mismatches).

### 2. The whole machine is at most two visits from the left frontier [hand]

With visits going right, the head moving left is a return. From any
configuration the cell process at the head is finite (at most three
sub-visits), so if every right visit ends, the head reaches the left
frontier (the blank left of everything) or halts or escapes. At the left
frontier, arriving in `A` halts, `D` halts two steps later, and `B` / `C`
run `beta(0w)` / `gamma(0w)` on the whole tape `w`. From the return words of
section 1: `B` arriving comes back `A` or `D` (halt) or `B` on `11y`, and
`beta(011y) = postC^2(beta(0y))` comes back `D` (halt); `C` arriving comes
back `D` (halt) or `B` on `110z`, and `beta(0110z) = postC^2(beta(00z))`
comes back `D`. So every run is at most two frontier visits, and **M2 is
decided by "run until it halts or a `B`/`C` is on the blank right of
everything" as soon as every right visit ends.** (Random runs of up to 24
cells: 12,020 halt, 7,980 escape, none else, at most 323 steps.)

### 3. A visit is a bouncer whose rounds fall in lexicographic order [hand, ran]

`rounds.py` macro-steps a visit (equal to `m2v.py` on every word to 14 cells
in every state):

- **Right sweep** in `B`/`C` from the cell after the last bounce: `B` on 0
  goes on as `C`, `C` on 0 writes 1 and goes on as `B`, `C` on 1 swaps it
  with the 0 behind (`01 -> 10`) and goes on as `C`, `B` on 1 at `i` turns:
  `(i-1, i, i+1) := (0, 0, not c_{i+1})`, and `D` starts at `i - 2`. Past the
  last 1 in `B` or `C`: escape.
- **Left sweep** `D`: 1 becomes 0 and `D` goes on; at a 0 at `p`, with
  `(c_{p-2}, c_{p-1})`: `(1, 1)` is a carry `110 -> 001` and `D` goes on at
  `p - 3`; `(0, 1)` is a bounce `010 -> 110` and `C` sweeps right from
  `p + 1`; `(_, 0)` would halt but never happens inside a visit.
- Off the top: `D` returns `D`, the `D`-cell at 0 returns `A`, at 1 returns
  `B`.

**Lemma [hand].** Between two bounces, the leftmost cell whose value changed
went from 0 to 1. (A bounce at `p'` changes only `c_{p'-2}`, 0 to 1, left of
everything else the round touched; or the round's leftmost change is the
right sweep's first step, `C` writing 1 on the 0 the last bounce left at
`p + 1`, which the left sweep can't reach.) So the tape, read near end
first with 0 above 1, falls strictly at every round.

That order isn't well founded (`1, 11, 111, ...` falls), but on words of
bounded length it is finite: a visit whose tape stays within `G` cells has
at most `2^(G+1)` rounds. **So a right visit runs for ever only if its tape
grows without bound, and then every prefix eventually freezes and the
bouncer drifts right for ever.** What's missing is a bound on growth, of any
size.

### 4. Growth is unbounded but slow [ran]

Most cells past the input's far end a visit writes a 1 on, over every word
of `n` cells (`maxL.c`): 1 at 4 to 8 cells, 2 at 9 to 15, 3 at 16 to 22.
Random structured words (`rndg.c`): 4 at 60 cells, nothing more at 150. At
the far end the growth is Fibonacci carrying (`110 -> 001` moves value
outward, `F_k + F_{k+1} = F_{k+2}`), and on `0^k t` families the output's
Fibonacci value over the input's converges as `k` grows (3.4555 on `1101`,
2.3768 on `1001`), so each family's growth is bounded and the far end
freezes; the growth of the family `0^k 1101` is 3 from `k = 13` on. The max
of `Z(out)/Z(in)` over all words still rises with length (2.14 at 12 cells,
3.43 at 18), as it must. Nothing simple pays for growth per round: no
combination of length, ones, 1-runs, the near cell, or 2- and 3-pattern
counts is non-increasing over rounds (`lpround*.py`, LPs, to 11 cells).

### 5. The nesting as one chain, and growth is additive along it [hand, ran]

Write `f(x) = beta(00x)` (a `B` visit on a word starting `00`). From
section 1, every `B` visit is a base case or comes down to `f`:
`beta(1 0 y)`, `beta(1)`, `beta(11y)` are base cases, `beta(0 1^k)` escapes,
`beta(0 1^k 0 x) = postC^k(f(x))` for `k >= 1`, and `beta(00x) = f(x)`. And
`f` itself:

- `f(x) = (A, 10v)` if `beta x = (D, v)`, `(A, 100y)` if `beta x = (B, 11y)`;
- `f(00x') = postC^2(f(u))` if `f(x') = (A, 10u)`.

`postC` returns only `B` or `D`, so **`f(x)` is `A`-type exactly when `x`
isn't `00x'` with `f(x')` `A`-type**: down `x, x[2:], x[4:], ...` while the
word starts `00`, the types alternate. The only nested call is the second
line, and in cells it is a chain: `f(w_0)` with `w_j = 00 w_j'`, inner call
`f(w_j') = (A, 10 w_{j+1})`, next `f(w_{j+1})`, each step two cells
deeper, the inner call `f(w_j')` sitting where `f(w_{j+1})` then runs. With
`h_j` the growth of the inner call (stripped lengths),

    |w_{j+1}| = |w_j| + h_j - 2,    growth f(w_0) = h_0 + ... + h_{J-1} + growth f(w_J),

and the far end moves by `h_j` at each step while the call moves 2 deeper.
Growth is additive along chains and passes unchanged through `A`-type calls
(their growth is that of a call further in), so every unit of growth is a
base `beta(1) = (B, 11)`: a `B` arriving on the last 1 (section 3's turn
at the far end).

**What termination needs.** By strong induction on the call's length, a
chain's inner calls are shorter than the chain's call as long as
`|w_j| < |w_0| + 2`, i.e. every partial sum of `h_i - 2` is at most 1; and
the chain ends if `h` averages under 2 (then `|w_j|` falls; a bounded
chain that didn't end would cycle). The terminal
call `f(w_J)` is then either a base case, an `A`-type call that reads a call
shorter than `w_0` (`w_J = 0 1^k 0 x''`), or the inner call already made. So
**M2's right visits all end if, along every chain, `h_j <= 3` and a step
with `h_j >= 2` is followed by one with `h_j + h_{j+1} <= 3` (or the
end).** Then the steps split into pairs and singles each with `h - 2`
summing to at most -1, so `|w_j|` falls at least every two steps, the chain
is at most `2|w_0| + 2` long, and no partial sum passes +1. (A 3 then a 1
would not do: `|w|` could hold steady.) That
holds on every chain from every word to 16 cells (`chain.py`: `h` in
{-3, -2, 0, 1, 2}; pairs after a 2 are (2,0) only) and on 24,000 random
words of 10 to 120 cells (`chainrnd.py`: `h` up to 3, pairs after 2 or 3
are (2,0), (2,1), (3,0); the worst partial sum of `h - 2` is +1, from a
3 then a 0). [open: a proof]

**Why it holds, as far as the data says.** The steps with `h = 2` take a far
end `...1101` (or `111101`, `1101101`, `1001101`) to `...1001001` or
`...100100101`: the far end is fuel, and growth leaves it in the sparse
`(100)*` form, on which the next inner calls grow by 0. A sweep in `C`
through `(100)^k` runs off the end (escape) and one in `B` turns at the
first 1, so a `(100)*` far end can't be reached in `B` on its last 1. A
proof would be a far-end potential: a function of the last few cells that
growth pays for. Its shape is a finite-window argument about which phase the
sweeps reach the far end in, with the bulk of the tape entering only through
how often they do; I didn't get it to close.

### 6. Where M2 stands, and M3 to M7 [hand, read]

M2 is not decided. Reduced, by hand: the whole machine halts or escapes from
every configuration once every right visit ends (section 2); a right visit
ends iff its growth is bounded (section 3's lex lemma); and that comes down
to section 5's pair condition, checked to 16 cells and on random words to
120. The existing exempt rank (main's `4x2-nt-exempt.tsv`, both frontiers
exempt) needs exactly this as its `hE`. The value lane's weights
(`4x2-value.md` §5) fit M2's real calls to 16 cells but no table-class
ExtentLex passes; what they say is needed, "a bound on consecutive sub-visits
jointly", is section 5's pair condition.

M2 nests like M1 (a McCarthy-91 chain, the outer call on the inner call's
output). So, on the content lane's recursions (`4x2-content.md` §2), do the
other five: M3 (`A(1w) = phi(D(B w))` when `B w` tops 0, `D(0w)` likewise
with `A`), M5 (`D(1w) = B(1 u)` with `u` from `B w`, then `D` on `B`'s
output), M6 (`A(1w) = phi(A(B w))` when `B w` tops 1), M7
(`c1(D, u) = c0(A u)`: `A` on `B`'s output) and M4 (four return states,
`A(1w) = c1(B w)`). None has M2's simpler shape, so per the brief they're
noted here and not forced.

Things that might carry over: section 3's lex lemma came from writing the
visit as a bouncer (right sweep, turn, left sweep with carries and one
bounce rule) and asking which cell a round changes first. The S-counters
(M1, M3, M5, M6, M7) are also sweeps; whether their rounds fall in some
lexicographic order is a short probe each (`lexchk.py` is the pattern), and
on any one where they do, termination reduces to a growth bound the same way.

## Dead ends

- Fibonacci value as a measure: `val(0 Dout) < val(000u)` holds to 17
  cells and fails at 18 (`gamma(0^14 1101) = (D, 0^5 (100)^5 1)`). The
  visits don't respect value either: words of equal Fibonacci value go to
  different values (424 of 608 values to 12 cells, `zval.py`).
- Count of 0s: changes by up to +13 in one visit.
- Linear round potentials (length, ones, runs, near cell, 2- and 3-pattern
  counts; `lpq.py`, `lpround*.py`): infeasible, or only the identity
  `L - #1 - #0 = const`.
- Linear measures on call edges (`lpcall2.py`, `edgechk.c`): found at 14
  cells (`2 len + 2 #01 - 4 #10 - isB`) and at 16 (different), each failing
  one size up; not a general measure.

## Probes (`../docket4x2/tcounters/`)

`m2v.py` the visit recursion and a direct simulator (checked against each
other); `m2sim.py` whole-machine random runs; `rounds.py` / `rounds2.py`
the bouncer, checked equal to `m2v.py`; `lexchk.py` the lex lemma, all words
to 14 cells (1,833 bounce pairs, every one 0 -> 1); `growlc.py`,
`growev.py` growth rounds and the tape at each growth event; `chain.py`,
`chainrnd.py` section 5; `fibval.py`, `zval.py` Fibonacci value;
`maxL.c`, `rndg.c`, `maxg.c` growth maxima; `dmap.py`, `dorbit*.py`,
`nestcall.py`, `tgrowth.py`, `farend.py` the D-map form of the chain;
`lpq.py`, `lpround*.py`, `lpcall*.py`, `calledges.py`, `edgechk.c` the dead
LPs.

## M2, second lane (2026-12-28 night)

Probes added under `../docket4x2/tcounters/`, prefixed `m2`: `m2mac.py`
(the visit in block form below, equal to `m2v.py` on every word to 14 cells
in `B`, `C`, `D`), `m2F.py` (the closed recursion of 7.2, equal to the
machine's `beta(00x)` on every `x` to 16 cells), `m2ch.py`, `m2Ft.py`,
`m2chrnd.py` (chains and leaf logs under that recursion); later `m2maxL.c`
(7.6), `m2partr.py` (run lengths right of each bounce, 7.4), `m2rlview.py`
(nest edges in run lengths), `m2roundlp2.py` (7.8), `m2depth.py` and
`m2slack.py` (7.9), with `m2mutest.py`'s random word generator.

### 7.1 The right sweep pairs zeros [hand, ran]

After a bounce at `s` (`c_{s-2} c_{s-1} c_s = 1 1 0`) the sweep is `B` at `s`
reading 0. Reading `B` as the start of a block, a sweep is a parse into
blocks `0 1^k 0 -> 1^k 0 1` (`B` on 0 goes on as `C`; `C` shifts a run of 1s
one cell left and writes 1 on the next 0). In zeros: pair the zeros from `s`
on, `(z1, z2), (z3, z4), ...`; each pair becomes one zero at `z_{2j} - 1`, all
else in between becomes 1, and the sweep goes on while `z_{2j+1} = z_{2j} + 1`.
At the first `j` with a gap, `B` stands on a 1 at `i = z_{2j} + 1` and turns.
Every left sweep starts on a 0 (the last block's zero at `i - 2`), and the
cell left of it always holds 1, so `A` never halts inside a visit (section 1).
Through the fresh region (1-runs with single zeros between), the left sweep
turns each run of length >= 2 followed by its zero, `1^r 0`, into `0^r 1`,
and bounces at the first run of length 1.

### 7.2 The whole visit is one recursion on one function [hand, ran]

With `F(x) = beta(00x)` (section 5's `f`) and words near-first, stripped:

    F(e)        = escape            F(0 1^k)      = escape  (k >= 1)
    F(1)        = (A, 1001)         F(0 1^k 0 x)  = (A, 10 0^k F(x))   (k >= 1)
    F(10y)      = (A, 1001y)        F(00x)        = (A, 10 F(x))        if F(x) is D-type
    F(11y)      = (A, 1000y)        F(00x)        = (D, 00 F(u))        if F(x) = (A, 10u)

(writing `F(x)` for its word where it's a word). Derived from section 1 by
`postC^2(A, v) = postC^2(D, v) = (D, 00v)` and `postC(B, 11y) = (D, 001y)`;
the case `F(0 1^k 0 x)` is uniform in `k` and in the type of `F(x)`. Every
`beta` and `gamma` visit is a base case or `postC^k` of an `F` (section 5), so
M2's right visits all end iff `F` terminates on every word. `m2F.py` checks
it against the machine on every word to 16 cells (0 mismatches).

Consequences:

- **The parse.** `F` reads `x` left to right as tokens `00` and `0 1^k 0`
  until a token boundary meets a 1 (the leaf) or the word runs out inside a
  token (escape). In run lengths `x = 0^{a1} 1^{b1} 0^{a2} 1^{b2} ...`, the
  parse passes 1-run 1 iff `a1` is odd and 1-run `j >= 2` iff `aj` is even;
  the leaf is the first 1-run not passed, and the call escapes iff every run
  is passed. Types: `A` at the leaf and before every `0 1^k 0` token, flipping
  at each `00`, so inside a zero run the `00` tokens nest at the first,
  third, ... from the right.
- **Growth is a count of landings.** With `G(x) = |F(x)| - |x|`: `G(1) = 3`,
  `G(11) = -1`, other leaves 2, tokens pass `G` through, and a nest has
  `G(00x) = G(x) + G(u) - 2`. Unrolled over the computation tree,
  `G(x) - 2 = #(leaf calls F(1)) - 3 #(leaf calls F(11))`: every unit of
  growth is a call whose parse lands on the word's last cell, a lone 1.
- **The chain** is `u_0 = y`, `u_{j+1} = F(x_j)[2:]` while `u_j = 00 x_j`
  with `F(x_j)` A-type, `|u_{j+1}| = |u_j| + G(x_j) - 4`, and
  `F(y) = (00)^J F(u_J)`. Section 5's `h_j` is `G(x_j) - 2`.

### 7.3 Section 5's pair condition is false at 140 cells [ran]

`G` is unbounded: max `G` is 3 to 6 cells, 4 to 14, 5 to at least 20, and
random search finds `G = 6` (`0^7 1 0^4 111 0 1 0 1 0^8 11 0 1`, 31 cells,
D-type: three landings from the far `1101` and one from the `111.1.1` group).
On chains (`m2chrnd.py 2 200 20000`) one random word of 142 cells has a chain
step with `G = 6` (`h = 4`), so `|u_1| = |u_0| + 2`:

    y = ..........1.111...1111.......1............1111.............11......11......11.....1111..11111.1111..111.11....11111.......11.1......11....1..1

The chain ends there (`u_1 = 00x'` with `F(x')` D-type), so the visit ends,
but `F(y)` then needs `F(x')` with `|x'| = |y|`: strong induction on length,
with or without the pair condition, doesn't cover it. So no bound on `h`
makes the chain argument close; the measure has to see more than length.
[dead: section 5's condition as the route]

### 7.4 What the rounds look like in run lengths [ran, hand]

Writing the tape right of each bounce as zero-run lengths (single 1s
between unless marked), `0^41 1101` runs (`partr.py`-style trace):

    6 2 2 2 2 2 1 2 2 1 2 2      first run even: the sweep turns at once
    3 1 2 2 2 2 1 2 2 1 2 2      stops at the odd run 1
    4 3 2 2 1 2 2 2 1 2 2 1 2 2  bounce has moved left into the counter
    3 2 2 2 1 2 2 2 1 2 2 1 2 2
    6 2 2 2 2 2 1 2 2 1 2 2 1 2 2

- **Duality** [hand]: a round turns the `k`-values of its swept blocks (the
  1-runs between paired zeros) into zero runs. Right of the new bounce the
  region is zero runs `2 + k_{j+1}, 1 + k_{j+2}, ..., 1 + k_m, 2` separated
  by single 1s, where `j` is the last block with `k = 0`. On single-1 input
  every `k` is 0 or 1, so a long round leaves `000 (100)*`: the **sea**.
- **The sea is a conveyor**: `F(0 (100)^n T) = (100)^n F(0T)`, no nests;
  a parse entering it in the passing phase crosses it, one entering in the
  other phase stops at its first 1 and plants a defect (`F((100)^n T) =
  (100)(10)(100)^{n-1} T`).
- **Defects shield the far end**: a parse stops at the first odd interior
  zero run. On `0^k t` families every 3-4 rounds (4 cells of the near
  counter) plant a new defect a few runs left of the last, so after the
  first few pulses nothing reaches the far end again; that is why growth
  saturates (`G(0^k 1101) = 5` for every large odd `k`).
- **After a landing no call may reach the far end** until a leaf at the
  second-to-last 1 makes the last zero run odd again: a landing leaves last
  run 2, and a parse that reaches an even last run escapes.

### 7.5 Measures tried on the recursion of 7.2 [ran, dead]

For a termination proof of `F` by well-founded induction the measure has to
fall on the three call edges (`00x -> x`, `0 1^k 0 x -> x`, and the nest
`00x -> u`). All of these fail on random words of 100-1500 cells:

- linear window counts (LP over observed edges, `K = 2..5`): feasible on
  every bounded data set (`#00 + 2 #1`, i.e. `|w| + #11`, to 18 cells), each
  failing a few sizes up; the minimal failure for `5|w| + 7 #11 + #(isolated
  0)` is `x = 0^18 1001`, whose nest makes a final `11` from `101`;
- run-length and far-end one-hot features, same story;
- lexicographic pairs `(#1-runs, |w|)`, `(#1, |w|)`, `(#0, |w|)`,
  `(#11 + #isolated 0, |w|)`, `(#0-runs, |w|)`;
- a conserved fuel: landings `L(x) = G(x) - 2` obey `L <= 1 + #1-runs(x)`
  on every word tested (exhaustive to 18, 4,500 random to 300; 7.9 has it
  to more cells), but `L + fuel(F(x)) - fuel(x)` reaches 3 (fuel is made at
  the far end, e.g. `0^12 1001`). The other bound I had,
  `L <= 1 + #11 + #isolated-0`, is false one cell past my exhaustive range:
  `x = 0^3 1 0^11 1 0^2 1` (19 cells, no `11`, no isolated 0) has `L = 2`
  (7.9).

**What an infinite computation needs** [hand]: along an infinite call path
the depth rises by at least 2 per step while the far end moves only by the
landings of the left siblings, so those siblings would have to land at
least twice per nest step on average, for ever. That is the target any
proof has to refute.

### 7.6 Every visit to 34 cells ends, and growth is not slow [ran]

`m2maxL.c` (section 4's `maxL.c`, hash-sharded) runs `B` and `C` visits on
every word of `n` cells with no step bound, so finishing is a termination
census as well as a growth count. Every visit to 34 cells ends (to 30 on the
Mac, 28 to 34 on jobe, six processes at nice 12, about 30 minutes; 35 would
take another 20). Most cells past the input's far end a visit writes a 1 on,
first reached at (and still 5 at 33 and 34):

    growth   1   2   3   4   5
    n        3   9  16  25  32

Section 4's "3 at 16 to 22" holds, and the steps after it are 9 and 7 cells,
so over this range the extremal growth is closer to `n / 7` than to `log n`.
The extremal words share a shape, `0^5 1 0^4 ...` then a long 1-run and
`01`/`1101` at the far end (`0^5 1 0^4 1^5 0^6 1101` at 25, six words of
the form `0^5 1 0^4 ... 1^6 0 1` at 32, and words ending `1^5 0 1 0 1^5 0 1`
at 34), and every one printed from 16 cells on ends in an escape: the visit
grows as far as it can and then runs off the far end. So `F`
terminates on every word to 32 cells, and an `N`-cycle (7.8) needs a window
of at least 33.

### 7.7 The round after a landing never lands [hand]

Take a round whose leaf lands (`F(1)` on the last cell), and the rightmost
nest of its parse, the `00` token where the next round starts. Right of
that nest every type is `A`, so any `00` token there would be a nest itself;
the region is all `0 1^k 0` tokens, `0 1^{k_1} 0 0 1^{k_2} 0 ... 0 1^{k_s} 0`
then the lone 1. Its output is `1 0^{k_1+1} 1 0^{k_2+1} ... 1 0^{k_s+1} 1001`,
and the next round parses it from the third cell:
`w' = 0^{k_1} 1 0^{k_2+1} 1 ... 1 0^{k_s+1} 1 0 0 1` (or `01`, an escape, if
`s = 0`). Its last zero run is 2, even, so a parse that gets that far passes
the last 1 and escapes; the next round stops short of the far end or ends
the visit. Two landings always have at least one round between them, and
that round has to change the far end's last zero run (a leaf at the second
to last 1, `1001 -> 100101`). It also shows the only way through a region
twice without a nest: the pass after a landing needs all `k_j` odd, and a second
nest-free pass needs all `k_j = 1`, the sea `0 (100)^*`, which a pass leaves
unchanged.

### 7.8 What a visit that runs for ever needs [hand]

Let a word `w` have successors `N(w) = { F(x)[2:] : w = t_1 ... t_r 00 x }`,
over the token prefixes `t_1 ... t_r` of `w`'s parse, where `F(x)` is
finite and `A`-type. Every call of `F(w)` is either inside a finite `F(x)`
or on one path of nests, so (Konig) `F(w)` runs for ever iff there's an
infinite chain `w_0 = w, w_{j+1} in N(w_j)`, and `F` terminates everywhere
iff `N` is well founded. On such a chain the start moves right by at least
2 per step and the far end only by the landings of the finite `F(x_j)`, so
`|w_{j+1}| <= |w_j| + L(x_j) - 2`. Two cases:

- **Bounded window**: some `w_j` repeats, a cycle of `N`, which would be a
  translated cycler drifting into the blank. By 7.6 its window is at least
  33 cells.
- **Unbounded window**: landings average at least 2 per step for ever.

Section 3 already gives the frozen-prefix picture (every cell settles, the
bouncer drifts right). On the chain it reads: once the chain has passed a
nest at `p`, nothing left of `p + 2` is touched again.

Measures tried in this view [ran, dead]: no round-level potential
`|w| + sum` of run-length features (zero runs, 1-runs, last two runs, up to
length 6) is non-increasing over rounds with each cell weighted positive
(`roundlp2.py`-style LP, 455 rounds), the same verdict as section 4's
pattern-count LPs.

### 7.9 Two bounds that would close M2, and a second read [ran, read, open]

A consult with Gemini (`neon`, 2026-12-29, given `m2F.py` and 7.2-7.5)
came back with no proof, some obstructions and one conjecture. What I
checked myself is marked; the rest is its report.

- **Termination is a bound on the far end** [hand]. Every call starts at
  least 2 cells right of its caller (`p + 2` or `p + k + 2`), so if the last
  1 stays left of `M` the call tree has depth at most `M / 2` and at most
  `2^{M/2 + 1}` calls. The same as section 3's lex argument, with no machine.
- **Lifting `G` by one** [ran, mine]: for `u = 0^{a_1} 1 0^{a_2} 1 ... 0^{a_m}
  1 00 1` (`a_1 >= 1`, other `a_j >= 2`), `lift(u) = 00 (0 1^{a_1} 0)
  (0 1^{a_2 - 1} 0) ... (0 1^{a_m - 1} 0) 1` is one cell longer with
  `F(lift(u)) = (D, 00 F(u))`, so `G` goes up by one. On a 119-cell word with
  `G = 6` (zero runs `4 17 9 8 4 17 4 3 13 3 16 6 2`, single 1s) it gives
  `G = 7` at 120 cells, and `0000 lift(...)` has a nest `124 -> 127`: one
  nest step can grow the word by 3. The lift doesn't iterate (its output has
  `11`s).
- **Window measures are dead by certificate** [read]: an exact nonnegative
  combination of three nest edges (lengths `3 -> 2`, `22 -> 22`, `84 -> 85`)
  cancels every count of width at most 2, and one of five edges cancels every
  count of width at most 3, so no linear measure in those counts falls on
  all nests, with or without positivity. Any `sum c_j r^j` over the 1s
  (any `r > 0`) fails on the single nest `0^15 1101 -> 0000 (100)^5 1`.
- **`L <= 1 + #11 + #isolated-0` is false** [ran, mine]: `0^3 1 0^11 1 0^2 1`
  (19 cells) has `L = 2` with neither (7.5 corrected).

**Conjecture C1 (growth is paid by 1-runs).** A `B` or `C` visit on `w`
never writes a 1 more than `1 + #1-runs(w)` cells past `w`'s far end. [ran]
Exhaustive to 34 cells (`m2maxL.c` prints the max of growth minus 1-runs;
it is 1 at every length from 17 to 34). The excess 1 first appears at 17 cells, on
`0^13 1101`, and later on words ending `1101`, `1^r 01` or `1^r 001` after
a long zero run; every extremal word of 7.6 has growth equal to its 1-run
count. C1 with section 3 decides M2: the visit lives on `|w| + 1 + #1-runs(w)` cells and falls in
lex order. It isn't a per-round potential: `|w| + #1-runs` rises in a third
of rounds.

**Conjecture C2 (Gemini's: depth is at most half the length).** Every path
of `F(x)`'s call tree has at most `ceil(|x| / 2) - 1` calls above its leaf,
the depth of the bare chain `0^{|x|-1} 1`. [ran: exhaustive to 17 here, 18 in
the consult, and a beam search to 160 there.] Writing `d` for depth and
`s(w) = |w| - 2 d(w) - 1` for the slack, C2 says `s >= 0`, and in
`F(00y) = (D, 00 F(u))` the slack is `min(s(y), s(u) - L(y))`, while a token
`0 1^k 0` adds `k`. So C2 reads: along every path, the nests' landings are
paid for by the 1s of the `0 1^k 0` tokens the path passes (the sea's
`0 1 0` pays 1 each). The only step an induction on length can't do is
`s(u) >= L(y)` for `F(y) = 10u` with `L(y) >= 1`; it holds on every `y` to
16 cells, with no relation between `s(u)` and `s(y)` (their difference
ranges over `-14 .. 10`), so a proof has to describe the outputs `u`
themselves, McCarthy-91 style. It is tight (`s(u) = L(y)`) only on `y = 1`
and `y = 0 1^{2j} 0 1` (to 14 cells), and with `L(y) = 2` the slack to spare
is at least 1 (to 16 cells): the inequality has room everywhere but one
thin family, which looks like the place to start.

Also seen there [read]: growing nests (`L(y) >= 3`) never followed one
another on a path in any test, and two `L = 2` nests in a row do occur
(`00 0 1^5 0 00 1^6 000 1^6 01`, 28 cells).
