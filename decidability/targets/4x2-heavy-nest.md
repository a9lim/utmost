# The nest lane: #63 and #42 (heavy-nest, 2026-12-29)

**Update.** The left scan in [`4x2-steppot.md`](4x2-steppot.md) §14 reduces #63 to iteration of a three-letter transduction in Lean.

Lane notes, appended as I go. #63 `1LA1LB_0LC---_1LA0RD_0RC1RC` (frontier right, `C:.*[0]`),
#42 (isolated-0s group, frontier left). Route: `Utmost/WallReturn.lean` (`WallR`, `reaches_left_wall`)
over `Heavy/H63.lean`'s closed set and walkers. Tools in `../docket4x2/nest/`. (`WallReturn.lean`,
`Heavy/Depth.lean` and `H63.lean`'s walkers were removed on 2026-12-31 once #63 closed by scans;
git history has them.)

## 1. #63's excursion as one function `c` on binary words [ran, hand]

Wall at cell 0, word `w` at cells 1.. (blank beyond). `D` steps right keeping its cell, and `C`
on `1v` writes 0 and enters `D` at cell 2, so a `D` excursion from `v` is the `C` excursion from
`1v` with its first cell dropped (exit `B` iff that `C` excursion's word starts with 0, `A`
otherwise). So everything is the `C` excursion, a function `c` with:

- `c(0v) = 1v`
- `c(10v) = 11·c(v)`
- `c(11v) = 01·c(v)` if `c(v)` starts with 1
- `c(11v) = 111·c(w')` if `c(v) = 0w'`

exit state `A` iff `c(w)` starts with 1, `C` iff it starts with 0; never `B`, never a halt.
`nest/m63.py` checks this against the TM on every word up to 12 cells (16,382 excursions, all
entry states C, D): exact. As a loop on the tape (position `p` moves by tail calls):

```
c(p): if t[p]=0: t[p]=1; return
      if t[p+1]=0: t[p+1]=1; p+=2; loop
      c(p+2)                        -- the one non-tail call
      if t[p+2]=1: t[p]=0; return
      t[p+2]=1; p+=3; loop
```

The second case of `11` unfolds to `c(1111v) = 111·c(1·c(v))` (when `c(v)` starts with 1): the
nested call. `flag(1^k 0 r)` (output starts with 0) iff `k mod 4 ∈ {2,3}`, independent of `r`.

- **No length induction can work [hand].** Any `|c(v)| ≤ f(|v|)` proved by induction on length
  through the nested call needs `f(f(n)+1)+3 ≤ f(n+4)`, so `f(n) ≤ n + 2`; but `c(1^5)` has 9 cells.
- **Non-termination would need the head to run off to the right [hand]:** the liminf of the active
  position is visited at most twice by any one call (on entry and on the return of its one non-tail
  call), so an infinite run has a spine of pending frames going to infinity.

## 2. #63 in block form, and why it is hard [hand, ran]

On `(1|011)*` words in blocks `a = 1`, `b = 011` (`nest/m63.py` helpers), with `H(y) = aa·c(aa·y)`:

- `c(ε) = a`, `c(a) = aaa`, `c(b r) = aaa r`, `c(ab r) = aa·c(aa r)`, `c(aa r) = b x` if `c(r) = a x`,
  `aaa·c(aa y)` if `c(r) = b y`.
- `H(a^{2k} b r) = P_k·H^{⌈k/2⌉}(aa r)`, `H(a^{2k+1} b r) = P_k·H^{⌈k/2⌉}(a·c(aa r))`,
  `H(a^{2k}) = P_k·H^{⌈k/2⌉}(ε)`, `H(a^{2k+1}) = P_k·H^{⌈k/2⌉}(aa)`, with `P_k = aab` (k even), `aaa` (k odd).

So `H` on a word with leading `a`-run `L` iterates `H` about `L/4` times on the word behind the first
`b`: a fast-growing-hierarchy shape, but the outputs' leading runs merge into the caller's run (the
`aaa` prefix has no `b` after it), so neither the number of `b`s nor the length nor lexicographic
order (either end) falls along the nested calls. Polynomial interpretations of the TRS
`c(0x)→1x, c(10x)→11c(x), c(11x)→h(c(x)), h(1y)→011y, h(0y)→111c(y)` fail (linear `[c]` needs slope
`>2` from rule 2 and `<1` from the nested rule).

Growth is tame [ran]: `|c(w)| ≤ ~4.3|w|` on every family tried (single runs to 3,200 cells: 2.74|w|;
`[17]^60`: 4.28|w|), steps about `0.84 n²` on `1^n`, the head never past the output's last cell. No
runaway on any family, so no constructive break; the lemma looks true and its proof needs an ordinal-ish
measure I have not found.

**A frontier-side step potential exists for #63 [hand]:** base 2, weight 3 on a 0 and 0 on a 1, `κ =
(A 1, B 0, C −2, D −3)`, weights growing toward the frontier; every bracket is negative (A0 −3.5, A1 −1,
B0 −1, C0 −0.5, C1 −1, D0/D1 −1, in units of `2^p`). So `Heavy/Depth.lean`'s `exc_of_depth` applies:
a depth bound per excursion (not a constant) would do.

## 3. #63 reduced to the blank's orbit [hand, ran]

- **Everything rests on the blank [hand].** An infinite run of `c` has a call that never returns, at
  a position that goes to infinity (§1). So if every excursion past the word's last cell `E` comes
  back, the excursion on the word comes back. The region past `E` starts blank and only ever sees
  `C`/`D` entries, so `c` and `d` terminate on every word iff they terminate on every word reachable
  from the blank by `c` and `d` (the closure `S` of `ε`). For `WallR` that means `Lang` has to
  contain `S`. Nothing smaller is available, and the general statement is no harder.
- **The #40 block budget applies, and stops at the blank [hand].** Each visit to a cell sends at most
  two entries right (`C1` sends one `D`, `D1` sends a `C` and maybe a `D`, the other cases one or
  none). So `Orb (2N) u → Orb N (x :: u)` and strong induction on length cover every word *once the
  blank's orbit is known*. The blank is its own tail, and its orbit does not stay small (below).
  This is the reduction main suggested from `Heavy/H40.lean`. On #63 all the work is in the blank
  case, as heavy7 found on #62.
- **The blank's crossing sequences [ran]** (`τ`, entries one blank cell deeper; it is a function on
  every sequence seen, 24,630 pairs). From `C^20` the lengths go 20, 13, 18, 17, 22, 25, 29, …, 42
  at cell 14, then fall by exactly 1 per cell once the sequence is `(CD)^k`. In between, a defect
  zone (`CCDD` trains) drifts to the end of the sequence and dies there. No linear measure on factor
  counts (factors up to length 5, LP over all pairs seen) decreases under `τ`, and neither does
  (defects, length) lexicographically. `|τ σ| − |σ|` ranges from −6 to +15.
- **Fresh moments [ran].** In the stack form of `c` (frames at positions with `11` under them; a
  frame moves right by 2 on `10` and by 3 after a callee returns with flag 0), everything left of the
  active frame is 1 at all times. So when the head first reaches a fresh blank cell, the tape behind
  it is all 1s and the state is just the stack's gap sequence (how far each frame has moved). Read
  from the left, the gap stacks at successive fresh moments increase lexicographically (`c(1^12)`:
  `0^7, 0^4 3 0, 0 0 6 0 0, 0 0 9 0, 3 0 0 3 0 0, …, 3 3 3 2 0`), like an odometer that ends when
  the cascade reaches the outermost frame. That bounds nothing yet.

## 4. #63 in digits, and the blank as the digit −2 [hand, ran]

Write a word over `a = 1`, `b = 011` as its digits, `d_i` = the number of `a`s before the `i`-th `b`.
With `x ⊕ (e, R) = (e + x, R)`, `c` is:

- (E0) `c(0, d1, R) = (d1 + 3, R)`
- (E1) `c(1, d1, R) = 2 ⊕ c(d1 + 2, R)`
- (E2) `c(x, R) = (0) ++ (−1) ⊕ c(x − 2, R)` for `x ≡ 2, 3 (mod 4)`
- (E3) `c(x, R) = 3 ⊕ c(1 ⊕ c(x − 4, R))` for `x ≡ 0, 1 (mod 4)`, `x ≥ 4`

**The blank is the infinite sequence of digits −2:** `c(0, ∅) = (1)` and `c(1, ∅) = (3)` are E0 and
E1 with `d1 = −2` (a digit −2 is the single bit 0). So in the infinite-digit model, E0 to E3 hold
for every word with no special end case. Consequences:

- **Locally, digits do not pile up [hand].** `F_x(R) := c(x, R)` replaces the first `i` digits of `R`
  by at most `i + [x ≡ 2, 3]` digits (induction on `x` and the depth of `R`, E0 to E3). So a nested
  call `F_{e+1}(R')` in E3 has `R'` = `R` with its first `i` digits replaced by at most `i − 1`. If
  `i` were bounded by `R`'s support, that would be a termination proof. It is not: from the blank,
  `c(1^x)` has about `x/2` digits, and replacing `(−2)^i` by fewer, nonblank digits can repeat for
  ever as far as this order knows (`(5) ++ ∅` = `(5, −2) ++ ∅` minus one digit).
- **Tails of digit 1 are linear [hand]:** `c(3, 1^m, 0) = (0, 1^{m+1}, 0)` and
  `c(1, 1^m, 0) = (2, 1^m, 0)`, by induction on `m` from E1 and E2. Every closure word seen ends in
  `1^m 0`. `c(x, 1^m, 0)` for `x ≤ 9` follows by hand (`(4, 1^{m−1}, 0)`, `(2, 1^m, 0)`,
  `(0, 3, 1^{m−1}, 0)`, `(0, 1^{m+1}, 0)`, `(6, 1^m, 0)`, `(3, 1^{m+1}, 0)`, `(0, 5, 1^m, 0)`,
  `(0, 2, 1^{m+1}, 0)`, `(3, 2, 1^{m+1}, 0)`, `(9, 1^{m+1}, 0)`). Larger `x` branches into
  `(y, 2^j, 1^m, 0)`, `(y, 5, 1^m, 0)`, `(y, 2^j, 5, 1^m, 0)`, …, and the closure has first digits
  up to about `2m + 2` over a tail `1^m 0`. So an explicit closed form for `c` on `S` needs at
  least a two-parameter family. That is a large case analysis, and I did not find its end.
- **No counter reading [ran].** On `S` (words up to 30 cells), `c` and `d` commute on 32 of 143
  words, `c` is not injective (53 collisions), and the images of `c` and `d` overlap in 60 words.
  So `S` is not a counter with `c` and `d` as increments.
- **Single runs [ran]:** `c(a^{4j} b R) = aaa·K^j(R)` with `K(Y) = c(aaaa·Y)`, and
  `c(a^{4j+1} b R) = aaa·K^{j−1}(c(aaa·c(aa R)))`. The iteration count is `⌊x/4⌋`, as in H44's
  `ones_law`, but `K`'s argument is the previous iterate's whole output, so no length bound is
  inductive (§1).

## 5. #42's excursions as recursions [ran]

`nest/m42.py` (reflected table `A0 0RB, A1 halt, B0 0LC, B1 0RD, C0 1LB, C1 0RA, D0 1RB, D1 0RC`,
frontier right; every state is entered by a right move). With `N(u) = (¬u₀)·u`:
`fA(0v) = N fB(v)`, `fA(1v)` halts; `fB(0v) = 0v`, `fB(1v) = N fD(v)`; `fC(0v) = 1v`,
`fC(1v) = N fA(v)`; `fD(1v) = N fC(v)`; `fD(0v) = N fA(fB v)` if `fB v` starts with 0, else
`N fD(fB v)`. Every return is in `B` iff the word then starts with 1. This is exact against the TM
on every word up to 12 cells and every entry state (32,764 excursions). Unfolded:
`fD(01v) = N³ fD(u')` if `fD(v) = 1u'`, and `NN(1u')` if `fD(v) = 0u'`. That is the same nested
shape as #63's `c(1111v) = 111·c(11u)`. Length induction would need `|fD(v)| ≤ |v| + 1`, but outputs
grow by up to 10 cells on words of 12 or fewer. After a calling op, `bit_p = ¬bit_{p+1}`. Halts
are possible (`fA(1v)`), so #42's version of the lemma is "halt or return". Not pursued further.
Nothing on either machine looks Collatz-like: growth is linear and the dynamics are counter-like.
