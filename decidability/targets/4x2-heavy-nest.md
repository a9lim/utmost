# The nest lane: #63 and #42 (heavy-nest, 2026-12-29)

Lane notes, appended as I go. #63 `1LA1LB_0LC---_1LA0RD_0RC1RC` (frontier right, `C:.*[0]`),
#42 (isolated-0s group, frontier left). Route: `Utmost/WallReturn.lean` (`WallR`, `reaches_left_wall`)
over `Heavy/H63.lean`'s closed set and walkers. Tools in `../docket4x2/nest/`.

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
