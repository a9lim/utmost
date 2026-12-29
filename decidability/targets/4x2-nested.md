# (4, 2): termination of the nested T-side counters (2026-12-28)

One of about ten parallel lanes. The slice: the content lane's seven T/AT
counter sides (`4x2-content.md`), whose visits are arithmetic in a
numeration and nest (M1's `D(D v)`, McCarthy-91 shaped). Goal: a termination
argument for M1's `D`, then a Lean module, then M2 and any of M3 to M7 of the
same shape. Probes in `../docket4x2/nested/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

(nothing yet)

## Log

### 1. M1's left visits as arithmetic, checked against the machine [ran]

M1 `---1LB_1RC0LB_0RB0LD_1LA0LD`, left side. A left tail read with the near
cell least significant is a natural number (blanks beyond are zeros), so a
visit is a partial function on N. With `phi(u) = 2u + 1 - (u mod 2)` (put the
complement of the near cell in front):

- `B(2x) = 2x + 1`, `B(2x+1) = phi(B x)` (the successor on no-`00` words).
- `D(2x+1) = phi(D x)`, `D(2x) = K(A x)`; `A(2x)` halts, `A(2x+1) = K(B x)`;
  `K(u) = phi(D u)` for `u` odd, `phi(B u)` for `u` even.
- A visit comes back in `C` exactly when the word it leaves is odd (near
  cell 1), in `B` when even.

`nested/m1.py` is this recursion; `nested/check.py` compares it with the
machine's visits (`ind/vis.py`) on every word below `2^13` in all three
states: 0 mismatches. This holds on every word, not only the no-`00` tails.

Two facts about the machine that frame termination [hand]:

- A left visit never escapes: on a blank `B` turns back, `D` writes 1 and `A`
  halts on the next blank. So a visit either halts, comes back, or runs for
  ever, and running for ever means going deeper without bound.
- Each cell process makes at most two sub-visits (`D` on 0: `A`, then `D` or
  `B`; `A` on 1: `B`, then `D` or `B`; on 1, `B` and `D` make one). So the
  visit tree is binary with the depth of a node equal to its cell, a visit
  terminates exactly when its tree is finite, and by König's lemma a visit
  that runs for ever has an infinite chain of nested visits going deeper,
  i.e. unbounded growth of the word. On no-`00` words growth is `B`
  writing 1 at the frontier, and halting is `D` reaching the frontier
  (`D0 -> 1LA`, `A0` halts). Width per depth is small (at most 12 on 20
  cells, `nested/width.py`).

### 2. The segment calculus: the visits on no-`00` words, exactly [ran]

A no-`00` word starting with 1 is a sequence of maximal alternating runs
joined at `11`; each run is `(10)^a 1` and the word is the list `[a_0, a_1,
...]` near end first (`nested/seg.py`). The `D` visit on `0 w` (`E(w)`, the
core of `D`, since `D(1^j 0 x) = phi^j(E x)`) always leaves `0 . F(w)` with
`F(w)` again a sequence, and `F` satisfies (`nested/F.py`, equal to the
machine on 30,000 random sequences):

- `F[0, 0^j, b, rho]` = `[0, 0, j/2, b-1, rho]` (j even, b >= 1);
  `[0, T_0 + 1, T']` with `T = F[(j-1)/2, b-1, rho]` (j odd);
  `F[0, 0^c]` = `[0, 0, (c-1)/2]` (c odd), halt (c even); `F[0]` halts.
- `F[1, 0^j, b, rho]`: with `T = F[b-1, rho]`, `[0, T_0 + j/2 + 2, T']` (j
  even), `inc_1 F[T_0 + (j+3)/2, T']` (j odd); `F[1, 0^c]`, `F[1]` halt.
- `F[a, s] = inc_1 F(inc_1 F[a-2, s])` for `a >= 2`, where `inc_k` adds k to
  the first entry (puts `(10)^k` in front).

So `F(inc_2 x) = inc_1 F inc_1 F x`, and unrolled,
`F[a, s] = L^(a div 2) (F[a mod 2, s])` with `L = inc_1 . F . inc_1`.

The same thing in cells [hand]: the only nested case of `E` is
`E(1 0 1^i 0 x) = 01 . E(phi^i(E x))` for odd `i`; every other case is
`011 . (something)` or `011 . E(shorter)` or `01 . 1 . phi^i(E x)`.

### 3. What a measure has to get past [ran]

- Every call edge of `F` shortens the word by at least 3 cells except the two
  nested ones (`inc_1 F(...)`, `inc_k F[b-1, rho]`), which change it by
  `g - 2`, `g` the growth of the inner call (`nested/Fedges.py`). Growth 2 or
  more happens on about 0.2% of nested edges in samples, and growth reaches 4
  by 21 cells.
- Read as a loop: `E` goes 2 cells deeper per nested step
  (`E(y_k) = 01 . E(y_{k+1})`), so the loop variable shrinks by 2 per step
  while the frontier stays put. Long loops count a deep run down:
  `[1,0,1,b,r] -> [2,0,0,b-1,r] -> [1,0,1,b-2,r] -> ...`, 2 cells a step
  (`nested/loop2.py`). In 200,000 samples a step that does not shrink the
  loop variable is followed by at most one more step before the loop exits
  (`nested/loop3.py`).
- No linear combination of segment sum and segment count falls under `F`
  (F can keep both), and the far-end-first lexicographic order on segments
  fails at growth (the parse realigns when the far end moves).
- Value (and rank) rise under every visit; growth is the far-end carry.
