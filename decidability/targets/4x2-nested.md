# (4, 2): termination of the nested T-side counters (2026-12-28)

One of about ten parallel lanes. The slice: the content lane's seven T/AT
counter sides (`4x2-content.md`), whose visits are arithmetic in a
numeration and nest (M1's `D(D v)`, McCarthy-91 shaped). Goal: a termination
argument for M1's `D`, then a Lean module, then M2 and any of M3 to M7 of the
same shape. Probes in `../docket4x2/nested/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Where it stands

M1's left visits: exact arithmetic and segment calculus [ran], no
termination argument [open]. The argument has to cope with growth that is
unbounded but slow (4 cells up to 34, 5 from 36; section 4), which rules
out length plus a bounded correction, and with the far end being counted
round by `B`, which rules out every far-end potential (section 5). No Lean
module, no batch. M2 started (section 8): a different protocol, also open.

## Collatz watch

Nothing Collatz-like on M1. Every map is the `S` successor composed with the
visits themselves; the hard case is a nested countdown (`F[a, s] =
inc_1 F inc_1 F[a-2, s]`), with no branch on residues at differing rates and
no expanding-and-contracting round map. Growth is slow and visits are fast
(at most 4,372 steps on 128-cell words sampled, section 4).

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

### 4. Growth is unbounded but slow; the far end is a buffer [ran]

- **Growth by length**, exhaustive over no-`00` words (`nested/maxg2.c`,
  `A` and `D` visits): the most a visit lengthens a word is 1 at 10 cells, 2
  at 12, 3 at 18, 4 at 22 to 34, 5 at 36 to 38 (first 5:
  `D` on `111111111101111010101011111111111010`, far end first). Random words
  (`nested/rnd.c`, 12.4 million visits on 6.2 million words of 40 to 128 cells, half biased
  to 1s): growth 5 at 40 and 64 cells, never 6; every visit ends, the
  slowest in 4,372 steps at 128 cells. So no constant bounds growth, and
  `len + bounded P` cannot be a measure.
- **Commands per cell** (`nested/maxw.c`): the most commands that reach one
  depth grows with length (8 at 16 cells, 12 at 20, 14 at 24, 19 at 28), so
  the command words entering a cell are not drawn from a finite set.
- **The far end absorbs**: words whose far 10 cells alternate never grow, at
  24 and 28 cells; far 8 alternating, at most 1 (`nested/gj.c`). Growth is
  not bounded by the number of `11` joints in the far region either (3
  joints in the whole word, growth 4).
- **Far tails are multiplied, not incremented** (`nested/fill.c`): the
  largest rank increase of the far m-cell tail over one visit is the same at
  24 and 28 cells and grows like `phi^m` (1245 at m = 10, against 232
  no-`00` words of up to 10 cells).
- Rank shifts `rank(D w) - rank(w)` are not decided by any bounded near-end
  window (`nested/rankd3.py`); within one near-end class they grow by about
  `phi^3` per 3 cells (5, 24, 105, 448, 1901 on `...0110`).

### 5. Far-end potentials: dead [dead]

The natural shape for a measure is `mu(w) = len(w) + P(far k cells)`. For
tails longer than k the bound `mu(V w) <= mu(w)` goes through the recursion
for any P (each visit only puts cells on the near side of a sub-visit's
output, which is at least as long as its input), and every call edge then
falls by at least 1; so only the far end has to be checked, and P exists iff
the relation "far end before -> far end after, weighted by growth" has no
positive cycle.

- Raw visits, base cases all tails of at most k cells: a positive cycle for
  every k up to 14 (`nested/farpot.py S 14`).
- At the level of `F`, over every word to 20 cells: a positive cycle for
  every k up to 12 (`nested/fpot.py 20 12`); at k = 6 the cycle is four
  visits on four different words with growths 1, 1, 3, 1.
- [hand] The reason: `B` is the successor, so the far end is a counter that
  a run of `B`s takes round its length class and over, and a P on the far
  end must fall along that cycle. More generally, any `mu` with
  `mu(B w) <= mu(w)` on all words is non-increasing along `B`'s orbit, which
  passes every no-`00` word in order, so it is eventually constant; a measure
  has to charge `B`'s output to the edge it feeds, not bound it once for all.
- The near-end side fails too: "room to the top of the length class"
  rises on 16 of 2,272 call edges at 14 cells (`nested/room.py`), always at
  an overflow.

### 6. The cell chain and the `E` loop [hand], [ran]

Each cell is the same two-state transducer; a command arrives, the cell
sends at most two sub-commands to the cell below, and its reply is its own
new symbol:

| command | cell 0 | cell 1 |
| --- | --- | --- |
| `B` | becomes 1, no sub-command | sends `B`, becomes `1 - r` |
| `D` | sends `A`, then `D` if `r = 1` else `B`, becomes `1 - r2` | sends `D`, becomes `1 - r` |
| `A` | halts | sends `B`, then `D` if `r = 1` else `B`, becomes `1 - r2` |

So after any command but `B` on 0, a cell is the complement of the one
below: the `11` joints of a word are exactly the cells whose last command
was `B` on 0 (or that were never reached), and the far end grows only when a
`D` meets a 0 at d with all 1s from d + 1 to the frontier, so that the `A` it
sends carries a `B` over the blank. Each command's chain of last
sub-commands ends at a `B` on 0, and the cells along it alternate.

The `E` loop: the main nested case `E(1 0 1^i 0 x) = 01 . E(phi^i(E x))`
(i odd) unrolls, while the first segment is at least 2, to
`y_{k+1} = 1 . E(y_k[4..])`, so `|y_{k+1}| = |y_k| - 3 + g_k` with `g_k` the
growth of the inner `E`. Exhaustive to 22 cells (`nested/eloop.py 22`):

- every inner `E` call in a loop is on a tail at least 3 cells shorter than
  the loop's first argument;
- the loop variable never exceeds the first argument by more than 1;
- a step that does not shrink it is followed by at most 2 steps, both
  shrinking it, before the loop exits.

With these, induction on length would go through if the loop's own growth
were bounded; that bound is the missing piece, and section 4 says it cannot
be a constant.

### 7. What a proof would need [open]

- A measure that charges growth to the near structure that produced it:
  each growth event needs a run of 1s from a `D`-on-0 cell to the frontier,
  built by `B`-on-0 fills from the far end upward (section 6), and an
  alternating far region of 10 cells takes more fills than any one visit
  delivers (section 4). Something like "fills available to the far end" in
  terms of the near part's joints, with growth unbounded only because the
  near part can grow.
- Or an exact closed form for `E` on the loop's arguments
  (`y = (10)^a 1 1 z`), in the McCarthy style, proving that after a growth
  of 3 or more the loop ends within two steps.

### 8. M2 (right side), first look [ran]

M2 `---1LB_0RC1RD_1RB0LC_1LA0LD`, right side, deeper is R. A state reaching
a cell from above or from below is processed by the same table, so the
protocol is a particle bouncing: `A`: 0 halts, 1 goes up as `B`; `B`: 0 goes
down as `C`, 1 down as `D`; `C`: 0 writes 1 and goes down as `B`, 1 writes 0
and goes up as `C`; `D`: 0 writes 1 and goes up as `A`, 1 writes 0 and goes
up as `D`. So `A`, `D` and `C` on 1 return at once, `B(1 0 v) = (B, 1 1 v)`,
`B(1 1 v) = (D, 0 0 v)`, and the deep work is `B` and `C` on 0s, which call
each other one cell down, and `B` on 0 calls `C` below again for as long as
it comes back in `B`. A `B` or `C` that reaches the blank escapes (writes
`0101...` for ever). On every word to 14 cells (`nested/m2b.py`) a `B` or
`C` visit returns or escapes, never halts; the slowest return takes 151
steps at 14 cells (41 at 8, 97 at 12, roughly `0.7 n^2`), and growth is at
most 2. The content lane's value measure misses 6 of 57,443 edges at 15
cells, all on that repeated `C` from a `B` on 0 over a near-end run of 0s.
Not taken further here.
