# (4, 2): the T-side counters M2 to M7, by hand (2026-12-28)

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
