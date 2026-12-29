# A halting `3x+1` machine at `(2, 6)`, `(2, 5)`, `(3, 3)` or `(2, 4)`

Lane notes of 2026-12-28 (Claude). Target: a machine at one of the
symbol-heavy `c` cells below Madison's unary antichain `(7, 2)`, `(4, 3)`,
`(3, 4)`, `(2, 7)`, halting from a family of starts indexed by `n ≥ 1`
exactly when the `3x+1` orbit of `n` reaches 1. `(6, 2)` and `(5, 2)` are
the "Collatz below C" lane's (`collatz-below.md`); `(4, 2)` the holes
lanes'. Scripts in `decidability/collatz-symbols/`. Marks: [ran], [hand],
[read], [lean], [open], [dead]. Newest at the bottom.

## Log

- Start. Read `collatz-unary.md`, `collatz-small.md`, `collatz-7x2.md`,
  `collatz-below.md` (sibling, just started: S-chain enumeration at
  `(5, 2)`, `(6, 2)`).
- `(2, 4)` and `(3, 3)` in the sibling's S-chain family (`schain.c`, copied
  unchanged): `(2, 4)` empty for `N = 12`, head on the first cell (75.6M
  nodes, 42 s) and on the blank left (63.6M nodes, 34 s) [ran].
- A wider family, `collatz-symbols/merge.c`: `R_n` is the run from `S(n)`;
  `R_1`, `R_2` halt, and every other `R_n` (all `n` with orbit max
  `≤ Mmax`) reaches a configuration, equal up to translation, that
  `R_{T(n)}` (or `R_{T²(n)}`) has before `R_{T(n)}` itself merged on. So
  `R_n` halts iff `R_{T(n)}` does, and no canonical form is assumed:
  Madison's `(7, 2)`, `(4, 3)`, `(3, 4)` and `(2, 7)` all pass with `C1 = 3`
  (budget `C1 V² + 200`), and a perturbed `(2, 7)` fails. Hash of the
  translated tape mod `2^61 - 1` with the state.
- `(2, 4)` in the merge family, head on the first cell of `1^n`,
  `Mmax = 26`, `J = 2`, `C1 = 4`: empty, 44.3M nodes, 65 s [ran].
- `(2, 4)` merge family, other starts: head on the blank left (40.0M
  nodes), `1^(n-1)` from the first cell (16.6M), `1^(n-1)` from the blank
  left (14.9M): all empty [ran].

## A nine-entry `(2, 5)` simulator [ran, hand]

Store `w = v + 1`. Then `w` odd goes to `ceil(w/2)` and `w` even to
`3 (w/2)`: both branches start with a halving that rounds up, and the
even branch triples the half with no correction. Madison's `(2, 7)` bounce
with a blank gap in place of her separator `4`:

    4RB2RB0RA0LB---_1LA3RB0RA1LB1RB        (A, 4) free

- `A1 → 2RB` marks, `B1 → 3RB` / `B3 → 1LB` walk a bounce out and back,
  `B0 → 1LA` fills the gap (or the blank end), `A3 → 0LB` makes the new
  gap, `B2 → 0RA` erases the mark. A round takes two units off the left
  block and puts one past the gap.
- Odd end: `A` marks the last unit, `B` fills the gap, `A2 → 0RA` erases
  the mark: `S(ceil(w/2))`.
- Even end: `A` stands on the gap. `A0 → 4RB` starts her tripling cycle
  (`B0 → 1LA`, `A0 → 4RB`, a bounce, `B4 → 1RB`, two bounces; one unit off
  the left, three on), and its last cycle runs straight into the next
  halving: `S(3 w/2)`.

From `[A]1^w`, `w = 2 … 11`, the plain blocks the run passes are exactly
the orbit in `w`: `8, 12, 18, 27, 14, 21, 11, 6, 9, 5, 3, 2, 3, 2 …`
(`v = 7 → 11 → 17 → … → 1 → 2 → 1`). Nine entries, five symbols, no halt:
the run from the value 1 (`w = 2`) loops `2 ↔ 3` and drifts right two
cells a loop. `(A, 4)` is the tenth entry and the only place left for a
halt, and `A` never reads a 4. The `2 → 3` step (`h = 1` tripling) is,
cell for cell, the last cycle of every tripling, and the `3 → 2` step is
an ordinary odd end, so neither value can be seen locally.
