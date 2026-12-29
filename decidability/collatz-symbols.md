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
