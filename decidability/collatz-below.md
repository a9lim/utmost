# A halting `3x+1` machine below the `C` frontier

Lane notes of 2026-12-28 (Claude). Target: a machine at `(6, 2)`, `(5, 2)`,
`(3, 3)`, `(2, 6)`, `(2, 5)` or `(2, 4)` whose halting on a family of starts
indexed by `n ≥ 1` is exactly "the `3x+1` orbit of `n` reaches 1", below
Madison's unary antichain `(7, 2)`, `(4, 3)`, `(3, 4)`, `(2, 7)`. `(4, 2)` is
left to the holes lanes. Scripts in `decidability/collatz-below/`. Marks:
[ran], [hand], [read], [lean], [open], [dead]. Newest at the bottom.

## Log

- Start. Read `collatz-7x2.md`, `collatz-unary.md`, `collatz-small.md`.
- Madison's `(7, 2)` traced on 6 and 7 [ran]. Round = A erases the kept
  cell, B skips the next (the new kept cell), C erases rightward to the
  gap and fills it, D leaves the cell left of the gap (the new gap), E/A
  refill leftward alternating; the state that meets the kept cell is the
  parity. Halving round: L -2, R +1. Tripling alternates a G-round (B0
  extends L by one on the left, F skips, G sweeps and fills two: L -1,
  R +2) and a C-round (B1 skips the extension: L -1, R +1); B tells them
  apart by the left neighbour of the kept cell. F's only jobs are the
  skip into G and the halt. Halving alone uses five states (A B C D E).
- Plan: a TNF enumeration of the "S-chain" family (every halving result
  appears as `[A]1^v` with all else blank, `S(1)` halts), which contains
  Madison's `(7, 2)`, `(2, 7)` and `(3, 4)`, as a probe at `(5, 2)` and
  `(6, 2)`; `collatz-below/schain.c`.
- `schain.c` works [ran]: Madison's table passes `n ≤ 30`; with `F1`,
  `G0`, `G1` free it finds hers and four variants (`G1` = `1RC`, `1RE`, or
  `G0` = `1LE`), not yet checked further. Blind TNF is the full tree,
  though: at `(4, 2)` 25M nodes and nothing found in 12 s, and nearly every
  branch dies only at the first test, after reading all eight entries
  (the test's run wanders until its budget). So `(5, 2)` is ~10^9+ nodes
  and `(6, 2)` out of reach blind [ran]; seeded searches are cheap.
- Seed 1 [ran, dead]: Madison's A–E rows (the halving core: `A0 A1 B1 C0
  C1 D0 D1 E0`) kept, `B0`, `E1`, `F0`, `F1` free at `(6, 2)`: 4,076
  nodes, nothing passes `n ≤ 30` (dies at n = 1, 3, 5). So her halving
  core with one tripling state is not enough.
- Seed 2 [ran, dead]: the same A–E core with any one or two more of its
  entries freed (36 seeds, 77 s): nothing.
- Seed 3, "drop a state" [ran, dead]: Madison's `(7, 2)` with one state
  B…G deleted (its row gone, entries that pointed at it freed, the rest
  renamed) and up to three more entries freed, every value tried at
  `(6, 2)`: nothing passes `n ≤ 30` (67 s for three freed). So no
  six-state machine of the S-chain family lies within three entries of
  hers once a state is gone.
- Halving cores [ran]: four states are enough to halve. Even tests only
  (`S(2k) → S(k)`, k ≤ 15) at `(4, 2)`: 121 tables, e.g.
  `1LA0RB_---1RC_1LD0RC_0LA0RA`, which is Madison's halving with her
  refill pair A/E merged into one A: the alternation is what costs the
  fifth state, and it buys the parity. Only 11 of the 121 leave an entry
  unread on even inputs (the only place an odd input could diverge);
  each extended by two free states at `(6, 2)` (~25k nodes each):
  nothing.
- How Madison's `(7, 2)` spends states, for the record: A/E are one
  refill split in two for parity; B is the skip that keeps the wall (the
  refill reads 0s and needs a 1 to stop on); D is the skip that leaves
  the new gap; C the erase sweep; F the skip into G plus the halt; G a
  second erase sweep whose only difference from C is filling two cells
  at the gap. The end of the halving pass (`D1`) and of the tripling
  pass (the G-round at L = 1 runs on through R) need no entries of their
  own.
- Running on jobe: 5-state halving cores (even tests, 4 processes).
