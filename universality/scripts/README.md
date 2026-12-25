# Invariant checks for the 2-tag machines

Small Python simulations that assert, as whole-tape equalities, the stage
boundaries of one cycle on random 2-tag systems. They are how the stage
lemmas of a proof were tested before being written in Lean.

- `sim39.py` — Kudlek and Rogozhin's `(3, 9)` (proved in
  `lean/Universality/M3N9.lean`).
- `sim218.py` — Rogozhin's `(2, 18)`; the invariants are stated in
  [`../2x18.md`](../2x18.md), not yet in Lean.
- `sim74.py` — Rogozhin's `(7, 4)`.

Run with `python3 <script>`; each takes a few seconds.
