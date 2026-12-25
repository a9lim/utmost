# Invariant checks for the 2-tag machines

Small Python simulations that assert, as whole-tape equalities, the stage
boundaries of one cycle on random 2-tag systems. They are how the stage
lemmas of a proof were tested before being written in Lean.

- `sim39.py` — Kudlek and Rogozhin's `(3, 9)` (proved in
  `lean/Universality/M3N9.lean`).
- `sim218.py` — Rogozhin's `(2, 18)`; the invariants are stated in
  [`../2x18.md`](../2x18.md), not yet in Lean.
- `sim74.py` — Rogozhin's `(7, 4)`.
- `sim216.py` — the three probes of [`../2x16.md`](../2x16.md) section 4:
  the single-cell machine P and the designs H3 and HY, one cycle each.

Run with `python3 <script>`; each takes a few seconds.

## `lab45/`

The scratch interpreter and the runs behind [`../4x5.md`](../4x5.md): `tm.py`
runs a table from any cell of a tape (`utmost run` starts at the left end),
`u20.py` and `u20var.py` are the 20-instruction `(5, 5)` machine and its
variants without state `E`, `skeleton.py` the 16-instruction `(4, 5)`
skeleton, `zipper.py` the shuttle design, `nondestr.py` the tokens that are
never destroyed, and `rz46.py` and `std.py` are helpers. Kept as written by
the agent that made the attempt; the tables, tapes and step counts are in the
note.

## `lab214/`

The two checks behind [`../2x14.md`](../2x14.md), ais523's `(2, 14)` machine
(2023). `probe.py` runs the machine against a Grill Tag reference on the
wiki's example and on random systems, with an encoder written from the prose
of the Stack Exchange answer (100 s for 400 systems). `genera.py` compiles
Genera Tag with modulus 2 and productions of length two into Grill Tag by the
numbers of the esolangs page and compares the two word by word (6 s for 200
systems).
