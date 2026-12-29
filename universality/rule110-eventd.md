# Rule 110 from finite rows with halting event `eventD`

Started 2026-12-28. Lane: `R110.Universal R110.eventD`, the half that would
make `R110D63` at `(6, 3)` and `R110D36` at `(3, 6)` universal. An encoding
of Turing machines as finite rows on a 0 background whose right wall stays
in the ether's period-7 class `W` (A's allowed) while the simulated machine
runs, and receives a `D` (D1 or D2) after it halts. Background:
[`rule110-engine.md`](rule110-engine.md) §2–4 (the detector and what fires
it), [`rule110-cook.md`](rule110-cook.md), [`rule110-left.md`](rule110-left.md),
[`rule110-wall.md`](rule110-wall.md), [`rule110-swap.md`](rule110-swap.md),
[`rule110-halt.md`](rule110-halt.md).

Scripts: [`scripts/rule110/eventd/`](scripts/rule110/eventd/) (they import
the swap lane's `st.py`/`catalog.py` and the wall lane's `lib.py`).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

- Read the six sibling notes, `R110.lean` (`Universal`, `Valid`) and
  `R110D63.lean` (`eventD`).
- **A overtaking a D [ran]** (`swap/catalog.py A D1`, `A D2`; one collision
  class each, by Cook's cross-product count `|1·1 − 0·2| = 1`):
  `A + D2 → D1` and `A + D1 → C2`. So a `D2` survives one overtaking `A`
  (as a `D1`) and a `D1` none; the front's five-`A` objects kill any `D`.
  With the D-vs-everything rows of the wall lane's catalog (every `D + C`
  destructive, `D + Ebar`, `D + F`, `D + E1/E2` destructive, `D1 + E3 →
  Ebar D1` the one pass-through), a `D` that fires `eventD` has a path to
  the wall that is empty except for at most one overtaking `A` (if it
  started as a `D2`) and `E3`s (if it is a `D1`).
- **Parked receivers [ran]** (`receiver.py`, `receiver2.py`, 75 s). A `C1`,
  `C2` or `C3` parked next to a `W` wall (every phase, gaps 0–27, five cuts)
  never fires `eventD` alone (0 of 2,940). A train of `k` equally spaced
  single `A`s (spacing 0–40, every phase) hitting a parked `C1` fires it for
  **exactly `k = 5` or `k = 6`** (1,239 and 1,344 of 2,583 placements; the
  spacing classes split between the two, presumably by whether one `A`
  crosses the intermediate `Ebar` rather than converting it), and never for
  `k ≤ 4` or `k ≥ 7`. `C2` needs one more `A` (6/7), `C3` two (7/8). The
  chain is the catalog's: `A + C1 → F`, `A + F → Ebar`, `A + Ebar → E2`
  (or a crossing), `A + E2 → E1`, `A + E1 → D1`, and the `D1` runs into
  the wall; one more `A` turns the `D1` into a `C2` (`A + D1 → C2`) before
  it gets there. So a parked `C` next to `W` is a halt receiver for a
  layout in which nothing reaches the wall before the halt, and a hazard in
  one where the stream does.
- **The front's own stream on a parked C [ran]** (`lit.py`, 55 s). The
  front's exact eventual pattern (states 3 and 4, depth 700), ether, a
  `C1`/`C2`/`C3` at 33 positions, the wall at gaps 0–40 and two cuts, 6,000
  steps: `eventD` never fires except at step 1 on a few gap-0/4 cuts (a cut
  artifact of putting the `C` against the wall). Without the `C`, never.
  So the stream's five-`A` packets (`A^4 + A`, not five spaced `A`s) do
  not complete the receiver chain near the wall. A stray `C` near a wall
  that the raw stream reaches is not a hazard, and "stop plugging the
  stream" is not by itself a halt signal for a parked `C`.
