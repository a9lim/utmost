# Rule 110 detectors on other passes, for the 15- and 16-entry cells

Started 2026-12-28. Lane: `eventD` (a `D` glider reaching the ether's
period-7 wall, `R110D63`'s event) at `(4, 4)`, `(3, 5)`, `(5, 3)`, through a
pass other than `R110F`'s one-sweep, read-at-the-right-end architecture, or a
detector outside it. Background: [`rule110-engine.md`](rule110-engine.md)
§2–4 (the search that came up empty at 15 and 16 entries with `R110F`'s
pass), [`4x4-design.md`](4x4-design.md) §4 (`R110T35`'s folded return).
Sibling lanes: detectors (`rule110-detectors.md`, `(4, 4)` with the extra
symbol a `1` cell under `R110F`'s pass), eventD (`rule110-eventd.md`).

Scripts: [`scripts/rule110/passes/`](scripts/rule110/passes/).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

- **`eventD` at a `W` wall is a pure suffix event, three ways [hand + ran].**
  Write `E6` for "the row ends `1^6`", `E5` for "ends `0 0 0 0 1`", `E3` for
  "ends `0 0 0 1 1`". By hand from `F(l, 1, 1) = ¬l`, `F(l, c, 0) = c` and
  `F(l, 0, 1) = 1`: a row ending `1^6` is followed by one ending `0^4 1` and
  then one ending `0^3 1 1`, and each of these has only that predecessor
  shape, so `E6(x) ⟺ E5(next x) ⟺ E3(next² x)`; and `E3 ⟹ eventD` (the
  run ending `next x` is `1 1 1` with `0 0` in front). `e3e6.py`
  (exhaustive, every row of up to 16 cells ending in `1`): `E6(x) ⟺
  E3(next² x)` with no exception; `E3 ⟹ eventD` with no exception;
  `eventD` without `E3` on 2,069 rows (runs longer than 3 in front of the
  `00`). `qseq.py` (the engine's hit placements, 84 ether cells, every
  phase, gaps 0–13, 600 steps): on all 225 `D` rows that fire `eventD`,
  the first `eventD` is the first `E3`, and the first `E6` is exactly 2
  steps earlier; none of the 42 `A` rows fires any of them. So "a `D`
  reached the `W` wall" is, for a detector, "the row ends in six `1`s",
  or "ends `00001`", or "ends `00011`" (depth 6, 5, 5), and `A`s never make
  a run longer than five there. A machine halting on any of the three
  needs its own `R110.Universal E` (not implied by `Universal eventD` in
  Lean), but the physical construction the eventD lane is after gives all
  of them at once if its `D` arrives at a `W` wall in one of these
  placements.
- **Persistent marks at `(4, 4)` [ran + hand].** `decor.py`: the fourth
  symbol `M` a 1 cell that the pass reads mid-row and carries on over
  (outside `detsearch`'s architecture, which lets a pass state onto a cell
  symbol only at the left end). Then the tape is Rule 110 with a 1-bit
  decoration on some 1 cells: the pass reading cell `p` in class `q` writes
  cell `p - 1`'s mark from `(q, x_p, m_p)`, so a mark moves left one cell a
  step along a diagonal of 1s, and marks never meet. Every table of the
  family (value-1 pass writes `2` or `M`; `AM`, `BM` pass on writing `2` or
  `M`, or halt; `CM` pass or halt; the new wall `2` or `M` after a `B` or `C`
  pass; `DM` keep, erase or halt): 3,456 tables, 16 entries with `A_` to
  spare. 856 survive 40 quiet rows (`detsearch.make_quiet`, 150 rounds);
  none of them halts on any of 75 `D` hits or any `A` hit. Sanity check:
  the member that is `R110H4` (mark after a `B` pass, halt on `M` in `C`)
  halts on all 40 quiet rows, as `ends101` says it must. **[dead]** for
  this family.
- **Wall routing on top [ran].** `decor2.py`: the same family, with each
  mark entry also allowed to send the pass to any end state when the mark
  is the wall (so `A_` becomes a third turn), each turn writing `2` or `M`;
  a routed entry read mid-row breaks the simulation and rejects the table.
  103,680 tables (walk home keeping marks or halting on one; erasing them
  is `detsearch`'s space), 3,585 survive the quiet rows, **0** halt on a
  `D` without halting on an `A` (on a 1-in-7 sample, every quiet survivor
  halts on no hit at all). The reason, by hand: marks move left one cell a
  step and never come back to the wall, so the only thing that reaches the
  turn is the wall's own mark, one bit; a one-bit memory over the wall's
  classes can't count the `s` blocks between two `l` blocks (next item).
- **`E6` on the longer batteries [ran].** `e6check.py`, 1,400 ether cells
  on the left (as `d63grid`): A trains of 1–8 (every phase, spacings 0, 3,
  7, 13), 96 rows, 2,000 steps: no row ever has a run of six `1`s at the
  wall (the longest is 5, which `W` itself has once a period, in the first
  row of its `l` block), and none fires `eventD`. A `D1` or `D2` behind 1–4
  A's: all 32 fire, and in every one the first `eventD` is the first `E3`
  and comes exactly 2 steps after the first `E6`. 60 quiet rows (120
  steps): none. So the quiet invariant the eventD lane needs can be stated
  as "the wall's trailing run of `1`s stays at most 5", and the halt as
  "it reaches 6".
