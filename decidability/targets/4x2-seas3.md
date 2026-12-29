# (4, 2): seas, third lane, S2's right half and S3 (2026-12-29)

The last two mark-in-a-sea bouncers. S1 and S4 are closed in `SeasBatch` (`4x2-seas.md` §1,
`4x2-seas2.md` §1-§2). S2 is reduced in Lean to `RightHalf` (`4x2-seas2.md` §3,
`lean/Decidability/M4N2/Seas/S2.lean`); S3 is open (`4x2-seas.md` §4). Scripts in
`../docket4x2/seas/` (new ones prefixed `s2c`, `s3c`).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing yet.

## Log

### 1. S2's right half as a launch-level system [hand, ran]

`A`: 0 → 1LB, 1 halts. `B`: 0 → 0RC, 1 → 0LD. `C`: 0 → 1RB, 1 → 1RA. `D`: 0 → 0LB, 1 → 0LC.

**Launch states.** Every non-settled run of the right half passes through *launches*, `B` on a 0
entered moving left. Describe a launch by its cell `x`, the word `U` left of `x` (nearest first,
blank beyond) and the marks `M`, the 1s right of `x` (isolated, `x + 1 ∉ M`, zeros between).

**Right sweep** from `x`: `B`/`C` write `0 1 0 1 …`; at the nearest mark `d`:
- `d − x` odd (`C` reads it): *turn*. `A` checks `d + 1`: a 1 halts; else the mark moves to
  `d + 1`, and the left sweep (`B` erasing the `C` cells, `D` passing the `B` cells) clears
  `x..d` and enters `U` in phase `B` at `x − 1`. When `d = max M` this turn is the right-end
  `A` visit, with left word `(1 0)^((d−x+1)/2) U`.
- `d − x` even (`B` reads it): *flip*. `B` erases it, `D` on the `C` cell before it erases that
  and `C` writes 1 one further left, then `B`, `C` go on: a relaunch at `d − 1` with left word
  `1 (1 0)^((d−x−2)/2) U` and marks `M \ {d}` (the cell `d` gets the sweep's 1 again).
- no mark: the right cycler (`BC:.*[0]`, closed).

**Left sweep** through `U` (phase `B` first), a transducer that reads leftward:
- `B` on 1: erase, phase `D`. `B` on 0: *B-launch* there, new `U` = the rest.
- `D` on 0: phase `B`. `D` on `1 1`: a *stray*: the first stays as a new mark, the second is
  erased, phase `D` again. `D` on `1 0`: *D-launch* at the 1 (erased), new `U` = `1 ::` rest
  (the 0 becomes 1: `D`→`C` on 0 writes it, then `B` on the erased cell launches).

**Exits:** `U` blank with the nearest mark at odd offset is `left_settles` (any `w` beyond);
no marks is the cycler; a turn onto `d + 1` next to a mark halts. Model `s2abs.py`, checked
against the machine on every `L` up to 14 cells (32,767 words, outcomes identical: 23,475
cycler, 7,732 left half, 1,560 halt) [ran].

Parities: all `D` cells of one left sweep share a parity (a stray consumes two cells), so strays
sit at `D` parity; after a turn at `d` the moved mark `d + 1` is at the new sweep's `D` parity.
A right sweep reading marks `m_1 < m_2 < …` flips while they alternate in parity starting with
the wrong one, and turns at the first mark at even distance from the previous (or at odd offset
from the launch, for the first).

