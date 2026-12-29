# Rule 110: feeding and firing the `C2` plug

Started 2026-12-29. Lane: the two cheapest open items of
[`rule110-eventd.md`](rule110-eventd.md) ("Open"): (1) a one-collision
source of the `C2 · D` pair that channel 2 needs, from the catalog's
`C1 + E1/E2 -> C2 D2 (A)`, tested inside a stream; (2) non-uniform periodic
single-`A` streams that the `C2` plug absorbs, as a necklace condition, and
whether any of them comes out of the free streams (the front's `A^5`, Cook's
gun) thinned or merged by one known collision. Background:
[`rule110-source.md`](rule110-source.md) (the class `phi`, the pair table),
[`rule110-supply.md`](rule110-supply.md) (the clean-collision closure),
[`rule110-eventd.md`](rule110-eventd.md) (the two halt channels, the window
lemma).

Scripts: [`scripts/rule110/plug/`](scripts/rule110/plug/) (`plib.py` places
gliders as world lines with the swap lane's `st.py`, cuts the row into a
finite row with ether on the left and a `W` wall on the right, and runs it
with `eventD` detection). Marks: **[ran]**, **[hand]**, **[read]**,
**[open]**, **[dead]**.

## Where it stands (2026-12-29)

(Rewritten as the lane goes; the log below has the runs.)

**Item 1.**

- *Direction [hand].* An `E` moves left, so it reaches a `C1` only from
  the `C1`'s right, the wall side. In a lit stream nothing right-moving
  passes a `C` (`A + C1 -> F`, `A + C2 -> C1`, `A + C3 -> C2` in all 18
  classes, every `D + C` destructive), and a `C1` the stream reaches is
  converted at once, so the only `C1` that lasts in a stream is the plug's
  own `C1` phase, one gap of each 7-`A` turn. The `E` has to be born in
  the dark zone between the plug and the wall, from something already
  there, and a halt upstream reaches that zone only through the plug.
- *The collision works in the stream [ran].* An `E1` or `E2` sent into the
  plug from the dark side fires `eventD` when it meets the plug's `C1` in
  the `C2 D2` class and the collision finishes before the next stream `A`:
  at spacing 150, 28 of 56 such arrivals for each of `E1`, `E2`; at
  spacing 60, none (the next `A` lands in the collision). Over all arrival
  times, 12% of `E`s fire, 20–25% are absorbed with the plug intact, and
  the rest break the plug.
- *A cheaper halt for channel 2 [ran].* One `D1` or `D2` dropped into a
  `k = 4` stream that a `C2` already plugs: the next stream `A` turns it into
  a new `C2` (`A + D1 -> C2`), which plugs everything behind, and the old
  plug starves after the `n + 1` `A`s already past. When `n = 5 (mod 7)` the
  old plug starves in its `D1` state and that `D1` runs to the wall in the
  dark: 20 of 20 placements fire at each of `n = 5, 12`, for `D1` and `D2`,
  at spacings 80 and 150. Other residues fire rarely (the old plug's `E`
  leftovers reaching the new plug's `C1` phase, 1–4 of 20 at `n = 3, 4`)
  or never. So the pair channel 2 needs is "a `D` at a known count mod 7",
  with the `C2` made by the stream itself. In `k = 0` streams it never
  fires: their plug is the other loop (`A + F -> 4B + C2`), which has no
  `D1` state.

**Item 2.** (in progress)

## Log (appended as work proceeds)

- Read `rule110-eventd.md`, `rule110-source.md`, `rule110-supply.md`, the
  swap lane's `st.py`/`catalog.py`, the source lane's `srclib.py`,
  `turns.py`, `plugclass.py`, the eventD lane's `haltpair.py`, `plug2.py`.
- **`C1 + E` in isolation [ran]** (`swap/catalog.py C1 E1`, `C1 E2`): two
  classes each (`|7·(-4) - 0·15| / 14 = 2`): class `(0, 23)` gives
  `C2 D2 A` (`E1`) or `C2 D2` (`E2`), class `(0, 9)` gives `Ebar F A` or
  `Ebar F`.
- **Builder calibration [ran]** (`plib.py`; scratch check). Placing a `C2`
  then a `D1`/`D2` in a uniform stream and cutting at `W`: `k = 4` and
  `k = 0` fire 16 of 16, `k = 1` 0 of 16, no `D` 0, matching `haltpair.py`.
- **An `E` from the dark side onto the plug [ran]** (`plugE.py K k S E`,
  `out_plugE_*.txt`; 2–60 s each). `k = 4` stream of 50–60 `A`s, the `C2`
  plug, an `E1`/`E2` 30–330 cells right of it (every time-phase, every
  14-cell step, so each arrival time within a turn once), wall 40 cells on.
  The plug's state at the collision is read off a control run.
  - Spacing 60 (210 placements each): `E1` fires 17, kept 65, leaks 128;
    `E2` fires 17, kept 69, leaks 124. No `C1`-phase arrival fires: the `C1`
    lasts 90 steps and the next `A` lands in the `C1 + E` collision
    (traced: `E1` meets `C1` at step 663, the `A` at 699, before the
    products separate).
  - Spacing 150 (480 each): `E1` fires 60, kept 89, leaks 331; `E2` 57,
    122, 301. Arrivals at the `C1` in class `(0, 23)`: 28 of 56 fire for
    each `E`, the rest split between kept and leaking. The other fires come
    from the `D1` phase (`D1 + E` then the next `A`, which also ends as
    `C2 D2 A`, traced at spacing 60) and the `C2` phase in one class.
  - So the collision is a halt source inside a pluggable stream, but only
    for an `E` timed to one window per turn; an untimed `E` usually breaks
    the plug, so a stream of `E`s from the dark side is no receiver either.
  - (The first version of `plugE.py` counted the wall's reflection as a
    leak: `W` mirrors the arriving `D` as an `F`, which runs back past any
    probe. Leaks after the event don't matter, since the detector halts.)
- **Width bookkeeping [hand].** A `D` can't be inserted into a stream
  between two fixed `A`s: `D1` has Cook width 11 and `D2` 5, while
  consecutive `A`s have ether between them, so the `A`s downstream of an
  inserted `D` are shifted (by the `D`'s width mod 14) relative to the ones
  upstream. `haltpair.py` gets this from `compose`; `haltD.py` places the
  downstream train right of the `D` with consistent ether. The same
  arithmetic forbids removing one `A` from a stream (`phi` of a merged gap
  is `20 + 14(k1 + k2)`, never `10 (mod 14)`); seven at a time is the unit.
- **Halt = one `D` into a plugged stream [ran]** (`haltD.py k S D`,
  `out_haltD_*.txt`; 8 s each). Upstream train, the `D` in gap `n` (20
  placements: 5 `D` phases, 4 positions in the gap and downstream phases),
  `n + 1` downstream `A`s, the old `C2` plug, wall 60 cells on. Fires per
  `n = 0..13`:
  - `k = 4`, spacing 150, `D1`: `0 0 2 3 5 20 0 | 0 0 0 0 0 20 0`.
  - `k = 4`, spacing 150, `D2`: `0 0 0 4 2 20 0 | 0 0 0 0 0 20 0`.
  - `k = 4`, spacing 80, `D1`: `0 0 0 1 2 20 0 | 0 0 0 0 0 20 0`.
  - `k = 0`, spacing 150, `D1`: 0 everywhere.
  - Reading: the old plug's state after `j` `A`s of its turn is `C1, F,
    Ebar, E2, E1, D1, C2` for `j = 1..7`; `n = 5` is `j = 6`, the `D1`. For
    `k = 0` (traced, `n = 5`) the turn is `C2 -> C1 -> F -> B-family + C2`,
    the four `B`s annihilating four `A`s (the Martínez–McIntosh cycle the
    eventD lane's Gemini scan reported), so there is no `D1` state.
    (Presumably the pair table's row `gap 1 = 0`, all `yes`, is this loop:
    a turn whose `F` collision is in that class never reaches the `Ebar`,
    so gap 2 can't matter. Not checked separately.)
