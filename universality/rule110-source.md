# Rule 110: a source of single A gliders for the `eventD` halt channel

Started 2026-12-28. Lane: a periodic source, on a finite row, of single `A`s
in a class that a parked `C2` plugs (the eventD lane's channel 2,
[`rule110-eventd.md`](rule110-eventd.md) "Where it stands"): with one, a
halt that drops `C2 · D` into the stream fires `eventD` (1,440 of 1,440
placements there). Background: [`rule110-left.md`](rule110-left.md) (the
front's six states, the eaters `E3`, `E5`), [`rule110-engine.md`](rule110-engine.md)
(SAT on periodic patches), [`rule110-wall.md`](rule110-wall.md).

Scripts: [`scripts/rule110/source/`](scripts/rule110/source/) (they import
the swap lane's `st.py`; `srclib.py` holds the train builder and the class
`phi`). Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**,
**[dead]**.

## Log (appended as work proceeds)

- Read `lanes-common.md`, `rule110-eventd.md`, `rule110-left.md`, the
  eventD scripts (`plug2.py`, `haltpair.py`, `st.py`) and the swap lane's
  `st.py` (world-line placement, `klass`, `kAE`).
- **The class of a pair of A's [hand].** For two adjacent `A`s, left at
  `vL`, right at `vR` (world-line vectors, swap lane's conventions: `x`
  grows right), put `phi = 2 dt - 3 dx (mod 84)` with `(dt, dx) = vR - vL`.
  Its kernel is `N = <(3, 2), (0, 28)>`, which is also
  `<(3, 2), (36, -4)>` (the `A + F` lattice) and `<(3, 2), (30, -8)>`
  (`A + Ebar`); `A + E` factors through `phi mod 42`, `A + C`, `A + D`
  through `phi mod 14`. Ether between the two `A`s forces
  `phi = 10 (mod 14)`, so a uniform train (every `A` the previous one
  translated by one vector `w`) is in one of six classes
  `k = (phi(w) - 10) / 14` in `Z/6`. Same-time trains `w = (0, s)` are
  `k = 4` for `s = 6 (mod 28)` and `k = 1` for `s = 20 (mod 28)`; trains
  with `dt = 1` are `k = 2, 5`, with `dt = 2` `k = 0, 3`.
- **A parked C2 plugs exactly k = 0 and k = 4 [ran]** (`plugclass.py`,
  6 s): 40 `A`s, five spacings (60–200 cells), seven `C2` phases each: in
  `k = 0` and `k = 4` all 35 runs dark until the train ends; in `k = 1, 2,
  3, 5` all 35 leak. So pluggability is a function of the class alone, and
  the eventD lane's pluggable `r = 0` spacings are `k = 4`. (A train that
  ends just after an `E1 -> D1` turn releases that `D1` to the right, so
  the count stops when the last `A` reaches the plug's start.)
