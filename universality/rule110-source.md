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
- **One turn of the loop depends on two gaps [ran]** (`turns.py table`,
  8 s per spacing). Index the gaps of a stream from the plug outwards; a
  turn starts with the `A` that meets the `C2`. Gaps 0, 5, 6 of a turn
  (before the `C1`, `D1` and `C2` collisions, one class each) and gaps 3, 4
  (before `E2`, `E1`) never matter; the turn absorbs its seven `A`s iff the
  pair (gap 1, gap 2), the gaps before the `F` and the `Ebar` collisions, is
  in

  | gap 1 \ gap 2 | 0 | 1 | 2 | 3 | 4 | 5 |
  |---|---|---|---|---|---|---|
  | 0 | yes | yes | yes | yes | yes | yes |
  | 1 | yes | | | | | yes |
  | 2 | | | | | yes | yes |
  | 3 | | | | | yes | yes |
  | 4 | | | | | yes | yes |
  | 5 | yes | yes | | | | |

  (576 of 1,296 four-gap words, the same set at spacings 70, 100 and 170;
  `out_turns_table*.txt`). The state resets each turn, since the `C1`,
  `F` and `C2` collisions have one class each and so place their product at
  a fixed offset from the `A` that made it. So a periodic stream of
  well-separated single `A`s is plugged at every alignment iff every
  cyclically consecutive pair of its gap classes is in the table (`7` is
  prime to any period not a multiple of 7, so every alignment occurs).
  Checked on `1,5`, `0,4,5`, `0,3,4,5`, `0,2,5` (dark) and `1,1`, `3,3`
  (leak), 20 periods each.
- **No one-A-per-period converter on the front's stream can be plugged
  [hand, checked on every m = 1 output below].** The state-3 and state-4
  streams are invariant under `<(3, 2), (32, -32)>`, and
  `phi(32, -32) = 160 = -8 (mod 84)`, so every symmetry of the stream has
  `phi = 0 (mod 4)`. A periodic converter fed by the stream has its period
  `P` in that group (the stream is part of the periodic pattern), and if it
  emits one `A` per period its output is a uniform train with
  `w = -P`, so `phi(w) = 0 (mod 4)`, i.e. `k` odd: 1, 3 or 5. A `C2` plugs
  only `k = 0, 4`. This covers every chain of eaters ending in one `A` per
  period, however deep (`E3` gives `k = 1` at spacing 160, `E8` `k = 1` at
  1,280). For `m` `A`s per period the constraint is only on the sum: the
  number of even-`k` gaps in a period is even. Patterns that satisfy it and
  that the loop absorbs at every alignment: `m = 2`: `(0,0)`, `(4,4)`,
  `(1,5)`; `m = 3`: `(0,0,1)`, `(0,0,5)`, `(0,2,5)`, `(0,4,5)`; twelve at
  `m = 4`, twenty at `m = 5`.
- **Cook's gun is `k = 2` [hand].** Consecutive gun `A`s differ by
  `(77, -20)`, `phi(-(77, -20)) = 38`, so `k = 2`, which leaks, as the
  eventD lane saw. The gun's lattice has `phi(77, -20) = 46`, which
  generates `2Z/84`: a converter eating `q` gun `A`s per output `A` gives
  `k = 4` for `q = 15 (mod 42)` and `k = 0` for `q = 29 (mod 42)`, so the
  gun carries no parity obstruction (its other problems, its motion and
  its escorts, stand).
- **Seed 515's first eater (eventD lane) emits triples [ran]** (`conv.py
  3 seed:20:515 60000 30000`): three `A`s per period, gaps in arrival order
  286, 39, 902 cells, classes `(4, 3, 4)`. The pair `(4, 3)` is not in the
  table, so a single `C2` leaks at one alignment in three; the eventD
  lane's 48,000 dark steps came from a two-loop tandem (a `C1` parked
  behind the first loop catching its leaks), which broke when the first
  loop reached the eater.
