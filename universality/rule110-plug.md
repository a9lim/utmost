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

Short version. The `C1 + E` pair source works inside a pluggable stream
but has to be fed from the wall side, so it can't be driven by a halt
upstream except through the plug; the same search turned up a simpler
halt for channel 2, one `D` dropped into a plugged stream at a known count
mod 7, where the stream makes the `C2` and the starving plug makes the
`D`. On the supply side the pair table's necklace condition is now checked
on every word up to length 5 and on locked period-7 words, and a parity
(`m + K`) and the source relation say which slots a converter of the front
or a gun payload would have to fill; nothing known fills one, and merging
into a gun's stream is closed. Every halt channel here still needs the
pluggable stream that no lane has found.

**Item 1.**

- *Direction [hand].* An `E` moves left, so it reaches a `C1` only from
  the `C1`'s right, the wall side. In a lit stream nothing right-moving
  passes a `C` and leaves it standing (`A + C1 -> F`, `A + C2 -> C1`,
  `A + C3 -> C2` in all 18 classes; every `D + C` gives a `B` and one to
  four `A`s, the `C` gone), and a `C1` the stream reaches is
  converted at once, so the only `C1` that lasts in a stream is the plug's
  own `C1` phase, one gap of each 7-`A` turn. The `E` has to be born in
  the dark zone between the plug and the wall, from something already
  there, and a halt upstream reaches that zone only through the plug.
- *The collision works in the stream [ran].* An `E1` or `E2` sent into the
  plug from the dark side fires `eventD` when it meets the plug's `C1` in
  the `C2 D2` class and the collision finishes before the next stream `A`:
  at spacing 150, 28 of 56 such arrivals for each of `E1`, `E2`; at
  spacing 60, none (the next `A` lands in the collision). Over all arrival
  times 8–12% of `E`s fire, 19–33% are absorbed with the plug intact, and
  the rest break the plug.
- *Under the available streams [hand + read].* None of them is pluggable,
  so a parked `C1` doesn't last in any of them (the gun's stream turns it
  into the escort, the front's into an eater, `E3`'s `k = 1` into the
  `E8` divider), and the `C2` that `C1 + E` makes doesn't plug them (0 of
  1,440 `C2 · D` placements fire in leaking classes, eventD lane). So item
  1 is live only once a pluggable stream exists.
- *A cheaper halt for channel 2 [ran].* One `D1` or `D2` dropped into a
  `k = 4` stream that a `C2` already plugs: the next stream `A` turns it into
  a new `C2` (`A + D1 -> C2`), which plugs everything behind, and the old
  plug starves after the `n + 1` `A`s already past. When `n = 5 (mod 7)` the
  old plug starves in its `D1` state and that `D1` runs to the wall in the
  dark: 20 of 20 placements fire at each of `n = 5, 12`, for `D1` at
  spacings 80 and 150 and for `D2` at 150. Other residues fire rarely (the old plug's `E`
  leftovers reaching the new plug's `C1` phase, 1–4 of 20 at `n = 3, 4`)
  or never. So the pair channel 2 needs is "a `D` at a known count mod 7",
  with the `C2` made by the stream itself and the `D` by the old plug.
  - It needs the halt's turn to pass through `D1`. A turn whose gap 1 is
    class 0 is the other loop (`A + F -> 4B + C2`, no `D1`; every turn of a
    `k = 0` stream, which never fires), and in the `Ebar` loop a third of
    the `(gap 3, gap 4)` pairs make `A + E1 -> C3` instead of `D1`
    (`turnstate.py`, two patterns set by gap 2; uniform `k = 4` is a `D1`
    turn).
  - The new plug's first turn starts at `A_{n+2}`, so with `n = 5 (mod 7)`
    it inherits the old plug's alignment, which matters for the locked
    streams of item 2.
  - The window lemma is met by construction: the new plug eats every later
    `A`, and the old plug's `D1` starts at the old plug, the point nearest
    the wall.
  - "Known count mod 7" is natural when the stream's period in `A`s is a
    multiple of 7 and the halt is clocked by the stream (a fixed phase of
    its period), as events in Cook-style layouts are [hand, not built].

**Item 2.**

- *The necklace condition holds [ran].* A periodic word of gap classes
  with period `m` prime to 7 is plugged at every alignment iff it is a
  closed walk in the pair table's digraph `Gamma` (`0 -> all`, `1 -> 0, 5`,
  `2 -> 4, 5`, `3 -> 4, 5`, `4 -> 4, 5`, `5 -> 0, 1`): every primitive
  necklace of length 1–5 (1,960) agrees at spacing 100, and 1,959 of 1,960
  with each gap's spacing random in 40–200 (`necklace.py`). When `7 | m` the
  turn's alignment is locked and only the pair at turn positions 1, 2 of
  the chosen alignment matters: 699 of 700 random length-7 words × every
  alignment agree. The table is a statement about well-separated `A`s: at
  spacings 28–60, 15 of 406 necklaces of length ≤ 4 disagree, all of them
  with a class-0 gap (the `4B` loop needs room).
- *Counts [hand, `stats.py`].* `Gamma` is strongly connected and aperiodic
  (loops at 0 and 4), spectral radius 2.893, so the pluggable words grow
  as `2.89^m`: 2, 3, 7, 16, 40, 93 primitive necklaces at `m = 1..6`, and
  with locking 17,438 of the 39,990 primitive length-7 necklaces are
  plugged at some alignment.
- *What a source has to satisfy [hand].* For a stream with `m` `A`s per
  period `P` and class sum `K`, `10 m + 14 K = phi(-P) (mod 84)`. Mod 4
  this is a parity: `pi = m + K` (the number of even-class gaps per
  period, mod 2) is 0 for anything made from the front's stream (`phi(-P)
  = 8 n`) and equals the gun-frame period `p` mod 2 for anything riding on
  a gun (`phi(-P) = 38 p`). Every uniform divider keeps an odd class odd
  (divide-by-`q` needs `q = 7 j + 1` and sends `k` to `5 j + (j + 1) k`), so
  `E3`'s, the `(5)` emitter's and every other front-made uniform stream
  stay unpluggable however they are thinned; the gun's `k = 2` would need
  a divide-by-15 or -29. The cheapest slots by the relation (smallest
  number of objects eaten, at the smallest `m`; a converter eating `n`
  objects per period spaces its `m` `A`s about `53 n / m` cells apart):
  from the front, `m = 3` at `n = 2` (`005`, the source lane's target,
  36 cells), `m = 2` at `n = 6` (`44`, a `k = 4` train with two `A`s per
  period, 160 cells; repeated words count, since the source's period can
  be a multiple of the word's), `m = 4` at `n = 5` (`0015`, `0051`,
  `0105`, `0345`, 67 cells), `m = 6` at `n = 4` (11 necklaces, 36
  cells); `m = 5` at `n = 1` has five
  necklaces but 11 cells per `A`, a packet rather than a stream. From the
  gun, transparent payloads of every period `p = 3 .. 6` have pluggable
  necklaces (the supply lane's four at `p = 3`; `0035`, `0251` at `p = 4`).
- *Nothing known produces one [ran + read].* The gun's `(70, 71, 73)`
  is the fixed-time face of one world-line increment, so the word is `(2)`.
  The free streams' known one-collision products are the gun's `(2)` and
  escorted `(1, 3)` (supply lane, every catalog object) and the front's
  `(1)`, `(5)`, `(4, 4, 3)`, `(1, 3)` (source lane's zoo); none is a closed
  walk. Merging into a gun's
  stream from behind is closed: an `A` train left of the gun is annihilated
  by its `B`s one for one and the gun's stream stays pristine `k = 2` (28 of
  28 placements with any ether gap, `merge.py`), and a gun inside the
  front's stream dies once the `A^5` objects reach it (`merge2.py`). So a
  merge would need a source that `A`s cross, and among catalog gliders only
  `Ebar` and `G1` are crossed.
- *A target in the gun's own increments [ran].* Displace every seventh
  gun `A` by `u` with `phi(u) = 28` (two gaps become classes 4 and 0) or
  `phi(u) = 42` (both 5, `u` a 14-cell ether shift): the locked words
  `2222240` and `2222255` are plugged at exactly the alignments the
  table predicts (`r = 3, 5` and `r = 3`), the other alignments leak at the
  first turn (`fragment.py plug`). Neither turn passes through `D1`
  (`(gap 3, gap 4) = (0, 2)`, `(5, 2)` are `C3` turns), so they suit the
  `C2 · D` emission and not the starve-at-`D1` halt (`fragment.py halt`:
  the `D1` at `n = 5` fires 0 of 5). This is a period-7 gun payload, which
  the supply lane's SAT excludes within 27 cells.

**Open [open].**

- A pluggable stream at all; with one, both the `C2 · D` emission and the
  starve-at-`D1` halt close the halt half. The slots the arithmetic leaves
  cheapest: front converters at `n = 2` (`005`), `n = 5` (`0015` and three
  more), `n = 6` (`44`); gun payloads of period 3 or 4; or a period-7
  gun payload displacing one `A` in seven (`2222240`, `2222255`), which is
  locked and so needs only one good pair.
- At converter spacings (about 36 cells for `n = 2`) the pair table is
  unreliable for words with class-0 gaps; a target there has to be checked
  at its own spacing, as the source lane did for `005`.
- A halt that knows its count mod 7, or a way to make the old plug's state
  irrelevant (the `E` leftovers reach the new plug's `C1` window only when
  the plugs are close).

## Log (appended as work proceeds)

- Read `rule110-eventd.md`, `rule110-source.md`, `rule110-supply.md`, the
  swap lane's `st.py`/`catalog.py`, the source lane's `srclib.py`,
  `turns.py`, `plugclass.py`, the eventD lane's `haltpair.py`, `plug2.py`.
- **`C1 + E` in isolation [ran]** (`swap/catalog.py C1 E1`, `C1 E2`): two
  classes each (`|7·(-4) - 0·15| / 14 = 2`): class `(0, 23)` gives
  `C2 D2 A` (`E1`) or `C2 D2` (`E2`), class `(0, 9)` gives `Ebar F A` or
  `Ebar F`.
- **Builder calibration [ran]** (`calib.py`). Placing a `C2`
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
- **The necklace condition, checked [ran]** (`necklace.py`,
  `out_necklace_*.txt`; under a minute each). Every primitive necklace of
  length `m <= 5`, repeated so that the turn passes every alignment twice
  (`7 m + 24` `A`s), against a `C2`; leak = anything past a probe 30 cells
  right of the `C2` before the tenth-from-last `A` arrives. Prediction:
  plugged iff a closed walk in `Gamma`.
  - Spacing 100: 1,960 of 1,960 agree (`m <= 4`: 406 of 406).
  - Random spacing per gap, 40–200: 1,959 of 1,960; the exception
    `(0, 0, 3, 5, 4)` is predicted to leak and stayed dark at that draw.
  - Locked words (`lock` mode, `m = 7`, every alignment `r`, prediction:
    the turn pair `(w[r+1], w[r+2])` alone): 210 of 210 at spacing 100,
    699 of 700 at random spacings; the exception `3033311` at `r = 1` leaks
    in 1 of 60 further random draws and at no uniform spacing 40–200.
  - Tight, random spacing 28–60: 391 of 406 (`m <= 4`); all 15 exceptions
    contain a class-0 gap, both directions (`0`, `001`, `015` leak though
    predicted plugged; `0023`, `0102` stay dark though predicted to leak).
    So at converter spacings the table is a guide, not a proof, for words
    with 0s.
- **Sixth state of a turn [ran]** (`turnstate.py`, 17 s). One turn with
  gaps 1, 2 from each good pair with gap 1 not 0 (those are `4B` turns) and
  gaps 3, 4 over all 36 pairs, the plug's states read off every 4 steps:
  every turn runs `C2 C1 F Ebar E2 E1` and then `D1` (24 of 36) or `C3`
  (12 of 36), both absorbed by the seventh `A`. `C3` comes at
  `(g3, g4)` in `02 05 12 15 20 23 32 35 42 45 50 53` when gap 2 is the
  first of its row's two good entries (`(1,5) (2,4) (3,4) (4,4) (5,0)`) and
  at `00 03 12 15 22 25 30 33 42 45 52 55` otherwise; it depends on the
  classes mod 3 only, as `A + E` factors through `phi mod 42`.
- **Class arithmetic for sources [hand], `stats.py`.** From the source
  lane's relation `10 m + 14 K = phi(-P) (mod 84)` (the gaps of one period
  sum to `-P` mod `(3, 2)`), reduced mod 4: `m + K = phi(-P)/2 (mod 2)`.
  Front-made: `phi(-P) = 8 n`, so `m + K` even. Gun-made: `phi(-P) =
  38 p`, so `m + K = p (mod 2)`. Mod 7 it is Cook's width (`m = 3 n`,
  `m = p`), mod 3 a third constraint; together they fix `K` given `(m, n)`
  or `(m, p)`. Divide-by-`q` on a uniform `k` train: `q (10 + 14 k) = 10 +
  14 k' (mod 84)` forces `q = 1 (mod 7)` and `k' = 5 j + (j + 1) k` with
  `q = 7 j + 1`; `k'` is odd whenever `j` is odd or `k` is odd, so odd
  classes never thin to `0` or `4`, and `k = 2` reaches `4` at `j = 2`
  (`q = 15`) and `0` at `j = 4` (`q = 29`), the source lane's numbers.
- **Merging into a gun from behind [ran]** (`merge.py 6000 20`, 0.4 s).
  Twenty single `A`s at gaps 20–300 (every phase) left of Cook's gun, gun
  gap 0, 40 or 100: with any ether gap the gun's stream after 6,000 steps
  is pristine `k = 2` with only `A`s in it, 28 of 28 (the incoming `A`s meet
  the gun's `B`s first, `A + B -> nothing`); at gap 0, where the last `A`
  touches the gun's core at step 0, 8 of 12 die.
- **Gun words with one `A` in seven displaced [ran]** (`fragment.py`;
  `DELTA=2` or `3`; 0.1–0.6 s). Exact gun increment `(-77, 20) = (1, 72)
  (mod (3, 2))` for five gaps, `(-77, 20) +- u` for two. `DELTA=2`
  (`u = (-1, -10)`, word `2222240`): dark at `r = 3, 5`, leak at step
  438–452 at the other five. `DELTA=3` (`u = (0, -14)`, `2222255`): dark
  at `r = 3` only. Both as predicted. Halt by one `D1` at `r = 3`
  (`out_fragment_halt_*.txt`): `2222240` fires at `n = 2, 4, 9, 10, 11`
  (4–5 of 5), `2222255` at `n = 3` only, neither at `n = 5`; the trace
  (`2222255`, `r = 3`) shows the turn's sixth state is `C3`, as
  `turnstate.py` says for `(gap 3, gap 4) = (5, 2)` under gap pair
  `(2, 5)`.
- **A gun inside the front's stream [ran]** (`merge2.py 8000`). Cook's gun
  with 100–1,000 cells of ether lead, so the front's `A^5` objects catch
  it from behind: at lead 100 it is gone by step 2,000; at 300, 600, 1,000
  its stream is pristine `k = 2` until the objects arrive and then turns
  into `A^2`-like debris (`A~w2`) with no gun behind it (steps 4,000, 6,000,
  8,000 respectively).
- **The sixth-state table predicts the halt in a non-uniform stream [ran]**
  (`haltD.py word 15 100 D1 21`, 2 s). The pluggable word `(1, 5)` has
  period 2, so its turns alternate: gaps `1515151` (gap pair `(5, 1)`,
  `(g3, g4) = (5, 1)`, a `D1` turn by `turnstate.py`) and `5151515`
  (`(1, 5)`, `(1, 5)`, a `C3` turn). Predicted fires at `n = 5, 19` and
  not at `12`; observed 5 of 5, 5 of 5, 0 of 5 (plus 4 of 5 at `n = 3`, an
  `E` leftover reaching the new plug's `C1` phase while the plugs are
  close), nothing else.
