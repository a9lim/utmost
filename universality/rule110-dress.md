# Rule 110: dressings of Cook's gun by two or more objects

Started 2026-12-29. Lane: does any dressing of Cook's gun by two or more
objects leave it alive with a stream of gun-frame period 3 or more (a
modulated gun)? Background: [`rule110-supply.md`](rule110-supply.md) §3–4
(single gliders ahead, near-field seeds behind), [`rule110-program.md`](rule110-program.md),
[`rule110-wall.md`](rule110-wall.md) §8 (`G1` ahead), [`rule110-plug.md`](rule110-plug.md)
(the pair table), conventions (`phi`, `gamma`, `k`) as in `rule110-supply.md`.

Scripts: [`scripts/rule110/dress/`](scripts/rule110/dress/) (they import the
wall lane's `lib.py`, the program lane's `gunarr.py`, the swap lane's `st.py`
and the source lane's `srclib.py`). Marks: **[ran]**, **[hand]**, **[read]**,
**[open]**, **[dead]**.

## Where it stands (2026-12-29)

(in progress)

## Log (appended as work proceeds)

- Read `rule110-supply.md`, `rule110-wall.md`, the head of
  `rule110-program.md` and `rule110-literature.md`, `ahead.py`, `near.py`,
  `tight.py`, `gunarr.py`, the wall lane's `lib.py`.
- Tools (`dress/dlib.py`): `build_tight` (cores composed directly, as
  `supply/tight.py`), `insert` (a glider spliced next to a *running* gun at
  any time `j` of its 77-step cycle, ether re-cut on the far side, so every
  relative timing of a hit on the core can be placed; the composers only
  place objects against the gun's phase 0), `find_guns` (every copy of the
  gun's core within 150 cells of where an undisturbed gun would be, as
  (time shift mod 77, cell offset)), `ident` (the swap lane's identifier
  with a 3-window ether minimum: at the default 8 the gun's `B` stream,
  18.5 cells apart, reads as one long defect).
- **A `B` from behind deletes the `A` being formed and nothing else
  [ran].** `B` inserted 5–30 cells behind the core at every `j` in
  `0..76` and every phase (308 placements): the gun is found at `(0, 0)`
  (no time shift, no displacement) every time, the next `A` is missing,
  and no extra `B` appears ahead. So `gun + B = gun - A`, exactly what the
  `B` would do to that `A` after it left the core.
- **The core is rigid: no single object that reaches it shifts it [ran]**
  (`corehit.py`, about 400 random `(j, phase, distance)` placements per
  glider, distances 0–28 cells from the core block, 3,000 steps settle,
  `out_corehit_*.txt`, 80 s in all).
  - Behind (`Bbar G1 E1 E2 E3 Ebar C1 C2 C3 D1 D2 F`): never shifted,
    never two guns. `C`, `D`, `E^n` all end as escorts (gun at `(0, 0)`,
    period 2); `Bbar` kills the gun in 367 of 384 placements, `G1` in 50
    of 398, `F` in 62 of 397, `Ebar` in 14 of 393; every other outcome is
    the gun at `(0, 0)`.
  - Ahead (`A A2 A3 A4 D1 D2 C1 C2 C3 F E1 E2 E3 Ebar G1 Bbar B`): never
    shifted. `A` kills in 198 of 288 (the other 90 meet a `B` as it is
    emitted); `A^2`–`A^4`, `C`, `D`, `F`, `E^n`, `Ebar` kill in every
    placement; `G1` leaves the gun at `(0, 0)` with its growing `G^n`
    (394 of 395); `B`, `Bbar` never meet it.
- **The `B`-family ladder [ran].** `A + Bbar -> B~w10`, `A + B~w10 ->
  B~w2`, `A + B~w2 -> B`, `A + B -> nothing`, one class each: a `Bbar`
  from behind eats exactly the next four `A`s and is gone, whatever its
  distance. `B~w10` (`Bw10`) and `B~w2` (`Bw2`) reaching the core
  (`out_corehit_behind_bfam.txt`, 362 and 359 placements): dead or the gun
  at `(0, 0)`, never shifted.
- **A frontal `A` that doesn't kill deletes the `B` being formed [ran].**
  Traced (`j = 59, 67`): the `A` merges into the core, the next `B` never
  appears, the one after it is on time, the gun is at `(0, 0)`.
- **Two objects at the core within two gun periods of each other [ran]**
  (`pairhit.py`, `out_pairhit.txt`, about 12,000 runs, 4 minutes on four
  cores): ahead `A A2 D1 D2 C1 C2 C3 F E1 Ebar` with behind `B Bw10 Bw2
  Bbar G1`; every ordered pair of the behind five; ahead pairs from `A A2
  D1 D2 C2` with `A A2 D1 D2 C2 G1`. Random times in `0..153`, phases,
  distances 0–28. **No shifted gun, no second gun, no live gun-frame
  period above 2.** Outcomes are dead, or the gun at `(0, 0)` with
  period 1, 2 or a growing `G^n` (period undefined).
