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

**No modulated gun, and the route folds into the divider route.** Cook's
gun's core is rigid: nothing that reaches it ever leaves it shifted in time
or place. So in every dressing where the gun lives, its core emits Cook's
schedule (one `A`, one `B` per period, minus deletions), and the `A` stream
right of it is Cook's pristine stream processed by whatever lies behind
it. Nothing ahead of the gun, at its core, or in a second gun changes that
stream. A "modulated gun" is exactly a payload of gun-frame period 3 or
more, fed the pristine stream: the open route of `rule110-supply.md` §4
("divider in the gun's stream"), with the same input and nothing new.

1. **Rigidity [ran].** Every object that reaches the core either kills the
   gun or does one of two things, and the gun is then found exactly where
   and when an undisturbed gun would be:
   - a `B` from behind deletes the `A` being formed (every one of the 77
     times of the cycle, every phase);
   - an `A` from ahead that arrives with a `B` being formed deletes that
     `B`; otherwise it kills.
   Census (`corehit.py`, `pairhit.py`, `junkhit.py`): 16 glider types
   behind (`B Bw10 Bw2 Bbar Bhat G1 E1 E2 E3 Ebar C1 C2 C3 D1 D2 F`), 19
   ahead (`A A2 A3 A4 D1 D2 C1 C2 C3 F E1 E2 E3 Ebar G1 Bbar B Bhat H`),
   inserted against a running gun at every time of its cycle; about 12,000
   pairs arriving within two periods of each other (ahead with behind,
   behind with behind, ahead with ahead); 6,000 random junk patches of 4–30
   cells 0–45 cells from the core on either side. No shifted gun, no second
   gun, no live gun-frame period above 2. Shift detection has positive
   controls (a gun started 10 steps early is found at `(67, -20)`, one
   placed 14 cells over at `(0, 14)`). About 42,000 hits in all. The two
   non-fatal hits are invisible on the far side cell for cell: after
   every frontal `A` that deletes a `B` (159 placements) the cells right
   of the core match an undisturbed gun's, and after every `B` from behind
   (616) the cells left of it do (`invis.py`).
2. **Shields [hand, from the catalog].** A distant object reaches the core
   only through the gun's own streams. Ahead, everything is met by the
   `B` stream first: `A^n + B = A^(n-1)`, `D1 + B = E1`, `D2 + B = Ebar A`,
   `C1 + B = C2`, `C2 + B = D1`, `C3 + B = E1`, `E^n + B = E^(n+1)`
   (one-class collisions or all classes alike), so only `A`s get through,
   at one `B` in flight each. Behind, only things faster leftward than
   `-20/77` can approach, and the `A` stream meets them: the `B` family
   steps down `Bbar -> Bw10 -> Bw2 -> B -> nothing`, one `A` each; `G1`
   crosses an `A` in one class of nine and never survives the stream
   (`supply/cascade.py`); `E`-family objects lock as escorts. So what can
   arrive at the core from afar is `A`s (ahead) and `B`-family objects or a
   `G1` (behind), all in the rigidity census.
3. **Decoupling [hand, from 1 and 2].** While the gun lives, material ahead
   can reach the right side only through the core, where an arriving `A`
   kills the gun or deletes a `B`. So the `A` stream of a live gun is a
   function of the material behind it alone, and the `B` stream of the
   material ahead alone; a `B` sent back from behind that reaches the core
   does what it would have done to the `A` a step later, so the supply
   lane's clean model, which already lets upstream `B`s eat `A`s, is exact
   about it. The same holds for a phalanx: the rearmost gun's `A` stream is
   decoupled from everything ahead of it, other guns included (McIntosh's
   "nothing beyond a single gun", node 49, as a consequence).
4. **Ahead of a live gun nothing persists but `B`- and `G`-family objects
   [ran].** Single gliders ahead die or are inert (`rule110-supply.md` §3;
   here also tight against the core). Two-object dressings ahead,
   including the `G^n` scaffold: when the `G^n` catches anything slower
   than `-1/3` it becomes an `E`-family accumulator that eats the `B`s,
   drifts away at only `8/1155` while it grows and backs into the gun
   (365 of 368 dead in 15,000 steps, the other 3 on their way); with `A`,
   `G1` or `Bbar` beyond it the gun lives with a pristine `A` stream (114
   of 114). The mechanism is in the catalog: a `B` crossing an `Ebar`
   pushes it about 14 cells back toward the gun, one crossing an `F` 2
   cells, and the absorbers `E^n` grow toward it, while the `E` family
   drifts away at only 0.53 cells per period; only `G^n` (5.7 cells per
   period) outruns its own growth. So a live gun's left side is Cook's
   `B` stream, possibly ending in one `G^n`; the left stream is never
   modulated either.
5. **What's left [open].** Only the payload: a structure behind the gun,
   fed Cook's pristine `A` stream, whose output has gun-frame period 3 or
   more (the `B`s it sends back included). Everything the supply lane has
   on that (the clean-model theorem, SAT to 31 cells at periods 3–4 and 27
   at 5–8, 8,000 tight composites, 11,130 docked `Ebar`s and pairs, 4,000
   near-field seeds) is now the whole of the modulated-gun question too.
   Added here, the two-object payload by single outcomes: every object
   behind the gun becomes an escort or vanishes, so a pair is one object in
   the pristine stream or a second object meeting a settled escort; the
   second case, 0–60 cells behind an escort at three locks, every time of
   its two-period cycle (4,320 runs), gives period 2 (4,313) or 1 (7),
   never more, and never kills the gun.
   Rigidity is a census, not a proof: a hit of a kind outside it (a bound
   near-field structure of a new type touching the core) is the one thing
   not covered, and junk sampling is the only check on it.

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
- **The `G^n` scaffold dies or stays silent [ran]** (`scaffold.py 500 7
  15000`, `out_scaffold.txt`, 38 s): `G1` 0–60 cells ahead of the gun, a
  second glider `Y` 0–300 cells beyond it (random phases), 15,000 steps,
  the lead made 1.6 times the run so the left front's `A` stream never
  reaches the `G^n`. The `G^n` catches every `Y` slower than `-1/3`. With
  `Y` any of `C1 C2 C3 D1 D2 E1 E2 E3 Ebar F` the gun is dead (365 of 368)
  or still alive with an `E`-family accumulator growing toward it (3 `E1`
  runs, period undefined): the meeting turns the `G^n` into an `E`-family
  object, which then eats the `B`s still in flight and every later one,
  drifting away at only `8/1155` while it grows, and backs into the gun
  (traced: `E3` at 199 cells, `G^n + E3 -> E`-family at step 2,772, gun
  dead at step 8,316). With `Y = A` (26 of 44), `G1` (40 of 40) or `Bbar`
  (48 of 48) the gun lives, and in every one of those 114 runs its `A`
  stream is pristine (gun-frame period 1 right of the core). With
  `Y = G1` or `A` the `G^n` is destroyed and the `B` stream flows freely
  again. Nothing comes back from beyond the `G^n` except, in the fatal
  cases, the accumulator.
- **Junk hits [ran]** (`junkhit.py`, `out_junkhit_*.txt`, 6,000 runs, about
  4 CPU-minutes): random patches of 4–30 cells written 0–20 or 0–45 cells
  from the core block, ahead or behind, at a random time of the cycle;
  copies of the gun searched within 400 cells. Behind: the gun at `(0, 0)`
  (period 1 or 2) or dead. Ahead: the gun at `(0, 0)` (period 1, or 3 runs
  with a growing `G^n`) or dead. No shifted gun, no second gun. Positive
  controls for the shift search: a gun started 10 steps early is reported
  at `(67, -20)`, one placed 14 cells right at `(0, 14)`.
- **`Bhat` and `H` [ran]** (`out_corehit_bhat.txt`): `Bhat` behind is an
  escort (period 2) or kills (70 of 381); ahead it is inert. `H` ahead
  kills in 299 of 299.
- **Exhaustive over timings for the objects that can arrive from afar
  [ran]** (`out_corehit_exhaustive.txt`, every time `0..76`, every phase,
  two distances 14 cells apart, about 10,000 runs, 3 minutes on four
  cores): `A` ahead (319 placements: 102 delete a `B`, the rest kill),
  `A^2` ahead (312, all kill), `B` (491, all delete an `A`), `Bw10` (511),
  `Bw2` (511), `Bbar` (1,537), `G1` (6,468) behind. No shifted gun.
- **What passes the `B` stream, by catalog [ran]** (`out_catalog_X_B.txt`):
  `C1 + B = C2`, `C2 + B = D1`, `C3 + B = E1`, `E^n + B = E^(n+1)` (one
  class each), `G1 + B = G^2` (both classes), `Ebar + B = Bw10 Ebar A^2`
  (both classes; the `B` crosses as a `B^3`-width object), `F + B`: the `B`
  crosses in three of four classes (the `F` pushed 2 cells toward the gun),
  `D1 A^2` in the fourth. So the right-movers that leave a collision with a
  `B` are `A^n` and `D1`, and the next `B` turns a `D1` into an `E1`: only
  `A`s cross the stream, one `B` each, as item 2 says.
- **Why the core is rigid, as far as the runs show [hand].** The gun
  behaves as a pure source with no input port: an `A` or `B` it is
  forming is already independent of the cycle that made it, so a quantum
  that meets it annihilates it (the `B` from behind at all 77 times; the
  frontal `A` in the third of its timings that coincide with a `B`), and
  the core never learns of it. Anything that meets the core proper,
  rather than an emission in progress, destroys it; in about 42,000 hits
  nothing in between was seen, i.e. no hit that perturbs the cycle and
  lets it recover at another phase. That is what a modulated gun would
  have needed.
- **Two-object payloads by single outcome [ran]** (`payload2.py`,
  `out_payload2.txt`, 4,320 runs, about 6 CPU-minutes). A single object
  behind the gun becomes an escort or vanishes (`rule110-supply.md` §1,
  here `corehit.py` behind), so a pair either reduces to one object in
  the pristine stream or is a second object `Y` meeting a settled escort.
  The second case: an escort settled for 4,000 steps at one of three locks
  (cores ending 94, 145 and 371 cells behind the gun's core), then `Y`
  (`Ebar E1 E2 E3 F C1 C2 C3 D1 D2 G1 Bbar`, 120 each) inserted 0–60 cells
  behind it at a random time `j` in `0..153` (both phases of the escort's
  cycle) and random phase, 4,000 more steps, gun-frame period of
  `[gun - 20, gun + 900]`. Period 2 in 4,313, period 1 in 7 (escort and
  `Y` both gone), the gun alive and unshifted in all 4,320. Nothing above
  2: a second object never turns an escort into a divider.
- **Non-fatal hits are invisible on the far side, cell for cell [ran]**
  (`invis.py 924 340 1000`, `out_invis.txt`, 1 s): every placement of a
  frontal `A` (77 times, 3 phases, 2 distances) that leaves the gun alive
  (159) leaves the cells `[core + 41, core + 1000]` at step 924 identical
  to an undisturbed gun's, which covers the `A`s emitted around the hit;
  every `B` from behind (616) leaves `[core - 340, core)` identical. So
  the decoupling in item 3 is exact for the two non-fatal hits, not just
  up to the gun's phase.
