# Rule 110 on finite rows: spacing-sensitive chemistry on an `Ebar` tape

Started 2026-12-29. Lane: the opening the tag lane left
([`rule110-tag.md`](rule110-tag.md), "What's left"). In the `X` world an
`Ebar` tape keeps its spacing exactly, so `F` writes record the data's
timing there; the question is whether any chemistry reads spacing. In
order: (1) two `Ebar`s at every gap from tight to isolated, crossed by an
`A`, staircase `A^2`–`A^4`s and compact `A^4` at every class, against the
clean model; (2) small clusters and close `A` pairs; (3) whether a
gap-dependent outcome is a read; (4) the map lane's remnant claim against
close-packed chars.

Scripts: [`scripts/rule110/spacing/`](scripts/rule110/spacing/).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## Where it stands (2026-12-29)

**The answer is yes, but not where the tag lane looked.** Near-field
chemistry, meaning collisions that aren't isolated, is almost absent: one
pair configuration in the `X` world. Spacing is read instead by ordinary
isolated two-body collisions, through the slow remnant a read leaves. A
uniform stream of single `A`s runs a sustained, clean read point on a
unary tape, and its output depends on the spacing. Two claims from the tag
and map notes fall with this: "an isolated two-body read can't see
spacing" and "every read leaves a remnant". Route (a) is still not
universal, for a different reason: every read emits at most as many data
as it consumes chars, so the hard-wired queue can't grow.

- **The near field is one spacing wide in the `X` world [ran, exact CA,
  6,000+ runs].** Two `Ebar`s are a stable pair from 16–21 cells (by `d`)
  and stay stable in triples. Against those, a single `A` at any class
  does what isolated crossings do, except at `(d, L) = (35, 259)` (17.3
  cells, the tightest stable 35). There an `X` datum destroys the pair
  and sends `A + A~w12` right and `B~w2` left. `A~w12` is an `A`-speed
  object of width 12, not two free `A`s (no superposition matches it),
  and it splits into two plain `A`s at the next char. So three data
  cross the rest of a unary tape, which keeps its spacing (checked over
  three chars): a datum tripler.
  Triples add nothing beyond that pair: all 82 `NEAR` triples contain it,
  and the 200 other `X`-world triples compose. Two `A`s compose from 20
  cells apart. The other disagreements are the clean model predicting
  its own breakdown (products landing closer than a stable pair, the tag
  lane's `Y`-world closing up). The tripler needs a written 35, which no
  catalog blank gives an `X` datum.
- **Slow remnants see spacing [ran, catalog + hand].** Moving the next
  char by the `A` period `(3, 2)` changes no `A` class, but it steps its
  class against a `D` remnant with order 10, against a `C` with order 4,
  and against an `F` with order 2. Most of those collisions annihilate
  both objects: 6 of 10 `D1` classes, 8 of 10 `D2`, 2 of 4 `C1`. Only
  `A`s go right and `B`s left. The tag lane's closure checked `A`-family
  packets hitting loop objects, not loop objects meeting the next char.
- **A read gadget [ran, exact CA = clean model cell for cell].**
  - *Inputs.* Single `A` leaders at gap `g ≡ 18 (mod 84)`, opening on a
    char at class 38 or 52; a unary tape (`d = 21`) read in pairs.
    `g ≡ 18` is the one leader class with no permanent ghost [hand].
  - *Mechanism.* Three leaders take char 1 to `D1`. The `D1` meets char 2
    and reads the within-pair separation mod 10.
  - *Outputs* (class 38, separations 32–190 cells). `n ≡ 5, 7, 9 (mod
    10)` give `Bbar` or `B~w4`: both chars gone, 7 leaders used, no data.
    `n ≡ 6` gives `B Bbar A`: both chars gone, 8 leaders used, 2 data in
    state `X`, which cross the rest of the tape. Either way the next
    pair opens at class 38 again.
  - *Conditions.* The other six `n` classes jam (`F C2`) or start an
    `A~w4` wave. Past ~190 cells the remnant at contact moves round the
    loop (`C2`, `C1`, `F`, then `D1` again), each band with its own
    period and good routes. The spacing between pairs doesn't enter.
  - Checked on six words of up to 12 pairs with random gaps between
    pairs (32–130 cells): every char consumed, nothing left over, data
    exactly at the `1`s.
- **Every read leaves a remnant: false [ran].** False in the clean model
  (the gadget above) and also for close-packed chars (the tripler;
  `A2s + (21, 273)` at class 34 gives one `A~w12` going right and nothing else; tight
  non-pairs decay to `B + 2A`).
- **What's left [hand + open].**
  - Every good route seen (`g ≡ 18`, both opening classes, all bands)
    emits 0 or 2 data per pair. With one char written per datum, a `1`
    writes one pair and a `0` nothing, so the hard-wired tag system's
    queue never grows. A plain `A` emitted by a remnant–char collision is
    at most one per collision [ran, catalog], and leaders pass at most
    twice after an imprint [hand]. A route with 3 or more data hasn't
    been seen.
  - Growth needs one of: a route with ≥ 3 data; a write of two chars per
    datum (`A + E3 → Ebar A` keeps the datum, but `E3` writes 77 or 7,
    which kill or flip `X` data; that is the blank lane's question); a
    writable tight 35-pair for the tripler; or leader words with
    structure (period 2 or more), the program in the leaders rather than
    the chemistry.

## Method

- **Configurations [hand].** Ebar2 against Ebar1 is a vector `w` mod the
  Ebar period `(30, −8)`, ether-consistent. `L = 4 wt + 15 wx` is exact
  and is 15 times the separation in the tape frame. Moving Ebar2 by the
  `A` period `(3, 2)` keeps every `A` class and adds 42 to `L`, so for each
  phase difference `d = φ(w) mod 84` there is one configuration every 2.8
  cells, and a sweep over `L` at fixed `(c, d)` is exactly "the same
  isolated chemistry at a different spacing".
- **The clean model, exactly [ran].** `slib.clean` composes isolated
  two-body collisions in time order, each one run alone in the exact CA
  from 70 cells before contact (cached by class). `slib.matches` compares
  the exact run's row cell by cell with the clean products, so objects
  too close for `identify()` to separate still compare exactly.
- **Labels.** `same`: exact = clean. `unstable-out`: the clean products
  include close same-speed objects that are not stable together, so the
  clean model predicts its own breakdown (the tag lane's `Y`-world closing
  up is this). `NEAR`: the clean products are stable and the CA disagrees,
  so a collision itself is not isolated. `clean-unsettled`: an isolated
  collision in the cascade doesn't settle in the budget.

## Log (appended as work proceeds)

- **Which pairs are pairs [ran, `pairs.py`, `out_pairs_A.txt`].** First
  stable `L` by `d`: 7 → 287 (19.1 cells), 21 → 273 (18.2), 35 → 259
  (17.3), 49 → 245 (16.3), 63 → 315 (21.0), 77 → 301 (20.1). Below that
  the two cores interact on their own: some settle into one Ebar-speed
  composite (several tight `d = 7, 77` placements relax to the stable
  `d = 21, L = 273` pair), others decay with no slow remnant, e.g. into a
  `B`-family left-mover and two `A`s.
- **Single `A` against pairs, `L ≤ 900` (60 cells), every class
  [ran, `out_pairs_A.txt`; 516 same of 546].** The 30 others:
  - `NEAR`, 2 cases: `d = 35, L = 259`, classes 10 and 80 (the `X`
    classes). Clean: the pair crosses rigidly (`Ebar:78 Ebar:337`, the
    tag lane's +78 each). Exact: the pair is gone, leaving
    `B~w2 + A + A~w12`, all leaving (left, right, right). From `L = 301`
    on, the same classes cross rigidly.
  - `unstable-out`, 28 cases: the clean products land closer than their
    new `d` allows. `d = 7` and `d = 49` under classes 10/80 (the
    crossing turns `d` into 63 or 21 and closes the pair by 224 or 140
    in `L`), `d = 63` under 24, and the absorbing classes 38/52 at the
    tightest spacing (an `E2` next to Ebar2). One is worth noting:
    `d = 63, L = 315`, classes 10/80, where isolated crossings kill the
    `A` at Ebar2 (`X` on 63), but the `E2` it would make next to Ebar1'
    is unstable, and the exact run gives `Ebar-composite + A`: the `A`
    survives.
  - So in the `X` world proper (`d ∈ {21, 35}`, classes 10/80) every
    stable pair is crossed as two isolated chars except `(35, 259)`,
    which an `X` datum destroys.
- **Staircases and `A^4` against pairs [ran, `out_pairs_A2s.txt`,
  `_A3s`, `_A4s`, `_A4`].** `A2s` (absorbed by Ebar1 at every class, as
  isolated): 536 same, 10 `unstable-out`, all at the tightest spacing,
  where its `E1` remnant and Ebar2 merge. Three of those leave no slow
  object: `A2s + (21, 273)` at class 34 gives a lone `A~w12` going right,
  and at 62/76 a single Ebar-speed composite. `A3s`: 4 `NEAR`, all at the
  tightest spacing. Compact `A4` and `A4s` start long cascades (`C2`,
  `F`, `G1`, `Bbar~w2`, `B~w10` debris, then the next Ebar hits the `C2`);
  there 63 and 33 cases are `NEAR` out to `L ≈ 875`, and 120/138 are
  `clean-unsettled`. Those are mostly three-body coincidences inside the
  cascade, not pair chemistry [hand, to check].
- **Spacing is visible to clean two-body chemistry after all, through slow
  remnants [hand + ran, `remnant.py`].** An `A` sees only `d` (moving a char
  by the `A` period changes no `A` class), but a remnant of another speed
  sees the separation mod its own lattice with the Ebar: moving the next
  char by `(3, 2)` steps the remnant–char class with order 4 for `C1`–`C3`,
  10 for `D1`/`D2`, 2 for `F`. The tag lane's closure checked `A`-family
  packets on loop objects. It did not check a slow loop object hit by the
  *next* char, which is what happens when "the remnant drifts right into
  the next char". Those collisions (catalog, exact):
  - `C1 + Ebar`: 2 of 4 classes leave nothing slow (`A~w2`; `B B~w2 A`),
    2 pass the char and keep the `C1`.
  - `C2`: 1 of 4 (`B~w10`) plus one unsettled `?w4 A`; `C3`: 2 of 4.
  - `D1 + Ebar`: 6 of 10 leave nothing slow (`A~w4` ×3, `B~w4`, `Bbar` ×2,
    `B Bbar A`); 3 give `F C2`.
  - `D2`: 8 of 10; `F`: 4 of 12.
  So the map's "every read leaves a remnant" fails in the clean model too:
  the remnant and the next char can annihilate, sending only `A`s right
  and `B`s left [ran].
- **Emitted `A`s are data [ran, `emit.py`, `composites.py`].** Every plain
  `A` a remnant–char collision emits (`C1` (0,23), `C2` (0,31), `D1` (2,3),
  `D2` (3,7)) leaves at `s = 59`, the `X` state, against the char it
  destroyed, so it crosses any `X` tape downstream unchanged. No emitted
  composite (`A~w2`, `A~w4`, `A~w10`, `A~w12`, `A4`) crosses an `X` tape;
  each is absorbed by the next char, usually into a new `D1`, so composites
  start a wave that eats the tape.
- **On a unary tape both crossing states are rigid [hand, from the tag
  lane's table].** `X` crosses a 21 at class 80 (+78), `Y` at class 24
  (−62); on an all-21 tape every char moves the same amount per `A`, so
  any mix of `X` and `Y` data keeps the spacing exactly.
- **Ghosts and the leader gap [hand].** With uniform leaders at gap `g`,
  after a crossing at class `c` the next leader meets that char at class
  `eps(c) + 35 − g`. For `g ≡ 18 (mod 84)` a char is crossed at most
  twice running; every other leader class mod 84 (`g ≡ 4 mod 14` for
  ether) has a crossing cycle, so a single crossing at the wrong class
  makes a permanent ghost and the whole unary tape floods.
- **A sustained read point, exact [ran, `readpt.py`, `multi.py`,
  `routes.py`; `out_routes_606.txt`].** Single `A` leaders at `g = 606`
  (≡ 18), the first at class 38 on char 1, against a unary tape read in
  pairs. Three leaders take char 1 to `D1` (`Ebar → E2 → E1 → D1`); the
  `D1` runs right into char 2 and reads its separation mod 10. Periodic in
  `n` (separation `L = 273 + 42 n`) from `n = 5` (32 cells) to 170 cells:

  | `n mod 10` | `D1 + char 2` | data out | leaders used | next pair opens at |
  |---|---|---|---|---|
  | 5, 7 | `Bbar` | 0 | 7 | class 38 |
  | 9 | `B~w4` | 0 | 7 | class 38 |
  | 6 | `B Bbar A` | 2 (`X`) | 8 | class 38 |
  | 0, 3, 8 | `F C2` | jam (a leader sink; non-isolated) | | |
  | 1, 2, 4 | `A~w4` | wave into the next pair | | |

  In the four good classes the exact CA agrees with the clean model cell
  for cell over three pairs, nothing is left behind, and the read point is
  back at class 38. The `B`-family exhaust goes left and eats leaders
  (`Bbar → B~w10 → B~w2 → B → ∅`, one leader each). In the `B Bbar A`
  route the emitted `A` and the next leader both cross the rest of the
  tape at class 80. The spacing between pairs doesn't enter. Opening at
  class 52 gives the same table shifted by 3 in `n`.
- **Every leader gap class mod 84 [ran, `routes.py`, `out_routes_wide.txt`;
  12 gaps × 6 opening classes × 10 separations].** Only `g ≡ 18`
  (438, 606, 690) has good routes. Each of them gives the same table as
  606 at opening classes 38 and 52, while the crossing opening classes
  (10, 24, 66, 80) pass 1–3 leaders and then open at 38 or 52.
  `g ≡ 4` (760) has exact routes that open the next pair at the other
  class (38 → 52), so it may be a two-state reader; not followed.
- **Long separations [ran, `out_routes_606_far.txt`].** At `g = 606` the
  remnant char 2 meets depends on how many leaders reach char 1 first:
  `D1` up to 190 cells, then `C2` (195–273, period 4: `B~w10` good, 0
  data), `C1` (276–357, period 4: `B B~w2 A` good with 2 data, `A~w2`
  sometimes good with 0), `F` (354–393, period 2: nothing good), then
  `D1` again from 393 cells.
- **Long tapes [ran, `longtape.py`].** Words `0110100111`, `1111111111`,
  `0000000000`, `1010010110`, `0011101100`, `111000111000` (`1` = within-pair
  `n = 6`, `0` = 5, 7, 9 in turn, gaps between pairs random in
  32–130 cells): exact CA = clean model cell for cell, every char
  consumed, nothing left. The two data of a `1` reach the far end about
  1,255 steps apart (the emitted `A`, then one leader).
- **The `A~w4` wave [ran, `multi.py`].** `n ≡ 1 (mod 10)`: the composite
  turns char 3 into `D1` with no leader, that `D1` reads char 4, and the
  read point is back at class 38 after 7 leaders and 4 chars, with one
  datum through. `n ≡ 2, 4` instead leave `C1`/`F` debris that jams.
- **Ebar triples [ran, `triples.py`, `out_triples.txt`; 5,766 runs].**
  Every triple of stable gaps up to 32 cells is stable. 4,346 compose,
  1,338 are `unstable-out`, and 82 are `NEAR`, all containing the
  `(35, 259)` pair. With `(35, 259)` first and 21s after it, an `X`
  datum gives `B~w2` plus three plain `A`s that cross every later char
  (1 or 3 chars, gaps 21–71 cells), the tape's spacing kept.
- **Close `A` pairs [ran, `apairs.py`, `out_apairs.txt`].** Two `A`s
  against a single char and against six `X`-world pairs: `NEAR` only at
  `g ≤ 60` (20 cells), where the second `A` enters the first collision
  before it settles (`E1` in place of `E2 + A`).
