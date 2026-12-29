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

## Where it stands (2026-12-29, in progress)

- **The near field is one or two spacings wide [ran, exact CA].** Two
  `Ebar`s are a stable pair from 16–21 cells apart (by `d`), and from
  there on a single `A` at any class does exactly what two isolated
  crossings do, with one exception: `d = 35` at its tightest stable
  spacing (17.3 cells), where an `X`-class `A` (10 or 80) destroys the
  pair.
- (more below as it lands)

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
