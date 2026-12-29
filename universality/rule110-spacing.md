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
