# Rule 110: do finitely many clean gliders collide only finitely often?

Started 2026-12-29. Lane: the map lane's conditional theorem
([`rule110-map.md`](rule110-map.md) §4) turns on a *clean
finite-interaction lemma*: finitely many catalog gliders on ether, with a
null front and no gun, collide only finitely often. If it holds, `eventD`
is decidable on such rows, so `R110.Universal R110.eventD` would need a
non-clean object (a bound state such as Cook's gun) or a lit front. This
lane tries to prove the lemma, refute it, or find the exact collision
family that blocks the argument. Background: the wall lane's two-glider
catalog ([`rule110-wall.md`](rule110-wall.md) §3, §8), the swap lane's
world-line catalog (`scripts/rule110/swap/st.py`, `catalog.py`), the
supply lane's cascade model ([`rule110-supply.md`](rule110-supply.md)),
and the literature lane's `H` and `Bhat`
([`rule110-literature.md`](rule110-literature.md)).

Scripts: [`scripts/rule110/finite/`](scripts/rule110/finite/).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## Where it stands (2026-12-29)

Work in progress; see the log.

## Log (appended as work proceeds)

- Read `rule110-map.md` (whole), `rule110-wall.md` (whole),
  `rule110-supply.md` (whole), the swap lane's `st.py`, `catalog.py`,
  `lib2.py` and its `A + X` tables, the supply lane's `cascade.py`, the
  literature lane's `H`/`Bhat` entries and the program lane's
  `C`-displacement entry.
- **A complete two-body catalog over the clean base set [ran]**
  (`finite/fullcat.py`, 5 s). Base set: `A D1 D2 C1 C2 C3 F H E1 E2 E3 E4
  E5 Ebar G1 B Bbar Bhat` (Cook's catalog, the literature lane's `H` and
  `Bhat`, `E^n` to 5). Every approaching ordered pair (131 pairs), every
  collision class (727 classes; each pair has exactly `|det|/14` classes,
  Cook's cross-product count, checked by `finite/coverage.py` for all 431
  pairs in the three catalogs below). Earlier catalogs skipped `A + D`
  chases: `A + D1 -> C2` and `A + D2 -> D1`, one class each.
- **The catalog is not closed under its own products [ran]**
  (`finite/kinds.py`). Of the 727 classes, 287 give only base gliders
  ("strict"), 331 give a compact same-speed train among the products
  (`A_w12` two `A`s too close to resolve, `B_w10` three `B`s, `A_w4` three
  `A`s, ...), 85 give other compounds (adjacent `C`s, `Ebar` pairs,
  `Bbar`-family objects of new widths), 24 are unsettled. So "every
  collision isolated, two-body, products from the catalog" fails to be a
  closed model on the first collision in 45% of classes; the statement has
  to say what happens to compounds.
- **No gun from a two-body collision [ran]** (`finite/unsettled.py`,
  `track.py`). The 24 unsettled classes, rerun to 10,000 steps: some
  settle into base gliders; the rest leave one unidentified object moving
  at exactly `-1/2` (a `B`-family compound with a period outside Cook's
  list) or two `Ebar`s 28 cells apart. No list grows, so no class makes a
  gun. Cook's gun needs three bodies (`D1 + C1 + Ebar`, wall lane §4).
- **Three models, made exact [hand].** A configuration is ether with
  finitely many instances (type, world-line offset), a null front on the
  left (nothing enters; left-movers leave for ever) and `W` on the right
  (`A + W -> W`, `D + W -> F + W`, `W` restored; parked `C`s stay put).
  1. *Strict*: types are base gliders and the `E^n`, `G^n` families; an
     evolution is clean while every collision is a catalogued two-body
     class whose products are all base gliders. A compound product ends
     the model.
  2. *Dilute* (a signal machine): as strict, but a compact `A`- or
     `B`-train product is split into its members, each then colliding on
     its own. A well-defined idealization, unfaithful exactly where trains
     are compact.
  3. *Compound*: every product is an object in its own right, compound
     trains included, with its own catalog. Faithful to Rule 110 as long as
     objects meet two at a time; its type set is open-ended.
  The map lane's lemma is model 3. The conditional theorem needs the model
  the encoding's rows actually stay in, so model 1 alone covers a thin set
  of rows.
- **Linear energies fail in every model [ran]** (`finite/lp.py`). An
  energy `e >= 0` per type that every non-crossing rule lowers by 1
  (crossings paid by the inversion count) doesn't exist. Strict model,
  Farkas certificate `C1 + F -> Ebar C2` with `C2 + Ebar -> F C1`: a
  left-mover flipping a row of `C`s as it passes, which a type-level
  energy can't tell from a cycle. Dilute model: `Ebar + B -> B^3 Ebar A^2`
  (a `B` multiplier with the `Ebar` restored) plus `E^n` charging.
- **A two-body potential for the strict base model [ran, LP]**
  (`finite/lp2.py`). `Psi = sum e(type g) + sum over ordered pairs (g left
  of h) w(type g, type h)`, `e, w >= 0`, `W` a glider fixed at the right
  end. A collision lowers `Psi` by 1 in every context iff no third type on
  either side gains pair weight and the collision's own terms drop by 1
  (constraints listed in the script). Feasible over the 25 base types (268
  strict rules), so **every strict-clean evolution among the base types
  has finitely many collisions**; still feasible with `E6`-`E16`, `G2`,
  `G4`, `G6`, `G7` added. Infeasible with `G5` (or `G3` beside the `E`s).
  `G5` (width 0, from `G1 + Bbar` or `G4 + B`) is absorbed whole by every
  `E^n`, `Ebar`, `F`, `H`, `D1` and `A` in some classes, and its
  certificate is a mixture of cheap absorptions with spectator terms, so
  it reads as the potential being too coarse rather than an engine.
  Dilute model: infeasible, because the multiplier forces `w(Z, B) = 0` for
  every `Z`, and then `Ebar + B` can't pay.
- **The multiplier is an artifact of the dilute model [ran]**
  (`finite/compounds.py`, the ten most frequent compounds catalogued
  against the base set, 2 s). A compact `B^3` meeting an `Ebar` is not
  three `B`s in a row: `Ebar + B_w10 -> B Bbar Ebar A A` (both classes), and
  compact `B^2` destroys the `Ebar` (`B G1 F A^3`). Real chemistry still
  multiplies (`B^3` in, `B`, `Bbar` and `A^2` out), but by its own rules.
- **Restored right-to-left reflectors exist among compounds [ran]**
  (`finite/reflectors.py`). Among base gliders the only collision that
  turns a right-mover back and keeps its partner is `W`'s `D -> F`. With
  compounds there are five:
  `A_w10n11 + F (2,2) -> Bbar_w10n19 F` (compact `A^4` bounced as one
  `Bbar`-family glider), `A_w12n13 + Ebar (1,8) -> B_w2n8 Ebar A_w10n11`,
  `D2 + B_w10n7 -> B_w10n7 Ebar A_w12n17`, `D1 + Bbar_w8n25 -> Bbar_w8n25 F
  A^4`, `D2 + G1 (1,57) -> B B^2 G1 C2 A`. Restored left-to-right
  reflectors are common (`Ebar`, `F`, `E1`, `H`, `C2`, `G1` reflect `B`s,
  `G^n`, `Bbar`-family objects). So "`W` is the only free mirror", the
  natural route to the lemma, is false in the compound model.
- **The cavities those reflectors suggest don't close [ran + hand].**
  Same-speed pairs (periodic cavities): at speed 0 and `1/5` there is no
  right-to-left catalyst; at `-1/2` reflected signals can't catch the left
  catalyst; at `-1/3` the `G1`'s reflected `B`s are absorbed by the left
  `G1`; at `-4/15` the `Ebar`'s reflected `B^2` destroys the left `Ebar`; at
  `-1/9` no `F` reflects `Bbar_w10n19` and survives. Growing cavities: `G1`
  (left) with `F` (right) is the one pairing whose types match, and it
  breaks at the return: `G1 + Bbar_w10n19 -> G1 A^3 A`, and `A_w4n12 + F`
  destroys the `F` in every class. Shrinking cavities close in finitely
  many bounces. Leaks going inward (the single `A` from `Ebar +
  Bbar_w10n19 -> B G1 Ebar A`) kill the far catalyst.
