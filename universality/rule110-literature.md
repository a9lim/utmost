# Rule 110: the literature read against the supply barrier

Started 2026-12-29. Lane: what the published Rule 110 literature (glider
and gun catalogs, collision tables, guns built by collisions) has that the
supply lane's barrier ([`rule110-supply.md`](rule110-supply.md), "Where it
stands") doesn't already cover: a gun of another velocity, a source of
period 3 or more in a frame the wall can use, a collision table that turns
period-2 streams into a pluggable one, or a catalogued glider outside the
SAT windows. Each candidate is checked against the lanes' own simulator
and class arithmetic before it counts. Earlier literature scans (all
through Gemini, all asking for "another gun"): `rule110-wall.md` §4,
`rule110-cook.md` log, `rule110-engine.md` log, `rule110-eventd.md` log,
`rule110-program.md` log.

Scripts: [`scripts/rule110/literature/`](scripts/rule110/literature/)
(they import the swap lane's `st.py`/`catalog.py` and the supply lane's
`cascade.py`). Papers are downloaded to the session scratchpad, not
committed. Marks: **[read]** (opened and read here), **[ran]**, **[hand]**,
**[open]**, **[dead]**; "per Gemini" where only Gemini's reading stands.

## Where it stands (2026-12-29)

In progress.

## Log (appended as work proceeds)

- Read `rule110-supply.md`, the heads of `rule110-program.md`,
  `rule110-source.md`, `rule110-eventd.md`, `rule110-engine.md`, and the
  literature entries in the wall, cook, engine, eventd, program and swap
  notes.
- **A gap in the clean model [hand].** The supply lane's catalog of
  objects an `A` can meet is `Ebar E1 E2 E3 C1 C2 C3 D1 D2 F G1 Bbar`.
  Cook's `H` glider (period `(92, -18)`, Cook 2004 Fig. 5; Martínez et
  al.'s Table 2 gives speed `-18/92 = -0.1957`, width 39–53 cells) is not
  in it, and its lab speed lies in the slow-mover window `(-20/77, 0)`.
  It is also outside the mover SAT's reach: commensurate with the gun's
  stream only at `107 H` periods `= 119` gun periods
  (`P = b g + a (3, 2)` with `b = 119`), against `b = 1, 2` searched.
  `A + H` has `|phi(92, -18)| / 14 = 238 / 14 = 17` classes (Cook's
  cross-product count), a prime, so if `A`s cross `H` the class map is a
  map on up to 17 states rather than the `Ebar`'s 6, and its live cycle
  need not have period 2.
- **`H` registered [read + ran]** (`literature/hreg.py`). Martínez,
  McIntosh, Seck-Tuoh-Mora and Chapa-Vergara, "Determining a regular
  language by glider-based structures called phases fi_1 in Rule 110"
  (arXiv:0706.3348; opened, PDF): Table 2 lists every glider then known
  with speed and width, the only gun being the `-20/77` one; App. A.15
  gives all of `H`'s phases as strings in their ether
  `e = 11111000100110`. `e^k H(A, f1_1) e^k` is exactly
  `(92, -18)`-periodic, not `(46, -9)`-periodic; Cook width 11, core 23–38
  cells over its 92 phases.
- **`A + H` never crosses [ran]** (`literature/ah.py H`, 0.1 s). All 17
  classes destroy the `H`: 9 give a lone `C2`, the others `E1 F D1`,
  `B B B Ebar`, `Ebar C2`, `B E1`, `Ebar E`-family, `B Bbar Ebar A A`.
  None leaves an `H`. So `H` is not a slow mover in any `A` stream: the
  first `A` kills it. **[dead]** as a stateful clean stage.
- **`A + Bhat` never crosses [ran]** (`Bhat` from App. A.5, period
  `(12, -6)`, Cook width 11): its 3 classes give `C2`, `Ebar` plus an
  `A`-family product, `C2`. With the swap lane's `A + E^n -> E^{n-1}`
  (`n >= 4`, `rule110-swap.md` §1) and `A + G^n` (`n = 2 .. 5`, no
  crossing, supply lane), every glider in Martínez et al.'s Table 2 is now
  in the clean model, and an `A` crosses only `Ebar` and `G1`.
- **The published atlas agrees [read].** Martínez, Adamatzky and Chen, "On
  soliton collisions between localizations in complex elementary cellular
  automata: rules 54 and 110 and beyond" (arXiv:1301.6258, §3.1; opened,
  PDF): from Martínez and McIntosh's atlas of all binary collisions of
  basic gliders ("ATLAS: Collisions of gliders like phases of ether in
  rule 110", 2001) they list the 18 binary solitons (collisions in which
  both gliders survive) of Rule 110. Those with an `A` are `A + G` (one)
  and `A + Ebar` (four, at `Ebar` phases A, B, C, H), exactly the
  catalog's `G1` crossing class and `Ebar`'s four crossing classes. The
  others are `C1/C2 + Ebar`, `C1/C2 + F`, `F + B`, `F + Ebar` (seven), plus
  a pseudo-soliton (`F` recovered after a `B` and a `Bbar`). So the clean
  model's transducer catalog is the published one; the literature has no
  further glider an `A` passes through. The atlas covers basic gliders
  only, not extended ones (`E^n`, `G^n`, `Bbar^n`, `gun^n`).
- **One gun, through 2016 [read].** Martínez, Adamatzky and McIntosh, "A
  computation in a cellular automaton collider rule 110" (arXiv:1609.05240,
  §1.2; opened): "Figure 1.2 shows all known particles, and generators of
  particles, or glider guns", and the set is `{A, B, Bbar^n, Bhat^n, C1,
  C2, C3, D1, D2, E^n, Ebar, F, G^n, H, gun^n}` with one gun row
  (`-20/77`) in Table 1.1. Hajizadeh and Lawrence, "Boulder Dash is
  Turing-complete" (arXiv:2612.35115, §9; opened) build that gun from the
  `D1 C1 Ebar` triple and use Cook's periodic-background theorem for
  universality. Noronha, "A repeating sequence of simple rules creates a
  universal computer" (arXiv:2610.09879; opened) emulates Rule 110 by
  three rules alternating in space and has nothing on guns.
