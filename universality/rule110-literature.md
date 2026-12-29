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

**Nothing published gets around the barrier.** Each of the four ways
around it was looked for in the literature, and each candidate the
literature offers was run through the lanes' simulator or class
arithmetic.

1. **A gun of another velocity, a stationary one above all: none
   published [read].** Cook 2004 (Fig. 4), NKS pp. 292–293 and notes,
   McIntosh's RULE110W (nodes 48–50), Martínez et al. 2006–2016 (IJUC
   Table 2; arXiv:0706.3348 Table 2; arXiv:1609.05240, "all known
   particles, and generators of particles"), and two Gemini scans
   through December 2026 (one aimed at gun catalogs, collision-built
   guns and the Life community) list one gun, Cook's `(77, -20)`, and its
   `Ebar`-escorted `gun^n`.
2. **A gun or bound state whose output has period 3 or more: none
   [read + ran + hand].**
   - `gun^n` is the supply lane's escort (IJUC 2006 describes the lock),
     so period 2. Docked `Ebar`s, one or two at every phase 0–80 cells
     behind the core, give gun-frame period 1, 2 or a dead gun (11,130
     runs).
   - The `(0, 9)` "boundary gun" of IJUC 2006 is a whole-line periodic
     pattern with no ether in it. Since 9 isn't an ether period, a version
     in ether would have to emit, i.e. be a stationary gun, which nobody
     has.
   - Martínez et al.'s meta-gliders, black holes, fuses and flip-flops
     (JCA 2007) are fed from both sides; on a finite row such a reaction
     sits left of the gun, behind its `B`s.
3. **A collision table that makes a pluggable stream from period-2
   streams: the published table is the catalog already in use
   [read + ran + hand].**
   - The ATLAS of all binary collisions (Martínez and McIntosh 2001, its
     18 solitons listed in arXiv:1301.6258) lets an `A` through exactly
     two gliders, `G` and `Ebar` (four phases). Those are the swap
     catalog's `G1` class and `Ebar`'s four, so the clean model's
     transducers are the published ones.
   - The two Table 2 gliders the clean model lacked never let an `A`
     through: `H` in 17 of 17 classes (matching the ATLAS figure by
     figure) and `Bhat` in 3 of 3.
   - Nothing in the literature tabulates stream-on-stream collisions, and
     a finite row has no second stream to collide: a second gun's `B`s
     cancel the first gun's `A`s one for one (McIntosh node 49), so the
     wall sees the rearmost gun's stream and its payload.
4. **A slow glider outside the SAT windows: none below period 29, at any
   width [ran].**
   - The published gliders with lab speed in `(-20/77, 0)` are `F`
     (eaten into an `Ebar` by its first `A`) and `H` (destroyed by its
     first `A`).
   - NKS's lattice puts every other slow glider at a period
     `r (4, -2) + s (3, 2)` with `s < r < 107 s / 37`.
   - A complete de Bruijn search (`literature/dbfs.py`, controls `A`,
     `B`, `C`, `D`, `A^2`, `Bbar`, `E` all found) finds no localized
     structure in ether of period `(11, -2)`, `(18, -2)`, `(22, -4)`,
     `(25, -2)` or `(26, -6)`: all the slow-window periods below 29. The
     earlier de Bruijn work stopped at 10 generations.

**What stays open.**

- Whether Rule 110 has more gliders is open in the literature (McIntosh,
  node 50: expected, with longer periods). The floor above says how long:
  29 or more for a slow one.
- The barrier is untouched by anything published, so the supply lane's
  open routes stand: a rare bound state, objects wider than the SAT
  windows in the gun's frame, multi-glider dressings of the gun, a slow
  glider of period 29 or more. The de Bruijn floor can go further on jobe
  (memory is the limit: `(25, -2)` took 19 GB).
- A stationary gun would be a path between two periodic components of the
  `(7r, 0)` de Bruijn diagram rather than between ether and ether. That
  search is not done here **[open]**.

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
- **The archived ATLAS confirms `A + H` class by class [read].** Martínez
  and McIntosh, "ATLAS: Collisions of gliders like phases of ether in rule
  110" (2001; Wayback copy of `uncomp.uwe.ac.uk/genaro/Papers/
  Papers_on_CA_files/ATLAS/node60.html`, opened): 17 `A + H` collisions,
  Figs. 4.52–4.68, products `C2` (8), `E F D1`, `3B 2B E`, `Ebar E E`,
  `B 4B Ebar`, `Ebar Ebar C2` (2), `B B B Ebar`, `5B E` (2). These match
  `ah.py`'s 17 classes one for one (its `Ebar~w0` is an `Ebar` pair, its
  `B~w12` a `5B`, `E~w10` an `E E`; the one difference is `B 4B Ebar`
  against `B Bbar Ebar A A`, a labelling of the `B` train plus two `A`s the
  figure caption leaves out). `node57.html`: `A + Ebar` is `E2` at phases
  A, B and "A, Ebar; across" at C, D, E, H.
- **Cook's own list [read].** Cook, "Universality in elementary cellular
  automata" (Complex Systems 15, 2004; opened, PDF), Fig. 4: "all the
  known gliders that exist in the standard background", plus one glider
  gun emitting an `A` and a `B` per cycle; the gun, `H`, `Bhat^n` and
  `Bbar^{n >= 2}` "do not arise naturally". He argues in §2 for building
  from gliders that arise naturally rather than looking for new objects.
- **NKS [read].** Wolfram, *A New Kind of Science* (2002), p. 292 and its
  note "Structures [in rule 110]" (wolframscience.com, opened): 15
  persistent structures, periods `(4,-2) (12,-6)x2 (42,-14)x2 (15,-4)x4
  (30,-8) (92,-18) (36,-4) (7,0) (10,2) (3,2)`, and "the periodicity of
  the background forces all rule 110 structures to have periods and
  distances given by `{4,-2} r + {3,2} s`" with `r, s >= 0`. p. 293 and its
  note: the gun, a 41-cell block, emitting every 77 steps while moving 20
  left (outputs 107 steps apart on the right, 37 on the left). The Wolfram
  Data Repository's "Persistent Structures in Rule 110" (2017) packages
  pp. 292–296; nothing more.
- **McIntosh [read].** "Rule 110 as it relates to the presence of gliders"
  (1999–2002; live at `delta.cs.cinvestav.mx/~mcintosh/comun/RULE110W/`,
  opened): node 49, a phalanx of guns works because `A` and `B` annihilate
  but adds nothing "beyond the effect of a single gun"; node 50, when
  Cook's list was announced on Life-Mail, search programs found his
  gliders and no others, and whether more exist is open, with any new ones
  expected to have longer periods; node 48, `H` is beyond de Bruijn reach;
  node 92, the conjecture that existence of a glider of a given velocity
  is undecidable in a textured rule.
- **Gemini's scan** (`gm-20261229-072830-661c`; asked this time for gun
  catalogs, collision-built guns, stream collisions and slow gliders, with
  URLs; its reading except where re-opened here): no gun other than
  Cook's, no stationary gun, no period-3 source, no glider beyond Cook's
  list, no finite-row construction, in anything through December 2026. It
  located the Wayback copies of Martínez et al.'s IJUC 2006, ECAL 2003 and
  JCA 2007 papers, which I then opened (next entries).
- **`gun^n` is the escort [read + ran].** Martínez, McIntosh and
  Seck-Tuoh-Mora, "Gliders in Rule 110" (IJUC 2(1), 2006; Wayback
  `MARTINEZ.pdf`, opened), §"Glider gun^n": found while searching for a
  collision that makes the gun; "although the `Ebar` glider is faster than
  the glider gun, the `A` gliders periodically generated by the glider gun
  change the position of the `Ebar` in steps of two cells keeping the
  distance between both gliders", two non-crossing phases giving an `E2`
  that the stream then walks round to an `Ebar`. That is the program lane's
  lock and the supply lane's escort. Checked docked (`literature/dock.py`,
  the supply lane's `tight.period`, 6,000 steps settle, 40 gun periods):
  one `Ebar` at every phase, 0–80 cells behind the gun's core: period 2 in
  1,223 of 1,230, the gun dead in 7 (4 of them needed 30,000 steps to
  show it). Two `Ebar`s, the first at every phase and 0–60 cells, the second
  at 10 phases and 0, 7 or 14 cells after it (9,900 runs, 5 min): period 1
  (3,297; the payload is gone), 2 (6,242), the gun dead (361; the 320
  unsettled at 6,000 steps all dead by 20,000, `literature/classify.py`).
  No live gun of gun-frame period 3 or more. **[dead]**
- **Boundary "guns" at `(-10, 10)` and `(0, 9)` [read + hand].** IJUC 2006
  p. 15 (Fig. 8, de Bruijn diagrams to 10 generations) mentions
  "configurations working as glider guns" at these shifts. They are
  spatially periodic configurations of the whole line (cycles of the de
  Bruijn diagram), in which `A`s and `B`s cancel, not objects in ether.
  Martínez et al. give no ether version, and the arithmetic says what one
  would be: a lab-stationary object in ether that emits nothing has period
  `7r` (NKS's lattice), so one of period 9 has to emit, and would be a
  stationary gun. (Emitters escape the lattice: the gun's own `(77, -20)`
  is not an ether period, its emitted widths making up the difference.)
  Not a candidate as published; a stationary gun stays **[open]**.
- **Martínez et al.'s objects need two-sided feeds [read].** "Rule 110
  objects and other collision-based constructions" (J. Cellular Automata
  2(3), 2007; Wayback `objectsR110.pdf`, opened): meta-gliders (§2:
  lattices of synchronized collisions; Fig. 1(b) is the gun phalanx), six
  black holes (§5.1; "all of them absorbing only `A` and `B` gliders", e.g.
  `C1 + B -> C2`, `A + C2 -> C1`), seven eaters, seven fuses, two
  flip-flops (§5.4, "the device is not reusable"), and CTS components
  (§5.5; the cycle "between `E` and a pair of `C2` gliders, producing
  periodically one `A` glider" reads a tape of `C2` pairs). Each is fed by
  a right-moving stream from the left and a left-moving one from the right.
  In a finite row the only left-moving stream is the gun's `B`s, which
  leave it ahead (left), so such a reaction sits left of the gun, and the
  supply lane's ahead census says nothing from there gets past the gun.
  None is a source for the wall. **[dead]** as sources.
- **Gun syntheses [read].** IJUC 2006 Table A.1 lists seven collisions that
  make Cook's gun (the cleanest is the `D1 C1 Ebar` triple) and two that
  make `gun^1`; ECAL 2003 ("Production of gliders by collisions in Rule
  110", Wayback `prodGliders_LNCS.pdf`, opened) the first, from natural
  gliders. They make the one gun; they would matter to a layout that builds
  guns, not to the stream's period.
- **Slow gliders by de Bruijn diagram, every width [hand + ran].** NKS's
  lattice gives the slow window exactly: a glider's period is
  `(p, d) = r (4, -2) + s (3, 2)`, and `-20/77 < d/p < 0` holds iff
  `s >= 1` and `s < r < 107 s / 37`. The periods, by `p`: `(11, -2)`,
  `(18, -2)`, `(22, -4)`, `(25, -2)`, `(26, -6)`, `(29, -4)`, `(32, -2)`,
  `(33, -6)`, `(36, -4)` (`F`), `(37, -8)`, ...; `H` is `r = 17, s = 8`.
  So the smallest is `(11, -2)`, one step past the 10 generations Martínez
  et al.'s de Bruijn diagrams reached (IJUC 2006 Fig. 8), and McIntosh's
  remark that new gliders would need longer periods has a concrete floor.
  `literature/debruijn.py` decides each `(p, d)` completely: windows of
  `2p + 1` cells with `f^p(w) = w[p - d]` are the edges of a de Bruijn
  diagram whose bi-infinite paths are the `(p, d)`-periodic rows; ether is
  a 14-cycle in it, and a localized structure with ether on both sides (any
  width, any number of objects, extended families included) exists iff
  some non-ether node is reachable from the cycle and co-reachable to it.
  `literature/dbfs.py` is the same search by frontier BFS from the ether
  cycle, so only reachable nodes are built. Both agree on every control.
  - Controls (found, and each witness re-checked by the swap lane's
    `st.periodic`): `(3, 2)` `A` (12 non-ether nodes), `(4, -2)` `B` (26),
    `(7, 0)` `C`s (488), `(10, 2)` `D`s (1,838), `(6, 4)` `A^2` (111),
    `(12, -6)` `Bbar` and `B` trains (7,121), `(15, -4)` `E`s (27,471;
    forward set 1.04 M).
  - **`(11, -2)`, `(18, -2)`, `(22, -4)`, `(25, -2)`, `(26, -6)`: no
    localized structure at all** (0 nodes each; forward sets 3,972,
    669,098, 3.95 M, 69.5 M and 8.99 M; 0.03 s, 0.6 s, 4.7 s, 109 s and
    11 s once membership went to binary search). These are all the
    slow-window periods below 29, so **any glider of Rule 110 ether with
    lab speed strictly between `-20/77` and `0` has period at least
    `(29, -4)`**, and the published ones (`F` at 36, `H` at 92) are the
    only ones known.
  - Cost: `(25, -2)` peaked at 19 GB resident, so `(29, -4)` (forward set
    likely several hundred million) is past the Mac; windows above 63 bits
    (`p >= 32`, `F` included) need a wider word than `uint64`. On jobe, or
    with a hashed visited set, the floor could go further; the reachable
    sets grow about 1.6-fold per unit of `p`, unevenly (`(26, -6)` is
    eight times smaller than `(25, -2)`).
- **The Life community, per Gemini** (`gm-20261229-074946-7a24`, a
  follow-up aimed at LifeWiki, the ConwayLife forums, Golly and
  spaceship-search pages; its reading, with these openings reported):
  LifeWiki's `OCA:Rule_110` is a stub, unchanged January 2024 to November
  2025 (Wayback; live `conwaylife.com` sits behind a bot gate), with no
  glider or gun catalog and no search results. The forums couldn't be
  searched; the one 1D thread LifeWiki links (`t=5989`, oscillators on a
  `0` background) is unrelated. Golly 5.1's `Patterns/` (Gemini cloned
  it) has no native `W110` pattern, only 2D rules emulating Rule 110.
  There is no Catagolue `w110` census. Esolangs' `W110` stub (September
  2026) says Rule 110 isn't known to be universal from a finite pattern.
  MathOverflow 437823 (2023) asks about growing `E` structures in ether
  crossed by `A` or `B` streams, not about new gliders. The only
  exhaustive-search bounds anywhere are McIntosh's 6 generations
  (RULE110W node 27), Martínez et al.'s 10 (IJUC 2006) and unquantified
  1990s searches (Winfree; Life-Mail) that found Cook's list. So
  `dbfs.py`'s floor at `p = 29` for slow gliders is, as far as anyone
  located, the first exhaustive result past 10 generations. **Nothing
  new.**
