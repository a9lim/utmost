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

**The statement.** A *model* is a set `T` of glider types with the
catalogued two-body classes among them. A configuration is a null front,
ether holding finitely many objects (type in `T`, world-line offset), and
`W` (`A + W -> W`, `D + W -> F W`). An evolution is *clean in `T`* while
every event is an isolated collision of two adjacent approaching objects
whose outcome is the catalogued class and whose products are all in `T`.
**Lemma(T):** every evolution that stays clean in `T` has finitely many
events. A product outside `T`, a three-body meeting or an uncatalogued
outcome is an exit, detectable when it happens.

**Proved for T1 [ran, exact certificate].** T1 = `A B Bbar Bhat C1 C2 C3
D1 D2 E1..E16 Ebar F G1 G2 G4 G6 G7 H` (33 types, all approaching pairs
catalogued, 791 rules). A two-body potential `Psi = sum e(type) + sum over
ordered pairs w(left type, right type)` with rational weights drops by at
least 1 at every event in every context (checked exactly, `lp3.py`), so a
row of `n` objects that stays clean in T1 has at most about `65 n^2`
events. So `eventD` is decidable on such rows, and any reduction showing
`R110.Universal eventD` has to produce rows that leave clean-T1: a
three-body event, a compound product, or a type such as `G3`, `G5`,
`E17`.

**Beyond T1 it is open, and the obstruction is exact.** 45% of
catalogued classes give a compound product (compact `A`/`B` trains,
adjacent `C`s, `Ebar` pairs), so no finite `T` closed under the catalog
has turned up; and once compounds or `G5` are in, no additive potential
of order 2 or 3 exists (LP certificates). The smallest certificate is an
`A` pump: nine rules that restore every catalyst and net-produce `8 A + B`
at the level of types. In the dilute (signal-machine) model, `Ebar + B ->
B B B Ebar A A` gives exponential cascades, so no potential of any order
exists there and finiteness would need a well-founded order (matrix
interpretations, RPO) on the string rewriting system the catalog defines.
That system has loops in the dilute and compound models; the shortest one
(`C1 D2 Bbar`) is not realised in Rule 110 at any phase. Restored
right-to-left reflectors exist among compounds (five), but no cavity built
from them closes. No two-body collision of catalogued types makes a gun.
No counterexample to the lemma has been found.

**Past T2 [ran, exact; open].** The smallest model with the `C3` cavity,
T2 + `Bbar_w10n19`, reduces exactly to finitely many events of 15 rules
that make or destroy `Bbar_w10n19` outside the cavity: once the cavity's
objects are marked by provenance an order-2 potential ranks everything
else, and each cavity turns `v_3(w_0 - 11) + O(1)` times. No order-2
potential bounds the 15. A cavity with turn ratio `p/q` runs at most
`v_q(w_0 - w*) + O(1)` turns, and the catalogue has no other ping-pong
with an integer ratio and matching types. On the way, the far-field
enumeration found the first port: far `Ebar`s switch the lit front's
converter between `E3` and the `(5)` emitter ("Q1 past T2" below).

**The switch [ran; hand].** A `G1` is the one catalog object that `E3`'s
stream turns into a writing `Ebar`, and one `G1` in a finite row switches
`E3` to `(5)`, after which its own `C1` eater switches it back. Everything
in either stream reaches the converter or vanishes, and arrivals use it
up, so a row writes the register finitely often: Q3 holds in a weaker form
(ports are worked finitely often), and Q stands. A loop that never ends
needs a persistent left-sender receding no faster than its converter; none
was seen ("The switch" below).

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
- **The strict-model theorem, checked exactly [ran]** (`finite/lp3.py`, a
  few seconds). Same potential as `lp2.py`, with `W`'s terms folded into the
  term they always ride with (sound: `W` is once, at the right end, in every
  configuration), the LP solution rationalised (denominators `<= 10^4`) and
  every row re-checked in exact arithmetic. Verified for the 290 strict rules
  of the base catalog, and for **T1** = `A B Bbar Bhat C1 C2 C3 D1 D2
  E1..E16 Ebar F G1 G2 G4 G6 G7 H` (33 types, 791 rules; every approaching
  pair of T1 is catalogued, checked). Weights are at most `912/7`, so a
  configuration of `n` objects has at most about `65 n^2` events while it
  stays strict-clean in T1. `G5` breaks it (infeasible with `G5` alone
  added), and so does `G3` beside `E10`-`E16`.
- **No lexicographic two-body ranking either [ran]** (`finite/lex.py`).
  Rank the rules a potential can make strict while keeping all others
  non-increasing, remove them, repeat. Strict model with every family type
  (1,042 rules): 203 ranked, then a neutral core of 839. Compound model
  (base + the ten compounds, 1,066 rules): 352 ranked, neutral core 714.
- **Single compounds [ran].** Base types plus one compound (rules whose
  inputs and products all lie in the set): `A_w12n21` or `A_w4n12` keep a
  two-body potential; each of the other eight (`A_w10n11 A_w12n13
  A_w12n17 B_w10n7 B_w12n6 B_w2n8 Bbar_w10n19 Bbar_w8n25`) kills it.
- **The smallest certificate is an `A` pump [ran + hand].** Base +
  `B_w2n8` (compact `BB`): 11 rows. Nine rules with `H` as right
  spectator, in proportions 3,2,2,1,1,1,1,1,1,
  `D2 + G1 (1,57) -> B BB G1 C2 A`, `C1 + E1 -> C2 D2 A`, `C2 + BB -> E1`,
  `C2 + B -> D1`, `F + BB -> D1 A`, `D1 + B -> E1`, `D1 + E1 -> G1 A`,
  `C2 + G1 (4,1) -> Ebar C1 D2 A`, `C2 + Ebar -> F C1`,
  restore every catalyst (`D2 G1 C1 C2 E1 D1 F Ebar BB`) and net-produce
  `8 A + B`: a type-level perpetual motion. `H + G1 -> B G1 Ebar Ebar C2`
  (two `Ebar`s every `A` on its left must cross) turns the free `A`s into
  owed crossings. **Order 3 doesn't help [ran]**: the three-body LP on the
  same set (7,619 weights, 328,347 rows, 4 CPU-minutes) is infeasible.
- **Why potentials have to fail in the dilute model [hand].** In
  `Ebar + B -> B B B Ebar A A` (both classes) the spectator rows for any
  additive potential of any order `k` force every weight with an `A` or a
  `B` in a spectator-free slot to zero (`3u(..B..) + 2u(..A..) <= u(..B..)`),
  by induction down to order 1, and then the own term is `2e(A) + 2e(B) >=
  0`. Underneath: a potential of order `k` bounds events by `O(n^k)`, and
  the dilute model has exponential cascades (one `B` through `k` `Ebar`s
  leaves as `3^k`). So a finiteness proof there has to be a well-founded
  order, not a potential.
- **The models as string rewriting systems [hand]** (`finite/srs.py`). A
  configuration read left to right is a word over the types with `W` last;
  an event rewrites an adjacent approaching pair `x y -> P`, one rule per
  catalogued class. This type-level system over-approximates the real one
  (it lets any class and any order of events happen), so its termination
  implies the lemma for the model; the potentials above are polynomial
  interpretations of it. Matrix interpretations, RPO/KBO and dependency
  pairs (TTT2, AProVE, Matchbox; none installed here) prove termination
  with exponential derivations, so they're the tools that could go past
  T1. **[open]**
- **Type-level loops [ran]** (`finite/loops.py`, under a second each). A
  loop `u ->+ s u t` from seeds of length `<= 3` (words up to 12, depth
  12): none in the strict model with families; two in the dilute model;
  seven in the compound model (for example `C1 F F ->+ BB C1 F F C2 C1` in
  11 events). None among the pump's letters (seeds to length 5, words to
  14, depth 16).
- **The shortest loop isn't realised [ran]** (`finite/bouncer.py`, 2 s).
  Dilute loop `C1 D2 Bbar -> C1 B G1 F AAA -> C2 G1 F AAA -> Ebar C1 D2 A F
  AAA -> Ebar C1 D2 Bbar C2 AAA` needs `D2 + Bbar` in one of three
  classes, `C2 + G1` in class `(4,1)` (1 of 7) and `A + F` in class
  `(2,26)` (1 of 6); the only free parameter after the first class is
  where `C1` sits on the `B`'s world-line, which steps the `C2 + G1` class.
  Every choice (3 classes, `C1` at up to 62 offsets along the line, every
  `C2 + G1` class among them) runs in Rule 110 to a handful of gliders by
  step 4,000, with no second cycle; most are quiet by step 1,500. **[dead]**
  The class sequence a type-level loop needs is a statement about phases
  and distances, and here geometry refuses it.

## Q1 beyond T1 (Q1 lane, 2026-12-29)

The map's §4 piece Q1, past T1: the compound model's loops, and a
termination order for the rest. Scripts in `scripts/rule110/finite/`
(`wl.py`, `explore.py`, ...); catalogues `base.pkl`, `comp1.pkl`, `fam.pkl`
as the lanes above made them (`fullcat.py`, `compounds.py`, `families.py`).

- **A phase-exact SRS [ran]** (`finite/wl.py`). Every object carries its
  world line `v` (st.py's convention), so an adjacent approaching pair has
  exactly one class, and the products' world lines are the catalogue run
  translated by the vector carrying its inputs onto these. What is still
  abstracted is order (any adjacent approaching pair may fire next) and
  distance (events assumed isolated), so this over-approximates the clean
  evolutions as tightly as phases allow. Checked against Rule 110: 110 of
  110 random translated pairs from the compound catalogue agree, products
  and world lines. One pitfall found on the way: the catalogue's `Bbar`
  repeats every `(4, -2)`, not its registered `(12, -6)`, so one physical
  `Bbar` has three representatives `v`; `wl.py` canonicalises by the true
  period (the class keys stay on the registered lattice, which is how the
  catalogue was built and is still exact).
- **The core under phases fires once [ran, sampled placements]**
  (`finite/explore.py`, 1 s). The seed `Ebar + Bbar_w8n25 (3, 9)` with an
  `F` to its right, at pump.py's 1,476 placements (36 time-phases, gaps
  0–120 step 3), every derivation in every order: all finite (at most 20
  events, at most 33 words reachable), and none fires the core twice.
  1,117 placements stop after two events (`C2 + F` in the class that lets
  the `F` through: `B_w2n8 G1 F C2`); 372 leave the model at `G1 +
  Bbar_w8n25` (the loop needs class `(4, 8)`, the phases give a class
  with an uncatalogued product). The CA scan (synth lane) agrees: at most
  1.5 turns there, at most 1 here in the any-order model, which is the
  stronger statement.
- **Type-level matrix interpretations [ran]** (`utmost srs`, now reporting
  a partial certificate and its core when it can't finish, checked
  exactly).
  - T1 (460 type-level rules): `d = 1` then `d = 2` remove 272, then
    nothing at `d ≤ 3`, 2-bit entries (33 s). T1 has the two-body
    potential, which as a matrix interpretation has dimension about 35, so
    small matrices are weaker than the LP there.
  - Compound model (714): no stage at all at `d ≤ 3` on the LP's neutral
    core (476). Expected: the 45 loops pin every rule on them to weak.
  - Compound model minus the core rule `Ebar Bbar_w8n25 -> B_w2n8 G1 C2`
    (713): a `d = 1` stage (a multiplicative weight) removes 238, then
    nothing at `d ≤ 4` (2 bits, 112 s at `d = 4`). The LP's two-body
    potentials remove the same 352 class rules with or without the core,
    then nothing: the `A` pump blocks them. The old `loops.py` found no
    loop here; fixed (below), it finds the 14 loops that avoid the core,
    the `C3` cavity among them, so this system has no termination proof
    at all and the stall is forced.
  - Base catalogue plus `B_w2n8` (208 rules): stuck at a core of 95, and
    `d ≤ 5` (2 bits, 387 s) and triangular `d ≤ 6` (460 s) take nothing
    from it, while `loops.py` (fixed) finds no loop from seeds ≤ 3. Its
    status is open: no cavity types, no short loop, no small matrix.
- **The core, every placement at once [ran, exact]** (`finite/symb.py`, 1 s).
  World lines as affine functions of free integer parameters (one per free
  coordinate of each placed object, on the ether lattice `L = <(3, 2),
  (4, -2)>`); each event splits the parameter space into cosets of a
  kernel lattice, one per class, and on each coset the catalogue's
  translation is affine and integral (checked by assertion), so one run
  covers every placement. Checked against `explore.py` at 1,200 random far
  placements. The core seed with an `F` anywhere to its right: a complete
  tree of 1,747 nodes, every derivation at most 20 events, the core fired
  at most once. The eight seeds of the 45 core loops (`C1 F F`, `C2 Ebar
  F`, `Ebar A_w10n11 E2`, `Ebar Bbar_w8n25 F`, `Ebar C2 F`, `F Bbar_w8n25
  Ebar`, `G1 Bbar_w8n25 Ebar`, `G1 C2 F`), every relative placement of all
  three objects free: complete trees of 44–5,524 nodes, at most 20 events,
  the core at most once. So no placement realises any of the 45 loops,
  in any order of events.
- **`loops.py` missed pure cycles [ran].** It skipped a successor already
  seen before testing it for the seed, so `u ->+ u` (no context) was never
  reported. Fixed. On the compound SRS (seeds ≤ 3, words ≤ 12, depth 12)
  it now finds 59 loops: the 45 through the core and 14 that aren't,
  among them the 3-cycle
  `C3 A_w4n12 Ebar -> C3 Bbar_w10n19 F -> C3 A_w4n12 A F -> C3 A_w4n12
  Ebar` and the same with `G1` for `C3`: a ping-pong between a mirror on
  the left (`C3 + Bbar_w10n19 -> C3 A_w4n12 A`, the `C` displaced) and an
  `F`/`Ebar` mirror on the right (`A + F -> Ebar`, `A_w4n12 + Ebar ->
  Bbar_w10n19 F`). The others are 4–9-event cycles through `C2`/`C3` and
  `F`: `C2 Ebar F`, `Ebar C2 F`, `C3 Ebar F`, `F C2 F`, `F A_w12n13 F`,
  `F B_w10n7 C2`, `G1 C2 F`. So the map's "all loops run through one core"
  was an artifact of the search.
- **The `G1` cavity, which would grow, dies [ran, exact].** With `G1` as
  the left mirror (moving left at `1/3`, faster than the `F`/`Ebar`
  mirror) the cavity would widen each turn, the Durand-Lose shape. 8
  cosets complete one turn, none completes two, over every placement.
- **Loops under phases [ran, exact]** (`finite/cycles.py`, 1–8 s). Each
  loop's path is a constraint (every step's class must give that step's
  products); following it with every relative placement of its seed free
  leaves the cosets of placements on which it runs. Of the 59 loops from
  seeds ≤ 3, 55 have no placement for even one turn; `C2 Ebar F`, `F
  A_w12n13 F` and the `G1` cavity run one turn on 1, 2 and 8 cosets and
  none runs two. From seeds ≤ 4 (words ≤ 7, depth 10; `loops.py`, 94 s)
  there are 983 loops; 955 of them avoid the row's edge `W`, and of those
  579 have no placement, 250 run one turn and no more, and the 116 that
  run four turns are all the `C3` cavity below with a spectator glider
  that the cycle never touches. So under phases one type-level loop
  survives, at every turn tried.
- **The `C3` cavity: a 3-adic odometer [ran, CA + phase-exact; hand]**
  (`finite/cavity.py`). The cycle is
  `C3 A_w4n12 Ebar -> C3 Bbar_w10n19 F -> C3 A_w4n12 A F -> C3 A_w4n12
  Ebar`: the `A_w4n12` hits the `Ebar` and leaves an `F` and a
  `Bbar_w10n19`, which goes back to the `C3`; the `C3` absorbs it, steps
  50 cells left and sends out an `A_w4n12` and an `A` side by side; the `A`
  turns the `F` back into an `Ebar`, which the `A_w4n12` then hits again.
  The classes repeat on 2 cosets (`symb.py`, every turn tried); on them
  one parameter `z` sets the width, the first meeting being `2,916 |z| +
  11` cells right of the `C3`.
  - `z ≥ 0` is acausal: the first meeting would be left of the `C3`, or
    11 cells from it before the `Bbar_w10n19` that makes the pair exists.
    `z = 0` repeats for ever in the any-order model, translating by
    `(240, -50)` a turn.
  - For `z < 0`, in time order with exact world lines (the chain has one
    approaching pair at a time, so the order is forced and every event is
    causal): the widths go `2926, 1955, 1307, 875, …` at `z = -1`, and
    `8758, 5843, 3899, …` at `z = -3`, which after one turn is exactly the
    run of `z = -2`. A turn takes `z` to `2z/3`, which is on the coset
    exactly when `3 | z`. Otherwise the classes drift (the `C3 +
    Bbar_w10n19` class walks from `(0, 25)` to `(0, 39)`), the cavity
    still a few hundred cells wide, and it ends after a fixed number of
    further bounces. Count: `6 + v_3(z)` bounces of the `C3`, then `B E1
    C1` or `E1 C2`, for every `z` in `[-40, -1]`, `z = -3^k` (`k ≤ 11`)
    and `z = -2 · 3^k` (`k ≤ 7`).
  - In Rule 110 itself (`st.Field`, whole row, `cavity.py ca`): `z = -1,
    -2, -3, -6, -9` bounce 6, 6, 7, 7, 8 times, the `C3` stepping 50
    cells left each time, and end in the predicted products.
  - So the event count of three gliders is unbounded [hand, from the
    runs]. For `3^k | z` each of the first `k` turns is the same three
    local events up to translation, at widths of at least 2,900 cells,
    where they are isolated. The one close pair, the `A_w4n12` riding
    behind the `A` into the `F`, is the same pair at the same class every
    turn, and Rule 110 confirms it at `z = -3, -9`. Induction on `k` gives
    at least `k` bounces from width `2,916 · 3^k`.
- **The `G1` cavity dies [ran, exact]**, already above: the left mirror
  that would make the cavity grow (Durand-Lose's shape) runs one turn and
  no more, at every placement.
- **T2: Q1 for a model strictly larger than T1 [ran, exact]** (`lp3.py 2
  compound base.pkl fam.pkl comp1.pkl compfam.pkl --allow=…`). T2 is T1's
  33 types plus the compounds `A_w12n21` and `A_w4n12`, 35 types, every
  approaching pair catalogued: `finite/compfam.py` adds the compounds
  against the `E^n` and `G^n` families (34 pairs; 1–3 unsettled classes
  each with `E15` and `G2`–`G7`, which are exits). Order-2 potential
  over the 1,000 rules (1,295 variables, 69,635 rows): every own term
  `≤ -1` and every spectator term `≤ 0`, checked in exact rationals, the
  largest weight `1487504/5061 ≈ 294`. So a clean evolution from `n`
  objects of T2 makes at most about `147 n²` events. `lp3.verify` now
  tries several roundings (a denominator limit of `10^4`, the grids 14,
  84, 420, 2520, then `10^6`), each checked exactly; the first try missed
  T2 by `3e-8` on one row.
- **Why Q1 resists past T2 [hand, from the runs].** `T2 ∪
  {Bbar_w10n19}` contains the cavity. Its type-level SRS has the pure
  cycle above, so it has no termination proof of any kind. More: any
  abstraction with finitely many letters (types refined by any finite
  phase data, any order of events) that over-approximates Rule 110's
  clean runs is non-terminating, because three-object seeds have
  finitely many abstract words and unboundedly long real runs (König).
  The termination measure for the cavity is `v_3` of a distance, so a
  certificate for a model that contains it has to read distances. Two
  observations point the same way: phase-exact labellings don't close up
  (a product's label needs `π_Y(Λ_X) ⊆ Λ_Z`, finer around every
  production cycle, and the only period-killing linear functionals
  factor through `Z²/L ≅ Z/14`, the ether phase, which carries no class);
  and the matrix interpretations stall at 475 core rules (compound model
  minus the core rule, `d ≤ 4`, 2 bits) and at 95 (base plus `B_w2n8`).
  A ranking read by a finite automaton from the gaps in base 3 or 6 would
  fit the odometer **[open, speculation]**.
- **What the cavity does to Q [hand].** Nothing fatal: every causal
  placement ends, so it is not a ping-pong engine, and the one perpetual
  placement is acausal. It does refute a uniform event bound in `n` for
  any model with these six types (`C3`, `A_w4n12`, `Ebar`,
  `Bbar_w10n19`, `F`, `A`). The compound model has all six; T2 lacks
  `Bbar_w10n19`, so in T2 the cavity leaves the model at its first event.
- **Every three-glider seed of the compound model [ran, exact]**
  (`finite/sweep3.py 3 100000 60`, 254 s for the last 7,780). All 15,838
  words of three of its 28 types with an approaching pair, every relative
  placement, every order of events:
  - 15,756 complete trees, the longest derivation 29 events (`H G1 E1`).
  - 56 reach the `C3` cavity, and only there is the tree infinite, along
    the one nested chain of cosets whose limit is the acausal `z = 0`.
    Nothing else in them goes past 60 events. The cavity is born from free
    gliders: `E2 + Bbar_w8n25` gives `C3 A_w4n12 A`, and with an `F` to the
    right that is the cavity, its width set by the initial distances. For
    example `C2 Bhat C2 -> E2 C2 A_w12n13 C2 -> E2 C2 F -> E2 Bbar_w8n25 F
    C1 -> C3 A_w4n12 A F C1`. Rule 110 agrees on one such placement (`C2`
    at `(0, 0)`, `Bhat` at `(5, -31)`, `C2` at `(4, 222)`): the `C3` is
    born about 1,250 cells left, bounces twice, and the run ends as
    predicted (`finite/born.py`). A deeper coset (the right `C2` at
    9,258) gives 5 bounces in the phase-exact model, with the cavity born
    55,000 cells left after a long chase; Rule 110 confirms its birth and
    first bounce within 400,000 steps (the rest is a run of over 10
    CPU-minutes, not done).
  - 26 pass the cap of 10^5 nodes, every one of them a seed with `H`,
    `Bhat`, `Bbar` or an `E` family glider whose orders of events multiply
    (depth at most 50 within the cap, no branch past 60). These are
    unfinished, not loops.
  So, within the any-order isolated-event model, three free gliders of the
  compound model always settle except through the cavity, and the cavity
  settles at every causal placement.
- **Left [open].** Q1 for the compound model needs a distance-reading
  certificate (above). The 26 capped three-seeds need a time-ordered or
  memoised search. The far-field checks at `P4` and `F4`, and `E3`'s
  absorbing arrivals enumerated, were not reached.

## Q1 past T2 (2026-12-29)

A follow-up lane with two parts: the far-field checks the map lists as
cheap (Q3 at `P4`, `F4`, and `E3`'s arrivals enumerated), and a
certificate for a model containing the `C3` cavity. Scripts:
[`scripts/rule110/q3/arrive.py`](scripts/rule110/q3/arrive.py) for Q3,
and [`scripts/rule110/q1/`](scripts/rule110/q1/) (`lexcore.py`,
`elastic.py`, `marked.py`, `pump.py`, `mirrors.py`) for Q1.

### Q3: the far-field checks

- **An arrival state is a class plus a phase residue [hand; ran].** The
  map's §2.5 lemma counts arrival states by collision class. The exact
  far-field state of a free left-mover `X` is a key `(r, psi, mu)`: `r`
  the index mod `m` of its left neighbour in the stream (after translating
  `X` by the multiple of the engine's period `PS` that brings that
  neighbour into the first period), `psi = 2dt - 3dx mod (2p - 3d)` the
  class against it, and `mu = (-d dt + p dx)/(2p - 3d)` where on the
  `A`'s world line they meet. Two `X`s with the same key have the same
  future up to a `PS`-translation. A crossing at a fixed point of the class
  map lowers `mu` by a constant `c`, so what arrives is `(r, psi, mu mod
  c)`, and an eater that recurs with drift `c_e` arrives in `(r, psi, mu
  mod c_e)`. Still finite, but larger than the class count: `E3` has 24
  crossing arrival states where §2.5 counted three classes. `arrive.py`
  computes keys for every insertion (every ES window of the first gaps past
  a distance `D`, every time phase), tracks each `X` until its keys
  recur, groups insertions by arrival state, and runs `reps` of each to an
  outcome. An engine counts as alive where its window repeats under `PS`
  and not under the input stream's period: a dead `E3` leaves the front's
  stream flowing, and `PS = (213, -18) = 3(32, -32) + 39(3, 2)` is in that
  stream's lattice, so periodicity under `PS` alone reads a corpse as a
  shifted engine. (A first version did, and was rerun.)
- **`P4` is not an engine [ran].** `source/search.py` in state 4 (25,000
  steps), junk of 12–70 cells, 5,100 seeds: 13 read as `(1, 3)`/`(3, 1)`
  with `m = 2` and spacings 524 and 541–544, the source lane's `P4`. In all
  13 the run of single `A`s holds a fixed count (9–18) at both 20,000 and
  40,000 steps and moves off at `2/3`; behind it are a dead converter or
  `E5` + `F4`. So `P4` is a one-time burst from the transient, not a
  periodic source, and has no far field to check. The map's lists of
  engines (§2.3, §4.4) and the source lane's zoo table count it wrongly.
- **`E3`, enumerated [ran].** 276 `Ebar` insertions (`D = 300`, 12 gaps,
  `arrive.py check 3 C2 213 -18 6000 Ebar 300 12 2 4000 260000`) fall into
  29 arrival states:
  - 24 crossing states: `psi = 10` and `psi = 80` are fixed points of the
    class map, `psi = 24` crosses into 80, each crossing lowers `mu` by 12
    (the crossed `Ebar` moves at `pS - 12·(3, 2) = (177, -42)` per period,
    speed `-0.237`), so 12 residues each. In 22 of them `E3` dies in both
    reps and the front's raw stream flows through the whole window
    (`[-6000, +4000]` around `E3`'s place) at 60,000 steps.
  - **In the other two, the `Ebar` turns `E3` into the `(5)` emitter
    [ran].** States `psi = 80`, `mu ≡ 17/21` and `38/21 (mod 12)`, both
    reps of each (distances 518–838 cells): at 120,000 steps a converter
    sits about 1,860 cells left of where `E3` would be, emitting single
    `A`s at gaps `532, 535, 533`, the `(5)` emitter's word (period `(695,
    -70)`, `n = 10`, `period.find_period` on `zoo:2:6:30:0:80:100002`),
    and drifting at its speed `-0.1007` (`arrive.py fate`, at 30,000,
    60,000 and 120,000 steps). `E3`'s core breaks into a `C1` and a small
    object, the front's raw stream rebuilds a converter from them, and it
    is `(5)`, not `E3`. The first, `conv_at`-based run of these states
    read them as dead, since `E3` is; so did the earlier lanes'
    samples, which didn't hit these two residues.
  - 5 absorbing states: `psi = 38, 52, 66` build `E8`, whose `Ebar` phase
    alternates `66/38` and recurs with `mu` lowered by 5 per `E8` period
    (1,689 steps; `p8 = 8 pS - 5·(3, 2)`), so 5 residues. All 10 runs dead
    at 260,000 steps (at 120,000 one was still resolving).
  - `G1` (144 insertions, all 7 classes): no crossing orbit; every class is
    converted or destroyed at its first `A`, so no `G1` arrives.
- **The `(5)` emitter switches back [ran, sampled].** `(5)`
  (`zoo:2:6:30:0:80:100002`, period `(695, -70)`, `T0 = 30,000`): 168
  `Ebar` insertions in one gap fall into 66 arrival states, crossing
  classes `psi = 10` and `66` with `mu` lowered by 84 per crossing, plus
  absorbing and escort-like orbits. One insertion from each of 30 of them
  (20 crossing, all 10 others): at 60,000 steps every one has an `E3`
  (gaps of 160) 300–1,500 cells right of `(5)`'s place, and the control is
  still `(5)`. The earlier lane's "11 of 24 fall back to `E3`, 13 absorbed
  downstream" was read at shorter times.
- **So the lit front's converter is a two-state register that far `Ebar`s
  write, and Q3 fails as stated [ran].** `E3 -> (5)` in 2 of `E3`'s 29
  arrival states (27 kill it), `(5) -> E3` in all 30 sampled. `Ebar` is
  the one signal a left-fed reflector can send back (map §2.2), so a
  reflector downstream can steer the source, which the map's "nothing gets
  back into a source" (§3.1, A11) had excluded. What it doesn't give yet
  is computation: a write to `(5)` needs the `Ebar` in one of two residues
  mod 12, the source has two states, and whether a downstream gadget can
  aim `Ebar`s and use the switch is open **[open]**.
- **`F4` [ran; fates sampled].** `F4` (`seed:134:50` in state 4, `T0 =
  40,000`, period `(1450, -100)`, behind `E5`): 798 `Ebar` insertions in
  two gaps give 111 arrival states, 102 of them crossing (`psi = 20`,
  `mu` lowered by 102 per crossing, about 1,140 steps apart) and 9 that
  change class on the way (`psi 34, 62, 76 -> 34 -> 69 -> 83`). One run
  of each (`arrive.py check ... 1 4000 20000`, `CLASSES` from the scan,
  `NOBJ = 12`, `PIN = 331,-46`): 101 dead at 13,000–24,000 steps, 10
  undecided (`F4` shifted or still intact). At 60,000 steps (`fate`, all
  10 undecided and 13 of the dead) 20 show `E5`'s `A~w12#1` pairs
  flowing through `F4`'s place, so `F4` is dead. Three (crossing states
  `mu ≡ 188/21`, `1952/21`, `1973/21 mod 102`) show single `A`s 4,265 cells
  apart. Followed (`mu ≡ 188/21`): at 60,000 steps a new converter sits
  about 1,900 cells right of `E5`, moving at about `E5`'s speed, and turns
  its pairs into single `A`s 533 apart (the `(5)` word); at 120,000 the
  pairs are gone from the 18,000-cell window, the 533-spaced `A`s fill
  its left half, and an `E2` near `F4`'s place divides them by 8. So
  `F4`'s far field steers too: the debris of the `Ebar`'s arrival builds a
  different second stage. Whether this one is periodic for good wasn't
  run past 120,000 steps.

### Q1 past T2: the cavity in a certificate

- **What one turn does to a gap, in closed form [hand].** Two mirrors with
  straight world lines at speeds `vL`, `vR` and a signal going right at
  `a` and coming back at `b` take the width `w` (at the signal's departure)
  to `w' - w* = lam (w - w*)` per turn, with
  `lam = (a - vL)(vR - b) / ((a - vR)(vL - b))` and `w*` set by the
  mirrors' jumps. For the `C3` cavity (`a = 2/3`, `b = -1/2`, `vL = 0`,
  `vR = -1/9`) `lam = 2/3`; the earlier lane's widths (`2926, 1955, 1307,
  875` at `z = -1`) give `w* = 11–13`, the acausal `z = 0` 11 cells from the
  `C3`. Every collision's class is the width mod a lattice, so with `lam =
  p/q` in lowest terms a turn is exact only while `q^k | (w - w*)`, and a
  cavity turns at most `v_q(w_0 - w*) + O(1)` times. For the `C3` cavity
  `w_0 - 11 = 2916 |z| = 4 · 3^6 |z|`, so the earlier count `6 + v_3(z)`
  is `v_3(w_0 - 11)`: the bounces are the 3-adic valuation of the first
  gap measured from the fixed point. A perpetual exact ping-pong needs `q =
  1`: `lam = 1` (same-speed mirrors, a spaceship) or an integer `lam ≥ 2`
  (a widening cavity).
- **Which ratios the catalogue allows [ran]** (`q1/mirrors.py`, 1 s).
  Every rule where one input survives at its speed, meets a signal and
  sends one back is a mirror at the level of speeds; pairing right and left
  mirrors with the same signal speeds gives 17 kinematic cavities. `lam`
  ranges over `3, 2, 1, 3/2, 2/3, 5/8, 1/2, 1/3, 1/4, 2/9, 1/7`. The
  integers above 1 are `3` (left mirror at `-1/3`, `G1`, against `F`) and
  `2` (left at `-4/15` against `F`). The first is the `G1` cavity, whose
  types match and which runs one turn and no more under phases (earlier
  lane, exact). The second has no matching types: the `-4/15` reflections
  of `Bbar_w10n19` change the mirror (`E1 -> E2`, `Ebar -> B G1 Ebar A`),
  as the earlier lane found when it named `G1`/`F` the one growing pairing
  whose types match.
  `3/2` (`G1` against `Ebar`) widens but is 2-adically bounded. So no
  ping-pong with other ratios is waiting: every other cavity the speeds
  allow is finite per placement by the valuation argument, with its own
  prime (2, 3, 7).
- **The type-level potential on T2 + `Bbar_w10n19` [ran]**
  (`q1/lexcore.py`). `lex.run`: level 1 ranks 326 of 1,049 rules, level 2
  none; dropping the cavity's `C3 + Bbar_w10n19 (0, 25)`, or that and the
  four `G1 + Bbar_w10n19` classes, still gives 326. `loops.py` on its SRS
  (seeds ≤ 3, words ≤ 9, depth 9) finds only the `C3` and `G1` cavities
  (two rotations each). So the collapse isn't the loops alone: it is that
  a two-body potential sees `A + F -> Ebar` the same in the cavity and
  outside it, so the cavity's neutrality spreads to every rule T2's
  potential needed it for.
- **Marking the cavity's objects separates them, and leaves 15 rules
  [ran, exact]** (`q1/marked.py`, 13 min). Lift every rule to marked
  copies of `A`, `A_w4n12`, `F`, `Ebar`, `Bbar_w10n19`: `C3 +
  Bbar_w10n19 (0, 25)` emits `A_w4n12*` and `A*`; `A_w4n12* + Ebar` emits
  `Bbar_w10n19*` and `F*`; `A* + F*` emits `Ebar*`; every other rule
  emits unmarked products. Marks are read off history, so every clean
  evolution of T2 + `Bbar_w10n19` lifts to exactly one marked evolution
  (1,500 rules), and the cavity is the 8-rule marked cycle. Order-2
  potential `Psi`: the marked cycle non-increasing, all else strict, with
  an elastic slack per rule outside T2; the slack lands on a set `B` of 15
  rules, every one making or consuming `Bbar_w10n19` outside the cycle
  (`F + E1/E2/E3 -> Bbar_w10n19 F …`, unmarked `A_w4n12 + Ebar`, `C3 +
  Bbar_w10n19 (0, 25)` with an unmarked `Bbar_w10n19`, and the `C3`,
  `D2`, `F`, `Ebar` + `Bbar_w10n19` classes that destroy it). Without `B`,
  `Psi` exists and is checked in exact rationals. So **Lemma(T2 +
  `Bbar_w10n19`) holds if the `B` events are finite**: between two `B`
  events `Psi` falls at every event outside the marked cycle, a new
  cavity needs an unmarked `Bbar_w10n19` into a `C3`, which is in `B`, and
  each cavity left alone turns `v_3(w_0 - 11) + O(1)` times (earlier
  lane, exact over its cosets).
- **No order-2 potential bounds `B` [ran].** `Phi` non-increasing on all
  1,500 rules and strict on any single rule of `B` is infeasible (15 of
  15). The lexicographic version fails the same way: `lex.run` on the
  marked rules (`q1/marklex.py`) ranks 390 at level 1 and nothing after.
  The Farkas certificate (`q1/pump.py`, 3 s) for `F + E1 (0, 1) ->
  Bbar_w10n19 F C2 A` is a fractional combination of 134 rows around
  `C1 + Bbar_w10n19 -> E1`, `F + E1 -> Bbar_w10n19 F C2 A` and `A + C2 ->
  C1`: a `Bbar_w10n19` passing through an `F` as an `E1` and turning a
  `C1` into `C2 A`. As words it doesn't close (the `A` that would turn the
  `C2` back into `C1` has to cross the `F`, and `A + F` makes `Ebar`), and
  the three-object seeds it suggests (`F C1 Bbar_w10n19`, `C1 Bbar_w10n19
  F`, `F E1 C1`, `A C2 Bbar_w10n19`) have complete phase-exact trees of at
  most 6 events. So the obstruction to bounding `B` is the potential's
  blindness to order, not a pump.
- **Is the cavity the only source of unbounded event counts? [open, leaning
  yes].** For two-mirror ping-pongs, yes: the valuation argument and the
  ratio table leave only the `C3` cavity with a matching cycle, and it is
  `3`-adic. Beyond ping-pongs the certificate above isolates `B`, which
  is not a loop at any phase found. The 26 three-glider seeds over the
  node cap were not rerun under a time-ordered search.
- **The certificate shape this points at [hand, speculation].** A lex
  pair `(N_B, Psi)`, refined by `v_3` per live cavity, where `N_B` bounds
  the `Bbar_w10n19` traffic. A bound on `N_B` needs an order-sensitive
  measure: an order-2 potential over adjacent pairs only, or `Bbar_w10n19`
  split by the phase class it is born in, which would let `F + E_k ->
  Bbar_w10n19 F …` and the destroying classes be ranked apart.

## The switch (2026-12-29)

Is the lit front's `E3`/`(5)` register usable, or does it settle? The
two questions the previous lane named: does any gadget downstream return
`Ebar`s at the writing residues, and can a loop through the switch be
other than eventually periodic. Scripts in
[`scripts/rule110/switch/`](scripts/rule110/switch/); they import
`q3/arrive.py`.

- **Both switches are clean [ran]** (`switch/look.py`, under 1 s a run).
  `E3 -> (5)` (`psi = 80`, `mu ≡ 38/21`, distance 518): the `Ebar` reaches
  `E3` at about 3,000 steps after the insertion, the core runs through
  `C1`/`C3`/`?w13` and settles as `C1 + ?w7` (the `(5)` core) by 4,000; no
  raw-stream object passes the converter, and the stream's gaps read
  `160 … 230 … 533`. `(5) -> E3` (`psi = 10`, distance 792): the `(5)`
  core breaks at about 6,000 steps, the raw stream flows about 500 cells
  to the debris, which becomes `E3` and eats it; the junction carries an
  `A~w12` and an `A~w4` and then `160`-gaps. So neither switch lets the
  raw stream (which destroys `Ebar`s at every phase) downstream: a
  junction is a few `A`-family objects, not a wall.
- **What residue an emitter sends is placement mod a lattice [hand; ran].**
  A crossing `Ebar` keeps `mu mod 12` across `E3`'s stream (that is the
  arrival residue), and the stream far from `E3` is invariant under `A =
  (3, 2)` and `PS`. So an object `X` that the stream turns into an `Ebar`
  hands its product a residue fixed by `X`'s class against the stream,
  and moving `X` by `m A` (mod its own period `P_X`) moves the product's
  residue by `m`. Distance enters only through this lattice. For `G1`
  (`P = (42, -14)`) a shift of 42 cells is `14 A - P`, so `+2` mod 12,
  as seen in every class of the initial-row scan below (14-cell shifts
  change `G1`'s class: it has 9 against `A`). An object with a single
  class against `A` (index `|2p - 3d| / 14 = 1`: `C1`, `C2`, `C3`, `D1`,
  `D2`, `B`) gives one product class at every placement, so only its
  residue moves.
- **In `E3`'s stream, `G1` is the one catalog reflector that writes
  [ran]** (`switch/refl.py`; 12–36 placements each, 3 gaps, the product
  `Ebar`'s key read when it is first free). `C1`, `C2`, `C3`, `D1`, `D2`,
  `E` (all three classes) and `Bbar` all come out as `psi = 66` `Ebar`s,
  `F` as 52 or 66, `B` is eaten: absorbing classes, which build `E8` (the
  receiver loop dividing by 8, gaps of 1,280) and kill `E3` by creep. The
  reason is the shared last step: each of them reaches `Ebar` through
  `A + C1 -> F`, `A + F -> Ebar`, and `C1` has one class, so the `F` meets
  the next `A` one `PS` later in a fixed class. `G1` goes the other way: `G1
  + A -> Ebar + C1` with the `Ebar` in class 80 in some `G1` classes, and
  placement then reaches every residue (both writing ones found, 11 of
  ~350 spliced placements over 14 insertion times).
- **A single `G1` toggles the register out and back [ran].** The `C1` that
  `G1 + A` leaves becomes a receiver-loop eater. In `E3`'s stream it
  divides by 8 and creeps in at `0.0067` a step; once the stream is
  `(5)`'s it still divides by 8 (gaps 4,267 = 8 × 533) and closes on `(5)`
  at about `0.027` a step (its period `8 PS5 - 63 A = (5371, -686)`, speed
  `-0.1277`, from its `C1` phase's place over 11 cycles), and its arrival switches `(5)` back to `E3`. So a `G1`
  write is a pulse: `(5)` from the `Ebar`'s arrival until the eater's,
  about 53,000 steps for a `G1` 1,700 cells out, growing linearly with the
  distance (spliced at 1,638 cells: `(5)` from about 12,000 to 75,000).
- **The switch from inside a finite row [ran]** (`switch/rowg.py`,
  `switch/rowtrace.py`, under 4 s a run). Row: the state-3 front, the
  `C2` that becomes `E3` (cell 907), and one `G1` in ether at cell 2,646,
  time phase 1, nothing else. The `E3` stream is regular from its first
  `A` (all gaps 160 at 6,000 steps), so the `G1` meets a periodic stream.
  It converts at about 4,000 steps into a class-80 `Ebar` at `mu ≡ 38/21
  (mod 12)` and a `C1`. `E3`'s core breaks at 10,000–12,000, the `(5)`
  word (533/535) is out by 15,000, and the eater reaches `(5)` near
  65,000: at 70,000 the converter is `E3` again, 780 cells left of the old
  one's place, and still `E3` at 120,000. Of 200 cells of placements × 6
  phases, 7 put the product at a writing residue; 6 of those give the
  pulse (with the eater dividing `(5)`'s output by 5 or 8 on the way in),
  and 1 a short one. `python3 -I switch/rowtrace.py G1 2646 1
  2000,…,120000` with `STPH=G1` reproduces it.
- **Everything in either stream reaches the converter or vanishes [ran,
  sampled].** `(5)`'s stream (`switch/refl.py` on
  `zoo:2:6:30:0:80:100002`, `NOBJ=8`, two gaps past 900 cells, every
  40th placement, 63 runs of 7 types to 90,000 steps;
  `out_refl_P5.txt`): `C1`, `C2`, `E`, `D2`, `F` and most `G1`/`Bbar`
  placements give `psi = 24`, 38 or 52 `Ebar`s that reach `(5)` and switch
  it to `E3`. (The script's "dead" there is the regrown `E3` 200–2,400
  cells right of `(5)`'s place, `160`-gaps behind the raw edge, as in the
  trace above.) The rest were followed to 250,000 steps (`switch/look.py`):
  a `Bbar` and a `G1` that annihilate with one `A` and leave `(5)` clean,
  and two `D2`s that become the divide-by-8 eater, creep in from 2,651 and
  2,191 cells and switch `(5)` to `E3` near 95,000. In `E3`'s stream the
  same holds (above, and the previous lane's `E8` creep: 438 of 438 dead
  by 160,000). No object in either stream stayed put or receded from the
  converter.
- **Why loops through these streams close [hand].** The cavity formula
  `lam = (a - vL)(vR - b) / ((a - vR)(vL - b))` with `a = 2/3`, the
  converter at `vL` (`-6/71` for `E3`, `-14/139` for `(5)`), the crossed
  `Ebar` at `b` (`-14/59` in `E3`'s stream from `PS - 12A`, `-154/569` in
  `(5)`'s from `2 PS - 84 A`) and the reflecting element at `vR`. The
  eaters these streams make have `lam < 1`: `91/96` for `E8` in `E3`'s
  stream (`vR = -154/1689`) and `13/16` for the eater in `(5)`'s (`vR =
  -686/5371`, measured). Each round trip shortens the gap, as the `C3` cavity's `2/3`
  does, and the element reaches the converter and is used up. A stationary
  element would give `lam = 7/4` against `E3` and `11/6` against `(5)` (a
  full cycle `77/24`), and any element receding slower than the converter
  gives `lam > 1`. None turned up in these two streams. (`T3`'s stream has
  one, eaters receding at `0.06` against `T3`'s `0.109`, but `T3` showed no
  port.)
- **The register is written finitely often [hand, from the ran facts
  above].** Each arrival consumes its object and leaves `E3`, `(5)` or the
  raw stream, with only right-moving `A`-family debris downstream (the
  traces). Every object in the converter's stream arrives, vanishes or
  leaves right. Right-movers never meet the converter again. So the number
  of writes is at most the number of objects that ever sit in the
  converter's stream, which is finite if free gliders and stream objects
  settle (Q1, Q2). After the last write the converter is one engine fed
  one stream, and the map's feed-forward induction resumes from there.
  This is the weaker Q3: an engine can have a port, but in a row it is
  worked finitely often.
- **Q1 answered: yes, and only once per reflector [ran].** A downstream
  gadget does return `Ebar`s at the writing residues, and from inside a
  finite row: a `G1` placed so that its product lands at `mu ≡ 17/21` or
  `38/21`, two placements in twelve along `A`. Its phase is its placement.
  A row of `G1`s at chosen places is a program the front's converter plays
  back as a sequence of `E3` and `(5)` segments, one pulse per `G1`, with
  lengths set by distance. It is a finite program written into the row,
  no more than the row's own data. A program that doesn't run out needs
  `G1`s or crossing `Ebar`s arriving from the right for ever. That is an
  `E`/`G`-family source on the right (map S1/S7), the supply problem the
  switch was hoped to bypass, so the switch moves it and does not solve it.
- **Q2 answered: no loop through `E3`/`(5)` runs for ever [hand, from
  sampled ran facts]; a loop elsewhere would be a residue-orbit question
  [speculation].** A loop needs an element that sends left-movers more
  than once and outlives the converter's pull. In these two streams
  nothing outlives it. If such an element existed somewhere, there would be
  two cases. If it were locked to the converter, the loop would be finite
  state and eventually periodic. If not, each turn would multiply the
  round trip by `lam` (`7/4`, `11/6` for a stationary one). Which residue
  the next write lands in would then depend on the converter's lifetimes
  modulo small numbers (`PS5` has order 3 in `Z²/⟨PS3, A⟩`, `PS3` order
  10 in `Z²/⟨PS5, A⟩`), and only 2 of `E3`'s 12 crossing residues write.
  Survival would be the question of whether an orbit of `n -> lam n + c_r`
  avoids a residue set for ever, the shape of Mahler's `3/2` problem and of
  Conway's generalized Collatz maps. No finite check settles that in
  general. The `C3` cavity is the exact one-branch case (it dies by the
  valuation); a tolerant register would be many-branch.

## Q, evening (2026-12-29)

A lane on the parts of Q that reasoning can settle: a bound on the 15 `B`
rules (Q1 for T2 + `Bbar_w10n19`), the 26 capped three-seeds, `F4`'s port
against Q3(c), and the persistent left-sender. Scripts in
[`scripts/rule110/qeve/`](scripts/rule110/qeve/). Findings appended as they
come.

- **The capped three-seeds, memoised [ran, exact]** (`qeve/memo.py`). The
  symbolic search of `sweep3.py` walks a tree, so `k` independent events
  are walked in all `k!` orders. `memo.py` keys each node by its
  configuration and its coset of placements in a canonical form (column
  Hermite basis of the coset's lattice in the seed's parameters, reduced
  representative, objects rewritten in the new coordinates) and expands it
  once, so the derivations form a DAG; a node met again on the DFS stack
  would be an exact cycle (none occurs). Checked against the tree on
  complete seeds: same longest derivation (`H G1 E1` 29, `C2 F H` 22, `C1 F
  F` 9), with 1,951 DAG nodes where the tree had 93,685. On the 26 seeds
  `sweep3.py` left at its cap of `10^5` tree nodes (compound model,
  `base.pkl comp1.pkl`, every placement, every order): 23 complete at
  depth cap 80 within 2 s each (448–37,929 nodes, longest 18–48 events);
  `H H G1` and `H Bhat H` complete at depth cap 200 (58,932 and 165,336
  nodes, longest 87 and 82 events). Their branches past 80 are long
  cascades, not loops: `H H G1`'s passes through two turns of a `C3`
  cavity at depth 61–66 and then runs down through `B`-family debris.
- **`F4`'s port, every arrival state followed out [ran]**
  (`qeve/f4follow.py`, `qeve/f4batch.py`, on the Q1-past-T2 lane's 111
  arrival states, `q3/f4_check.txt`; 300,000 steps for the 10 it left
  undecided and every fourth of the 101 it called dead, 200,000 for the
  other 75; 23 CPU-minutes in all, in three runs). In all 111 `F4` is dead
  and the final picture is `E5` and its pair stream (`A~w12#1`, gaps
  96/169/174) through the whole window, with only right-moving debris
  beyond. `F4` is not rebuilt in any. In 101 `E5` is untouched (its place
  matches the control's to the cell). In 10 (`mu ≡ 188/21`, `1952/21`,
  `1973/21` of the undecided, `1868/21` of the sample, six of the rest)
  `E5` itself is killed and regrown:
  - the debris of the arrival builds a converter `X` just behind `E5`
    that turns `E5`'s pairs into the `(5)` word (single `A`s at
    532/533/535), with a `C1`/`E2` eater dividing that by 8 (the 4,265
    gaps the earlier lane saw);
  - `X` moves at about `-0.158` (from its place at 135,000 and 150,000
    steps), faster left than `E5` at `-0.139`, so it runs into `E5` at
    about 155,000 steps; the front's raw stream then flows past `E5`'s
    place (165,000) and a new `E5` forms from the debris by 180,000, about
    4,800 cells right of the control's;
  - from there it is `E5` and pairs, to 400,000 steps in the one run that
    long (`mu ≡ 188/21`).
  So Q3(c) holds at `F4` over its whole far field: what an arrival leaves
  in the stream either leaves right or reaches the engine upstream. The
  new fact is the direction: Q3(b) as restated (an arrival kills, leaves or
  swaps the engine, "sending only right-moving debris") is wrong at `F4`,
  since 10 of 111 arrivals leave an engine that moves upstream into `E5`.
  The cascade still runs one way, toward the front, and ends there, since
  the lit front regrows its first converter from whatever reaches it.
  Q3(b) should read: an arrival kills, leaves or swaps the engine, and
  what it leaves either moves right for good or is an object in the
  upstream engine's stream, which reaches that engine (an arrival there)
  **[ran, 111 of 111; hand, the restatement]**.
- **What a persistent left-sender would have to be [hand, on the ran facts
  of the switch and Q1-past-T2 lanes].** Let `C` be a converter (`E3` at
  `vC = -6/71`, `(5)` at `-14/139`) and `R` something in its stream that
  keeps sending signals back to it.
  - *What it sends.* Through a stream of single `A`s only `Ebar` (4 of 6
    classes) and `G1` (1 of 9, and it turns into an `Ebar` at its first
    `A`) cross; `B`-family objects die by their fourth `A`. So `R` sends
    `Ebar`s, in a crossing class, or objects that become stream objects
    and arrive themselves.
  - *How fast it goes.* `R` is hit by every `A` of the stream, so `vR <
    2/3`. If `vR < vC` on average `R` reaches `C` and is used up: that is
    the eaters, `lam = 91/96` (`E8`, `vR = -154/1689`) and `13/16` (`vR =
    -686/5371`), and every receiver-loop object. So `vR >= vC`, `lam >=
    1`.
  - *What powers it.* After a finite row's transient, nothing to the right
    of `R` can feed it for ever except an engine or gun there (S1/S7, the
    supply problem). So `R` is driven by `C`'s stream alone, and since its
    `Ebar`s rewrite `C`, the closed system is `C`, `R` and what lies
    between, driven by the front's periodic raw stream. Split what still
    interacts (its core) from the debris that has left for good (right-
    moving `A`-family, and `Ebar`s that have arrived). If the core stays
    bounded in width, it takes finitely many states up to translation
    against a periodic input, so it is eventually periodic: `C` and `R`
    together are one engine, with internal feedback. That is a powered
    reflector (map A2). Q's chain still holds with the two merged into one
    engine; only Q3's last clause, read engine by engine, fails. If the
    core grows without bound, some part of it recedes from `C` while
    signals still pass between them, so it is a cavity with `lam > 1`
    (Q2's case, where survival is a residue-orbit question). That second
    case is the counterexample to Q.
  - *Catalogued objects.* A catalogued glider in a uniform stream has a
    state of (type, class against the stream), finitely many, and the
    `A`-hit map on these states is deterministic, so every orbit ends or
    is eventually periodic. The orbits are known: everything falls into the
    receiver loop `{Ebar, E1–E4, C1–C3, D1, D2, F}` (closed under `A`-hits,
    tag lane) or vanishes, the `B` family by its fourth `A`, `G1` at its
    first. The periodic orbits are the two eaters, which send nothing back
    and approach. No catalogued glider is a left-sender, and none of the
    1,074,336 single-glider and 652,992 far-pair runs on periodic `A` words
    of up to 4 (pairs: 2) increments shed left-movers for ever (A2); the
    five restored compound reflectors bounce the wrong data (A2's row).
    `T3`'s stream has receding eaters, the one place `vR > vC` was seen,
    but they send nothing back and `T3` showed no port.
  - *So* a left-sender that would break Q is an uncatalogued object that
    recedes from its converter, is fed by the stream, and sends crossing
    `Ebar`s back for ever, without being killed by the rewrites its own
    `Ebar`s cause (an arrival kills `E3` in 27 of 29 states and switches it
    in 2; far `Ebar`s switch `(5)` back in 30 of 30). The stream it is fed
    by changes with every write, so it has to survive `E3`'s, `(5)`'s and
    the raw stream's spacings in turn. A powered reflector that keeps its
    distance would not break Q. Either is a search target (a stream-fed
    SAT/de Bruijn search for a periodic object emitting `Ebar`s in a
    crossing class) rather than a catalogue question **[open]**.
- **The 26th capped seed, `H Ebar Bhat`, is not settled [ran, open].**
  The memoised search's cut branches shrink with depth but don't run out
  inside a run's budget: 512,752 nodes with 40,527 branches cut at depth
  80, 813,821 nodes with 14,989 cut at depth 110 (137 s), and depth 170
  unfinished after 12 minutes at 12.6 GB. Only 10 and 16 of the cut
  branches end in the `C3` cavity (last 9 words all holding a cavity
  word, `memo.py`'s `TAIL` test). The others are cascades: `H` sheds
  `B_w10n7`, `Bbar_w10n19`, `D1`, `F`, `C1` and `A`s, the `Ebar`s that
  come out of `A + F` run down through the debris, and no word repeats
  (no exact cycle; one such path is in the run log). `memo2.py`, which
  also strips the never-again-interacting ends (`B` family on the left,
  `A` family on the right, the extreme speeds `-1/2` and `2/3`) and keys
  nodes by the image of their coset in the remaining objects' world
  lines, merges almost nothing here (512,310 nodes at depth 80), so the
  growth is in the middle of the row. Settling it needs a longer run
  (depth about 200, likely 20–40 minutes and 20+ GB) or a time-ordered
  search, which would cut the any-order explosion at its source. 25 of 26
  are complete; the cavity finishes at every placement.
  A longer run (2026-12-29 evening, with a9's OK) didn't settle it
  either: `memo.py 15000000 260 … 'H Ebar Bhat' -- base.pkl comp1.pkl`
  grew at a steady ~1 GB of resident memory a minute, with no sign of
  levelling off, and was stopped by its watchdog at 70 GB after 72
  minutes, before the node cap and before reporting (`memo.py` prints
  only at a seed's end). So the any-order DAG is too big to walk here,
  and the time-ordered search is the way to settle this seed.
- **The 15 `B` rules: four more certificate forms, none bounds them [ran,
  dead].** All on the marked T2 + `Bbar_w10n19` (1,500 rules, base, fam,
  comp1 and compfam catalogues).
  - *Adjacent-pair terms* (`qeve/adj.py`): `Phi = sum e + sum_{g<h} w +
    sum_{adjacent} a`, with the left boundary a type and `W` at the right
    end, own rows carrying free in/out terms shared by key (4,147
    variables, 120,364 rows after deduplication). `Phi` (every rule
    non-increasing, `B` strict) is infeasible. A Farkas certificate for
    `F + E1` alone (`qeve/adjcert.py`) has 242 rows, total weight 17.4,
    fractional, centred on `C1 + Bbar_w10n19 -> E1`, `F + E1 ->
    Bbar_w10n19 F C2 A`, `A + C2 -> C1` and `A + C1 -> F`.
    Lexicographic levels (`qeve/adjlex.py`): level 1 ranks 445 rules,
    each level checked exactly (pairs alone ranked 390), level 2 ranks
    none, a core of 1,047 is left. The elastic version (every rule strict,
    slack bought per rule) did not finish in 13 minutes.
  - *Matrix interpretations* (`utmost srs` on the marked type-level system:
    901 rules, 12 `B` shapes, 3 cycle shapes; dimensions 1–3, 1–2 bits):
    the first stage removes 216 rules, later stages none, 685 left (87 s).
  - *A second mark for the `G1` cavity* (`adj.py --g1`). `G1 A_w4n12 Ebar
    ->+ G1 A_w4n12 Ebar` is a type-level cycle through an unmarked `B`
    rule (`A_w4n12 + Ebar -> Bbar_w10n19 F`), so it alone stops that rule
    being strict; under exact phases it is no loop (`G1 A_w4n12 Ebar`
    finishes in at most 4 events at every placement, `G1 Bbar_w10n19 F` in
    6). Marking it changes nothing that matters: the pairs-only elastic
    blocking set grows from 15 to 28 rules, the extra ones its own marked
    copies.
  - *The messenger eliminated* (`qeve/fuse.py`). `Bbar_w10n19` is a pure
    messenger: fastest left-mover, crossed by nothing, always the leftmost
    product of its birth rule, never among the products of a rule it
    enters. So each one has one birth `M = P Q -> b R` and at most one
    death `D = Y b -> Y'`, and since the row on either side of a
    travelling `b` evolves independently, any time-ordered history can be
    relinearised with `M` just before `D`, where `Y` and `P` are adjacent.
    The history is then one of a `b`-free system with three-body events
    `Y P Q -> Y' R` (16 makers × 108 killers, 864 fused rules) and escapes
    `P Q -> R`, with at most twice the events **[hand]**. An order-2
    potential on that system (2,256 rules, 98,898 rows) is infeasible too,
    and the elastic blocking set spreads over 242 rules, T2 rules among
    them (113 s).
  - *What blocks, read physically [hand].* The obstruction in every form
    is the `C1`/`F`/`E1`/`C2` cluster. `F + E1` sends a `b` left and
    leaves `F C2 A`; the `b` turns a `C1` further left into an `E1`; for
    that to repeat, a `C2` has to become a `C1` again, which takes an `A`
    from its left, and the `F` just left of the `C2` stops every `A` (`A +
    F -> Ebar`). As multisets three of the four close up exactly (`C1 b F
    A -> b F C1 A`), so order 0 can't see the difference, and order 2 sees
    "`A` left of `C2`" whether or not an `F` stands between. A certificate
    that works has to see the wall: an order-3 term on (`A`, `F`, `C2`) in
    that order, which `lp3.py` supports but at 42 types is about `10^7`
    rows here, or a sweep argument on the leftward `b` cascade (each step
    moves left and consumes a `C1` or an `F`). Q1 for T2 + `Bbar_w10n19`
    stays at the reduction **[open]**.
