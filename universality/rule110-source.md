# Rule 110: a source of single A gliders for the `eventD` halt channel

Started 2026-12-28. Lane: a periodic source, on a finite row, of single `A`s
in a class that a parked `C2` plugs (the eventD lane's channel 2,
[`rule110-eventd.md`](rule110-eventd.md) "Where it stands"): with one, a
halt that drops `C2 · D` into the stream fires `eventD` (1,440 of 1,440
placements there). Background: [`rule110-left.md`](rule110-left.md) (the
front's six states, the eaters `E3`, `E5`), [`rule110-engine.md`](rule110-engine.md)
(SAT on periodic patches), [`rule110-wall.md`](rule110-wall.md).

Scripts: [`scripts/rule110/source/`](scripts/rule110/source/) (they import
the swap lane's `st.py`; `srclib.py` holds the train builder and the class
`phi`). Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**,
**[dead]**.

## Log (appended as work proceeds)

- Read `lanes-common.md`, `rule110-eventd.md`, `rule110-left.md`, the
  eventD scripts (`plug2.py`, `haltpair.py`, `st.py`) and the swap lane's
  `st.py` (world-line placement, `klass`, `kAE`).
- **The class of a pair of A's [hand].** For two adjacent `A`s, left at
  `vL`, right at `vR` (world-line vectors, swap lane's conventions: `x`
  grows right), put `phi = 2 dt - 3 dx (mod 84)` with `(dt, dx) = vR - vL`.
  Its kernel is `N = <(3, 2), (0, 28)>`, which is also
  `<(3, 2), (36, -4)>` (the `A + F` lattice) and `<(3, 2), (30, -8)>`
  (`A + Ebar`); `A + E` factors through `phi mod 42`, `A + C`, `A + D`
  through `phi mod 14`. Ether between the two `A`s forces
  `phi = 10 (mod 14)`, so a uniform train (every `A` the previous one
  translated by one vector `w`) is in one of six classes
  `k = (phi(w) - 10) / 14` in `Z/6`. Same-time trains `w = (0, s)` are
  `k = 4` for `s = 6 (mod 28)` and `k = 1` for `s = 20 (mod 28)`; trains
  with `dt = 1` are `k = 2, 5`, with `dt = 2` `k = 0, 3`.
- **A parked C2 plugs exactly k = 0 and k = 4 [ran]** (`plugclass.py`,
  6 s): 40 `A`s, five spacings (60–200 cells), seven `C2` phases each: in
  `k = 0` and `k = 4` all 35 runs dark until the train ends; in `k = 1, 2,
  3, 5` all 35 leak. So pluggability is a function of the class alone, and
  the eventD lane's pluggable `r = 0` spacings are `k = 4`. (A train that
  ends just after an `E1 -> D1` turn releases that `D1` to the right, so
  the count stops when the last `A` reaches the plug's start.)
- **One turn of the loop depends on two gaps [ran]** (`turns.py table`,
  8 s per spacing). Index the gaps of a stream from the plug outwards; a
  turn starts with the `A` that meets the `C2`. Gaps 0, 5, 6 of a turn
  (before the `C1`, `D1` and `C2` collisions, one class each) and gaps 3, 4
  (before `E2`, `E1`) never matter; the turn absorbs its seven `A`s iff the
  pair (gap 1, gap 2), the gaps before the `F` and the `Ebar` collisions, is
  in

  | gap 1 \ gap 2 | 0 | 1 | 2 | 3 | 4 | 5 |
  |---|---|---|---|---|---|---|
  | 0 | yes | yes | yes | yes | yes | yes |
  | 1 | yes | | | | | yes |
  | 2 | | | | | yes | yes |
  | 3 | | | | | yes | yes |
  | 4 | | | | | yes | yes |
  | 5 | yes | yes | | | | |

  (576 of 1,296 four-gap words, the same set at spacings 70, 100 and 170;
  `out_turns_table*.txt`). The state resets each turn, since the `C1`,
  `F` and `C2` collisions have one class each and so place their product at
  a fixed offset from the `A` that made it. So a periodic stream of
  well-separated single `A`s is plugged at every alignment iff every
  cyclically consecutive pair of its gap classes is in the table (`7` is
  prime to any period not a multiple of 7, so every alignment occurs).
  Checked on `1,5`, `0,4,5`, `0,3,4,5`, `0,2,5` (dark) and `1,1`, `3,3`
  (leak), 20 periods each.
- **No one-A-per-period converter on the front's stream can be plugged
  [hand, checked on every m = 1 output below].** The state-3 and state-4
  streams are invariant under `<(3, 2), (32, -32)>`, and
  `phi(32, -32) = 160 = -8 (mod 84)`, so every symmetry of the stream has
  `phi = 0 (mod 4)`. A periodic converter fed by the stream has its period
  `P` in that group (the stream is part of the periodic pattern), and if it
  emits one `A` per period its output is a uniform train with
  `w = -P`, so `phi(w) = 0 (mod 4)`, i.e. `k` odd: 1, 3 or 5. A `C2` plugs
  only `k = 0, 4`. This covers every chain of eaters ending in one `A` per
  period, however deep (`E3` gives `k = 1` at spacing 160, `E8` `k = 1` at
  1,280). For `m` `A`s per period the constraint is only on the sum: the
  number of even-`k` gaps in a period is even. Patterns that satisfy it and
  that the loop absorbs at every alignment: `m = 2`: `(0,0)`, `(4,4)`,
  `(1,5)`; `m = 3`: `(0,0,1)`, `(0,0,5)`, `(0,2,5)`, `(0,4,5)`; twelve at
  `m = 4`, twenty at `m = 5`.
- **Cook's gun is `k = 2` [hand].** Consecutive gun `A`s differ by
  `(77, -20)`, `phi(-(77, -20)) = 38`, so `k = 2`, which leaks, as the
  eventD lane saw. The gun's lattice has `phi(77, -20) = 46`, which
  generates `2Z/84`: a converter eating `q` gun `A`s per output `A` gives
  `k = 4` for `q = 15 (mod 42)` and `k = 0` for `q = 29 (mod 42)`, so the
  gun carries no parity obstruction (its other problems, its motion and
  its escorts, stand).
- **Seed 515's first eater (eventD lane) emits triples [ran]** (`conv.py
  3 seed:20:515 60000 30000`): three `A`s per period, gaps in arrival order
  286, 39, 902 cells, classes `(4, 3, 4)`. The pair `(4, 3)` is not in the
  table, so a single `C2` leaks at one alignment in three; the eventD
  lane's 48,000 dark steps came from a two-loop tandem (a `C1` parked
  behind the first loop catching its leaks), which broke when the first
  loop reached the eater.
- **The converter zoo from random junk [ran]** (`search.py`, 15,000 seeds:
  states 3 and 4, junk of 12–70 cells, 25,000 steps, 5 min on 6 cores;
  output in the scratchpad, summary here). The newest run of single `A`s
  right of the last stream object, by necklace (gap classes in arrival
  order):

  | necklace | m | where | spacings | seeds |
  |---|---|---|---|---|
  | `(1)` | 1 | state 3: `E3` | 160 | 6,289 |
  | `(5)` | 1 | states 3 and 4 | ~533 | 965 |
  | `(4, 4, 3)` | 3 | state 3 ("T3") | 902, 286, 38 | 139 |
  | `(1, 3)` | 2 | state 4 ("P4") | 524, 542 | 16 |
  | no single-`A` run | | mostly state 4 (`E5`'s `A^2` pairs) | | 7,591 |

  (`P4` turned out to be a one-time burst of the transient, not a periodic
  source: its run of single `A`s holds a fixed count at 20,000 and 40,000
  steps in all 13 seeds that make it; `rule110-finite.md`, "Q1 past T2".)
  Every `m = 1` output is odd, as the parity argument says. Neither
  multi-`A` necklace is absorbed: `(4, 3)` is not in the table, and
  `(1, 3)`, `(3, 1)` are not either.
- **A C2 as a map on streams [ran]** (`smap.py`, `eat.py`): `(1) -> (1)`
  (8 in, 1 out, the left lane's `E8`), `(5) -> (3)` (8 in, 1 out),
  `(4, 4, 3) -> (5)` (15 in, 1 out), and on `(2)`, `(3)`, `(1, 3)` the `C2`
  turns into an `Ebar` that runs left through the stream and lets every
  `A` through (`(2)` comes out as `(1, 3)`, the others unchanged). By hand
  from the swap lane's `A + Ebar` catalog: an `Ebar` crossing a uniform
  train moves its class by `psi -> psi + phi(dEbar) + phi(w)`; for `k = 1`
  and `k = 3` that has crossing fixed points (constant displacement, the
  train unchanged), for `k = 2`, `5` a crossing 2-cycle (out comes
  `(1, 3)`), for `k = 0` a 2-cycle that gives `(3)`, for `k = 4` it ends in
  an `E2`. So chains of `C2` loops go `(4, 4, 3) -> (5) -> (3) -> escape`,
  `(1) -> (1) -> ...`, and never reach `k = 0, 4`; a tandem of loops is dark
  only until its last stage's leaks arrive, which is what the eventD
  lane's 48,000 dark steps were (`replay.py`: `C2 + C1` behind the `T3`
  stream leaks after 20,000–40,000 steps at every separation tried).
- **Junk plugs are tandems [ran]** (`junkplug.py`). Random junk (15–50
  cells) dropped in front of a replayed stream, dark from a third of the
  train on: `k = 1` (`E3`'s stream) 7 of 200 at 40 `A`s, 0 of 7 at 300;
  `T3`'s stream 147 of 600 at 16 periods, 1 at 60, 0 of 2 at 200; `k = 2`
  and `k = 3` 0 of 800 (every junk becomes an escaping `Ebar`, so a gun
  stream can't be plugged by anything small); `k = 5` 34 of 800 at 60 `A`s
  (not followed up; `(5)` maps to `(3)`, which escapes). The dark ones
  leak periodically once their stages separate (seed 124 on `E3`'s stream:
  dark to step 12,578, then one passage per 1,920 steps, `E8`'s rate).
- **A-speed groups don't signal at the wall [ran]** (`agroup.py`,
  `wallsig.py`, `parkwall.py`). An idea for a halt channel that needs no
  plug: send the halt as an `A`-speed object, which a stream can never
  overtake, and let the wall tell it apart. `A^2 .. A^5` (Martinez's
  staircases) and the compact `A^4` never fire `eventD` at a `W` wall
  (900 placements each, 1,400 cells of clean ether on the left; with 140
  cells a left-end transient `D` fires at about step 2,000, an artifact
  worth knowing about), nor does a stream behind them (27 each, `k = 1`
  and `k = 4`). A `C` parked 0–119 cells from the wall and a sparse stream:
  `k = 1` never fires (189 of 189 quiet); `k = 4` fires only for a `C2`
  within 47 cells, after about 3,600 steps.
- **What a converter's period forces [hand].** A converter fed by the
  front's stream and periodic itself has a period `P` in the stream's
  lattice, `P = n (32, -32) + a (3, 2)` with `0 <= a <= 16 n` (it eats `n`
  five-`A` objects per period and recedes at speed between 0 and 1). If its
  output is a stream of `m` single `A`s per `P`, with classes summing to
  `K`, then summing `phi` over one period of gaps gives
  `10 m + 14 K = -phi(P) = 8 n (mod 84)`, so `n = 3 m (mod 7)` and `K` is
  fixed by `n` and `m`. Checks: `E3` (`n = 3`, `m = 1`, `K = 1`). The
  targets with the fewest objects eaten: `(0, 0, 5)` at `n = 2` (3 `A`s
  out per 2 objects, 320 cells), `(4, 4)` at `n = 6`, `(0, 4, 5)` at
  `n = 9`, `(0, 0)` and `(1, 5)` at `n = 13`. A pure absorber (ether out)
  needs `n = 0 (mod 7)`. (If the output has more symmetry than `P`, with
  `r` output periods per `P`, the left side is multiplied by `r`.)
- **SAT for converters [ran]** (`satconv.py`, python-sat's CaDiCaL from a
  scratch venv). Unknowns: the cells of a window of width `W` that recedes
  with `P`, over one period; left of it the exact stream (simulated), right
  of it an output that is `(3, 2)`- and `P`-invariant (one unknown per
  class, so any stream of `A`-speed objects); Rule 110 on every cell that
  touches an unknown; the pass-through excluded. A model is an exact
  converter. Calibration: `n = 3`, `a = 39`, `W = 40` finds `E3` in 2.4 s
  (verified by embedding it in the real stream: periodic, emits `A`s at
  160 with `k = 1`), and a second one (a `C1` riding along) in 34 s.
- **The targets plug at their own spacings [ran]** (`tightplug.py`, 12
  periods, 7 `C2` phases, every rotation). `n = 2`, `(0, 0, 5)`: gaps
  (gamma, left to right) `(88, 158, 74)` and `(172, 74, 74)`, about 25–55
  cells apart, are dark at all 21; `(88, 74, 158)` only at one rotation.
  `n = 6`, `(4, 4)`: `(438, 522)` and `(102, 858)` dark at all 14. Control
  `(1, 1)` leaks at all 14. So the pair table survives the tight spacing
  for two of the three `n = 2` targets.
- **Prescribed outputs are hard for the solver [ran].** Fixing the output
  word by assumptions (`satfix.py`) finds `E3` instantly at its own word,
  but a wrong shift of the word costs the full budget (200,000 conflicts,
  7.5 s) without an answer, and one selector per shift (`satsel.py`,
  exactly one of 160) doesn't find `E3` in 300,000 conflicts where the free
  encoding finds it in 1.2 s. So the census below runs the free encoding
  and reads off what it finds.
- **Which `n` the zoo's converters have [ran].** From exact output gaps
  (`replay.output_gaps`) and the relation above: `E3` `n = 3`, the `(5)`
  emitter `n = 10` (spacing 533 = 1600/3), `P4` `(1, 3)` `n = 20`, `T3`
  `(4, 4, 3)` `n = 23` (gaps `(-1, 38)`, `(0, 286)`, `(0, 902)`, gamma sum
  `-3680`). So `T3` sits in the same slot as the target `(0, 0, 5)`: same
  `n`, `m = 3`, `K = 5`, a different necklace.
- **SAT census, first pass [ran]** (`census.py` on jobe, free output,
  `W = 50`, 300,000 conflicts each; stopped early when luna's film render
  loaded the box). `n = 2`: UNSAT for `a <= 10` (no converter of width
  about 45 or less that recedes faster than 0.73 cells/step), unknown for
  `11 <= a <= 31`, and at `a = 32` (stationary, period `(160, 0)`) a
  boundary between the stream and all-zeros: the five-`A` stream ends at
  a fixed wall `...0110111110001001101001101111101110` followed by zeros,
  exactly periodic (checked to 3,200 steps by direct simulation). `n = 6`:
  UNSAT for `a <= 23`, unknown for `24 <= a <= 43`, the rest not reached.
  The solver is touchy: `E3` takes 1.2 s free, but requiring the converter
  to touch the window's left edge (no loss of generality) makes it unknown
  at 300,000 conflicts.
- **Bigger budgets don't settle `n = 2` [ran]:** `a = 16` and `a = 24`
  at `W = 40`, nonzero output, 1.5 million conflicts (about 4 minutes
  each on the Mac): still unknown.

## Where it stands (2026-12-28)

No pluggable source yet. What the lane leaves:

- **Exact constraints.** A parked `C2` plugs a uniform train only for
  `k = 0, 4`; a turn of its loop succeeds by the pair `(gap1, gap2)` alone
  (table above). Every converter fed by the front's stream obeys
  `10 m + 14 K = 8 n (mod 84)`, so one `A` per period always has odd `k`
  (never pluggable), and the good necklaces sit at `n = 2, 23` for
  `(0, 0, 5)`, `n = 6` for `(4, 4)`, `n = 9` for `(0, 4, 5)`, `n = 13` for
  `(0, 0)` and `(1, 5)`.
- **Everything random junk makes is in the wrong slot:** `E3` (`n = 3`),
  `(5)` (`n = 10`), `P4` (`n = 20`), `T3` (`n = 23`, same slot as
  `(0, 0, 5)` but necklace `(4, 4, 3)`). A `C2` maps these streams among
  themselves and to escaping `Ebar`s, never to `k = 0, 4`; `Ebar`
  modulators don't help (`ebaralg.py`); junk plugs are tandems that leak.
- **The cheapest open slot is `n = 2`**, a converter eating two five-`A`
  objects per period of 97–157 steps (`11 <= a <= 31`) and emitting three
  `A`s. Two of its three gap patterns plug at their own tight spacing.
  SAT (`satconv.py`, `census.py`) rules out `a <= 10` at width 50 and
  leaves the rest unknown at 1.5 million conflicts. Settling it either way
  is a well-posed job for a quiet jobe: 21 instances, a stronger solver
  or 10–100x the budget, possibly with the window narrowed to 30.
- **Next after that:** `n = 6`, `a >= 24`, for `(4, 4)` (comfortable
  spacings, plugs at every phase), and variants of `T3` (junk added beside
  a running `T3`), since `T3` already eats the right number of objects.
