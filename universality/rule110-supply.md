# Rule 110: a programmable periodic source on a finite row

Started 2026-12-29. Lane: the piece every finite-row layout for
`R110.Universal R110.eventD` is missing, a finite structure whose emitted
stream has a long period with chosen content (a frequency divider in Cook's
gun's stream, a modulated gun, a cavity with an output port, or a slow mover
in the gun's stream), or a reason the obvious places can't hold one.
Background: [`rule110-program.md`](rule110-program.md) (gun-borne payloads
freeze at gun-frame period 2), [`rule110-source.md`](rule110-source.md)
(the class `phi`, the `C2` plug's pair table, `satconv.py`),
[`rule110-eventd.md`](rule110-eventd.md) (the halt channels),
[`rule110-engine.md`](rule110-engine.md) (SAT on periodic patches).

Scripts: [`scripts/rule110/supply/`](scripts/rule110/supply/) (they import
the swap lane's `st.py`/`catalog.py`, the program lane's `gunarr.py` and the
source lane's `srclib.py`). Marks: **[ran]**, **[hand]**, **[read]**,
**[lean]**, **[open]**, **[dead]**.

## Conventions

Swap-lane world lines: an instance is the reference translated by
`v = (t, x)`, `x` grows right. The gun's period is `g = (77, -20)`; its `A`s
are the translates `w_j = w_0 + j g`. For an `A` stream write the increments
`G_j = w_{j+1} - w_j` (mod `(3, 2)`) and `phi(v) = 2t - 3x`, which vanishes
on `(3, 2)`, so `phi(G_j)` is an exact integer. Ether consistency forces
`phi(G) = 4 (mod 14)`; write `phi(G) = 46 + 14 gamma (mod 84)`, so the
pristine gun stream is `gamma = 0` and the source lane's gap class is
`k = 2 - gamma (mod 6)`.

## Log (appended as work proceeds)

- Read `lanes-common.md`, `rule110-program.md`, `rule110-source.md`, the
  eventD and engine notes' summaries, `satconv.py`, `satrun.py`, the swap
  catalog (`out_A_E.txt`, `out_A_misc.txt`) and the program lane's gun
  scripts.
- **Why the escort is period 2, exactly [hand, from the swap catalog].**
  `A + Ebar` has six classes `c = (v_Ebar - w_A) mod <(3,2), (30,-8)>`,
  and `phi` mod 84 is a coordinate on them (`phi = 10 + 14k`). Four cross
  (`k = 0, 1, 4, 5`), two make an `E2`. A crossing in class `c` moves the
  `Ebar` by `delta(c)` and the `A` by `dA(c)` (catalog). The next `A`
  arrives at `w + G`, so the next class is `c + delta(c) - G (mod L)`,
  independent of where the collision happened. In `k`:
  `k' = k - 1 - gamma` for `k = 1, 4` and `k' = k + 1 - gamma` for
  `k = 0, 5` (from `phi(delta) = 32` or `60`). On the pristine stream
  (`gamma = 0`) the only cycle is `1 -> 0 -> 1` (catalog classes `(0, 20)`,
  `(2, 26)`), and its drift is exactly zero: the functional
  `eta = 4t + 15x` vanishes on `(30, -8)` and measures the `Ebar`'s offset,
  `eta(delta) = -62` and `78` sum to `16 = 2 eta(g)`. So the escort is
  locked at any distance, period 2, by arithmetic.
  - **Output.** `phi(dA) = 21` at `k = 1`, `35` at `k = 0`, so the `A`s
    leaving an escort alternate increments `g + (1, -4)` and
    `g - (1, -4)`: `gamma = (1, 5)`, source classes `k = (1, 3)`.
  - **A second escort is transparent.** Driven by `gamma = (1, 5)` the
    `Ebar` map has the single live cycle `(k, gamma) = (1, 1), (5, 5)`,
    with `phi(dA) = 21` both times: it shifts every `A` by the same
    amount, so its output is its input.
  - Checked by simulation (`supply/gapcheck.py`): the pristine stream
    reads `k = 2 2 2 ...`, after one escort `1 3 1 3 ...`, and after a
    second, third escort still `1 3 1 3` **[ran]**.
- **Every single object in the gun's stream becomes an escort [ran, clean
  collisions].** `supply/mealy.py` turns the catalog into a transducer
  for every `(glider, class)` state: an `A` arrives, the catalog gives the
  product and where it sits, and the next class is
  `(v_Y - v_A - G) mod L_Y`. On the pristine stream every state of
  `Ebar`, `E1`, `E2`, `E3`, `C1`, `C2`, `C3`, `D1`, `D2` and five of six `F`
  classes ends in the escort cycle `Ebar(0, 20) <-> Ebar(2, 26)` after 0 to
  9 `A`s (eating the `A`s of the absorbing steps on the way, e.g.
  `C2 -> C1 -> F -> Ebar`); `G1`, `Bbar` and `F(2, 26)` split into two
  objects or vanish. On the escorted stream (both phases) every state ends
  in the transparent cycle `Ebar(1, 2) <-> Ebar(0, 20)`, `phi(dA) = 21, 21`.
  So in the clean-collision model (objects far enough apart that each `A`
  meets one settled glider) a payload of any number of objects settles to
  gun-frame period 2, which is the program lane's 1,200-composite result
  as a theorem of that model. A divider has to be something the model
  leaves out: a bound state (two gliders close enough to interact between
  `A`s), or the splits (`F -> Bbar C2`, `G1 -> F C1 A`, `C3 D2`,
  `Ebar C1`), whose two products start at a fixed distance.
- **What any transparent gun-frame payload conserves [hand].** Summing
  increments over one gun-frame period `p` of the output (`m` single `A`s,
  gaps `G'_i`) gives `sum phi(G'_i) = phi(p g) = 214 p` exactly. With
  `phi(G') = 4 (mod 14)`: `m = p (mod 7)` (Cook width: an `A` is 6 wide,
  so a payload eats `A`s in sevens), and `sum gamma' = 5 (p - m)/7 (mod 6)`.
  For a transparent payload (`m = p`), `sum gamma' = 0 (mod 6)`, i.e.
  `sum k = 2p (mod 6)` in the source lane's classes. Pluggable necklaces
  (every cyclic pair in the source lane's table) that satisfy it: none at
  `p = 1` or `p = 2` (so no escort payload could ever plug, by arithmetic
  alone), and at `p = 3` exactly `(0, 0, 0)`, `(4, 4, 4)`, `(0, 1, 5)`,
  `(0, 5, 1)`. A transparent payload of gun-frame period 3 is the smallest
  thing that could feed a `C2` plug from the gun.
- **SAT for objects in the gun's stream [ran]** (`supply/gunsat.py`, the
  source lane's `satconv.py` with Cook's gun's stream as the left
  boundary). Unknowns: a window of `W + 1` cells moving with period
  `P = b g + a (3, 2)` (crossed by `b` gun `A`s per period, drifting
  `a (3, 2)` per period against the gun's frame: `a = 0` rides with the
  gun, `0 < a < 10 b` is lab speed strictly between `-20/77` and `0`,
  `a = 10 b` is lab-stationary, `a < 0` catches the gun); left of it the
  exact stream, right of it any `(3, 2)`- and `P`-periodic output;
  pass-through excluded; `--minper` also excludes outputs invariant under
  `P/q` for each prime `q | gcd(b, a)`. Positive control: `b = 2, a = 0`
  finds the escort at `W = 30` in 1.0 s (output gap classes `1 3 1 3`),
  UNSAT at `W = 20` (the escort's crossing zone needs about 25 cells).
  The solver is erratic above that: at `W = 40` CaDiCaL 1.5.3, Kissat
  and Glucose don't find the escort in 4–5 minutes and CaDiCaL 1.9.5
  takes 50 s.
  - **No gun-frame object of period 3 fits in 31 cells**: `b = 3`,
    `a = 0`, `W = 30`, output not `g`-periodic: UNSAT in 551 s. `W = 40`
    unknown at 600 s.
- **Near-field seeds don't modulate the gun [ran]** (`supply/near.py`,
  4,000 seeds, about 6 CPU-minutes). The only way found to get a signal
  into the gun from behind is to start it within about 20 cells of the
  gun's core: a `B` or `Bbar` there reaches the gun before the next `A`
  meets it, and nothing else outruns the stream (above). Random bits
  (widths 6–30) written 0–40 cells after the gun's core, gun-frame period
  of the window `[gun - 40, gun + 660]` after 15,400 steps: period 1
  (1,580, seed gone), 2 (1,726, escorts), 7 (540, gun dead, ether), none
  (154). The 154 are all dead guns with free `E`-family gliders drifting
  at `8/1155` against the old gun frame (`nearlook.py`; ten followed to
  40,000 steps). No live gun of period 3 or more.
- **Nothing ahead of the gun modulates it [ran]** (`supply/ahead.py`,
  every phase, gaps 0–340, 8,000 steps). The one cavity-shaped dressing
  is an `Ebar` ahead: each of the gun's `B`s crosses it and kicks an `A2`
  back into the gun's front (wall lane's `Ebar + B -> B' Ebar A2`), so the
  gun would be driven by its own reflected output. It kills the gun in all
  150 placements. So do `E1`, `E2`, `E3`, `F`, `D1`, `D2`, `C1`, `C2`,
  `C3` (744 runs between the two batches, no `A`s left behind the gun at
  the end). `G1` ahead leaves the gun running and its stream pristine
  (`k = 2`; the `G^n` grows, as the wall lane found), and a `Bbar` ahead
  is absorbed (gun-frame period 1). No live gun with a changed stream.
- **SAT census in the gun's stream [ran]** (`gunsat.py`, `census.sh`,
  `ladder.sh`; nice 12, 300–900 s caps):
  - `b = 4`, `a = 0`, `W = 30`, output not `2g`-periodic: **UNSAT** in
    662 s. So no gun-frame object of period 3 or 4 fits in 31 cells.
    `b = 5`, `W = 30`: unknown at 900 s.
  - Movers, `W = 24` (escort-sized objects need about 25): UNSAT for
    `b = 1` at every `a` in `-4 .. 11` except `a = 10`, and for `b = 2` at
    every `a` in `-3 .. 10` tried (1–70 s each). The one model,
    `b = 1, a = 10` (lab-stationary, period 107), has an empty output: it
    is the wall, absorbing the stream (a positive control for the
    lab-stationary case). So nothing escort-sized moves through the gun's
    stream at lab speeds from `-0.43` to `+0.03`, the slow-outward window
    `(-20/77, 0)` included. `b = 1, a = 1, 2` at `W = 30`: unknown at
    900 s.
- **The clean-collision closure, splits included [ran]**
  (`supply/cascade.py`). `mealy.py` stopped at splits; `cascade.py`
  keeps a list of objects with exact `phi` positions, so a two-product
  outcome inserts both in the catalog's left-to-right order (an upstream
  `B` or `Bbar` then eats the next one or two `A`s). Only `phi` mod 252
  matters (`m_X` is 14, 42, 84 or 126). Results:
  - From the gun's stream: 32 of 38 starts end as the escort (output
    `k = (3, 1)`), 6 vanish; from `(3, 1)`: 32 transparent, 6 vanish.
    Nothing else, so the theorem above holds with splits followed.
  - **Every uniform single-`A` train, all 18 classes mod 252** (the front's
    converters emit these: `E3` is `k = 1`): `k = 0` and `k = 4` trains are
    absorbed (the `C2` loop, 21 and 32 of 38 starts, as the source lane
    found by simulation); `k = 1` maps to `k = 1` transparently or eating
    7 of 8 (the left lane's `E8`), and in a two-loop tandem from a `G1`
    split eating 63 of 64; `k = 5` goes to `k = 3` eating 7 of 8, or to
    `(3, 1)`; `k = 3` is transparent; `k = 2` goes to `(3, 1)`. The
    two-gap streams reached are all fixed points. No non-pluggable train
    reaches a pluggable stream, and no clean stage makes a period above 2
    out of a uniform train.
  - **All periodic words, by length** (`cascade.py allwords n`: every
    ether-consistent word of `n` increments mod 252, every start). `n = 1`
    (18 words) and `n = 2` (153): no stage maps a non-pluggable stream to
    a pluggable one. `n = 3` (1,938 words): 3,510 (word, start) pairs do,
    every one a divide-by-15 (eats 14 of 15) emitting a uniform `k = 4`
    or `k = 0` train, on words whose necklace contains a 4 (`(4, 0, 2)`,
    `(4, 4, 2)`, `(5, 1, 4)`, `(5, 3, 4)`, `(5, 4, 3)`, ...). `n = 4`
    (26,163 words): 12,627 pairs, e.g. `(3, 3, 1, 0) -> (4)` eating 35 of
    36. So the clean model converts freely once a stream has period 3 or
    more; what it cannot do is make one. `(4, 0, 2)` even satisfies the
    gun's `sum gamma = 0`, so a transparent period-3 modifier of the gun's
    stream landing on it, followed by a clean divide-by-15, would be a
    pluggable source.
