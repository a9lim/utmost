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

## Where it stands (2026-12-29)

No programmable source. What this lane leaves is a reason the gun's
stream can't hold one with the objects Rule 110 is known to have, the
place where the reason stops, and the exact size of what would be needed.

**1. The clean-collision model is closed [hand + ran].** Call a payload
*clean* when its objects are far enough apart that every `A` meets one
settled glider at a time (the swap catalog's isolated two-body
collisions; in practice about 50 cells, where the program lane saw
escorts coexist). Then:

- The escort is period 2 by arithmetic. `A + Ebar` classes are
  `phi(v_Ebar - w_A) mod 84`; a crossing moves the class by
  `phi(delta) - phi(G)`, so with `phi(G) = 46 + 14 gamma` the `Ebar` map
  is `k -> k - 1 - gamma` (`k = 1, 4`), `k -> k + 1 - gamma` (`k = 0, 5`),
  `k = 2, 3` absorbed. On the pristine stream (`gamma = 0`) its only live
  cycle is `1 <-> 0`, with zero drift (`eta = 4t + 15x` gives
  `-62 + 78 = 2 eta(g)`). The `A`s leave it alternating
  `gamma = (1, 5)`, gap classes `k = (1, 3)`. On that stream the only live
  cycle shifts every `A` by the same amount: transparent.
- Every object becomes that escort or vanishes. `cascade.py` runs every
  `(glider, class)` start (`Ebar`, `E1`–`E3`, `C1`–`C3`, `D1`, `D2`, `F`,
  `G1`, `Bbar`; 38 starts) through the catalog with splits followed: 32
  end as escorts, 6 vanish; downstream of an escort, 32 are transparent,
  6 vanish.
- **So, in the clean model, a gun-borne payload is a stateless filter, the
  stream at any point right of a live gun is the pristine `k = 2` stream
  or the escorted `(1, 3)` stream (up to translation), and no object stays
  anywhere but in the gun's frame** (everything placed at the wall
  becomes an escort and leaves at `-20/77`). A live gun lights the wall
  for ever with a stream no `C2` plugs; the class arithmetic below says no
  period-2 stream from the gun could be plugged anyway.
- The same closure over every uniform single-`A` train (all 18 classes mod
  252, which covers the front's converters' outputs) never reaches a
  pluggable stream and never makes a period above 2: `k = 1` and `k = 5`
  admit dividers (`E8`, 8 to 1; a two-loop tandem, 64 to 1) that keep the
  class odd, `k = 3` is transparent, `k = 2` doubles to `(3, 1)`, which is
  a fixed point. Over all words of 1 or 2 increments no clean stage maps
  non-pluggable to pluggable.
- What the clean model can do is convert once period 3 exists: 3,510
  (word, start) pairs among the 1,938 period-3 words are clean
  divide-by-15s to a uniform `k = 4` or `k = 0` train, and three of their
  necklaces, `(0, 2, 4)`, `(3, 5, 4)`, `(3, 4, 5)`, satisfy the gun's
  constraint below. **The barrier is exactly making period 3.**

**2. Class arithmetic for any transparent gun-frame payload [hand].**
Over one output period of `p` gun periods with `m` single `A`s,
`m = p (mod 7)` and `sum gamma' = 5 (p - m)/7 (mod 6)`; for a transparent
payload `sum k = 2p (mod 6)`. With the source lane's pair table: no
pluggable necklace at `p = 1, 2`; at `p = 3` exactly `(0)`, `(4)`,
`(0, 1, 5)`, `(0, 5, 1)`.

**3. Where the model stops, and what was checked beyond it [ran].**
Outside the clean model are bound states (gliders close enough to act
together on one `A`) and objects not in the catalog.

- SAT (`gunsat.py`): no gun-frame object of period 3 or 4 (output not of
  a smaller period) fits in 31 cells (UNSAT, 551 s and 662 s), nor of
  period 5, 6, 7 or 8 in 27 cells (UNSAT, 1–3 minutes each); no object of
  25 cells moves through the gun's stream at any lab speed from `-0.43` to
  `+0.03` with `b = 1` or `b = 2` crossings per period, the wall excepted.
  The escort itself needs about 25 cells, so these windows hold
  escort-sized things, not bound pairs (about 50).
- Random bits: 4,000 near-field seeds (0–40 cells behind the gun's core,
  the only place a `B` can reach the gun before an `A` meets it) and 8,000
  far-field seeds (150–400 cells): gun-frame periods 1, 2, or a dead gun.
- Tight composites (`tight.py`): 8,000 payloads of two or three catalog
  gliders with cores 0–60 cells apart, so bound states are placed (the
  wall lane's `compose` had kept them 56+ cells apart): periods 1 or 2.
- `A + G^n` for `n = 2 .. 5`: no crossing class, so `G1` and `Ebar` are
  the only catalog gliders an `A` passes through.
- Gliders ahead of the gun, every phase, gaps to 340: all kill it except
  `G1` (stream unchanged) and `Bbar` (absorbed).

**4. Read on the four routes.**

- *Divider in the gun's stream:* closed for clean payloads (stateless) and
  for compact ones up to 31 cells at periods 3 and 4; 8,000 random bound
  states of catalog gliders all period 1 or 2. Open: a rare bound state
  random sampling misses, and objects outside the catalog wider than 31
  cells.
- *Modulated gun:* from behind only the near field can reach it (a `B`
  within about 20 cells of the core; nothing else outruns the stream), and
  4,000 near-field seeds never modulated it. From ahead, every single
  glider kills it or leaves it alone. Open: multi-glider dressings.
- *Cavity with an output port:* not tested here beyond the ahead census
  (an `Ebar` ahead is the cavity-shaped dressing; it kills the gun). The
  program lane's two-gun phalanx has no port. *Since tested:* a frozen
  counter with no port ([`rule110-cavity.md`](rule110-cavity.md); map §3.2
  row S6).
- *Slow mover (lab speed in `(-20/77, 0)`):* none in the clean model
  (every object locks with zero drift or dies), none of 25 cells (SAT).

**5. What would settle more [open].** For jobe, when it's quiet:

- The source lane's `n = 2` converters of the front's stream
  (`(0, 0, 5)`, the one slot where a pluggable necklace meets the class
  relation at the smallest period): `cd
  ~/scratch/utmost-source/rule110/source && setsid -f nohup nice -n 12
  ~/scratch/utmost-source/venv/bin/python census.py 50 3000000 21
  2:11:31:1 > ~/scratch/utmost-source/n2_3M.txt 2>&1`. 21 instances, one
  per worker, each capped at 3M conflicts (the source lane's 1.5M took
  about 4 minutes on the Mac), so about 10–15 minutes wall and 4 CPU-hours,
  under 0.5 GB each. Unknowns again at 30M (about 1.5 hours each).
- Pushing the gun-frame bound past escort size: copy
  `universality/scripts/rule110/` to `~/scratch/utmost-supply/rule110/`,
  then in `supply/`: `for b in 3 4; do for w in 36 40; do setsid -f nohup
  nice -n 12 timeout 3600 ~/scratch/utmost-source/venv/bin/python
  gunsat.py $b 0 $w --minper --solver cadical195 >
  ~/scratch/utmost-supply/b${b}w${w}.txt 2>&1; done; done` (four
  instances, an hour each at most, under 1 GB). Worth less than the first:
  a bound pair of escorts needs about 50 cells.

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
- **Far-field random seeds [ran]** (`near.py 20000.. 8000 150 400 8 40`,
  about 13 CPU-minutes): random bits, widths 8–40, written 150–400 cells
  behind the gun's core, gun-frame period after 15,400 steps: 1 (3,618)
  or 2 (4,382), the gun alive in all 8,000. Nothing else.
- **Which period-3 streams one clean stage makes pluggable, by engine
  [hand, from the `allwords 3` hits].** The hit necklaces are `(0, 2, 4)`,
  `(2, 4, 4)`, `(3, 5, 4)`, `(3, 4, 5)` and `(1, 4, 5)` (each in three
  rotations). A transparent period-3 payload on the gun's stream needs
  `sum k = 0 (mod 6)`: `(0, 2, 4)`, `(3, 5, 4)` and `(3, 4, 5)` qualify. A
  converter of the front's stream with `m = 3` needs `30 + 14K = 8n
  (mod 84)`, so `K` odd; none of the five has odd `K`, so on the front's
  side the direct targets stay the source lane's pluggable necklaces
  (`(0, 0, 5)` at `n = 2`). `T3`'s `(4, 4, 3)` (`K = 5`) goes to `(5)`
  eating 14 of 15 and then to `(3)`, as the source lane found.
- **Tight composites [ran]** (`supply/tight.py`, 8,000 payloads, about 11
  CPU-minutes). The wall lane's `compose` keeps each glider's 28-cell ether
  margins, so a "gap 14" pair in the program lane's scans started 70 cells
  core to core and bound states were never placed. `tight.py` composes
  cores directly: two or three catalog gliders (`Ebar E1 E2 E3 F C1 C2 C3
  D1 D2 G1`, random phases), the first 150–400 cells behind the gun's core,
  the rest 0–60 ether cells after the previous core. Gun-frame period after
  15,400 steps: 1 (1,580) or 2 (6,420). Nothing else.
- **`G^n` isn't crossed by `A`s [ran]** (`G1 + B -> G2 -> ...` grown with
  the catalog, then `A + G^n` for `n = 2 .. 5`, nine classes each): no
  `G^n A` outcome. With `G1`'s single crossing class and `Ebar`'s four,
  the catalog has no other glider an `A` crosses, so no other candidate
  for a clean stateful stage.
- **Positive control in the escorted stream [ran]**: `gunsat.py 2 0 30
  --pre 0:300 --off 2000` (an escort 300 cells behind the gun, the window
  2,000 cells further on) finds a second escort in 4.7 s, output `(1, 3)`:
  the tool sees objects in a modified stream too.
- **Longer gun-frame periods, `W = 26` [ran]** (`ladder.sh`, `--minper`,
  so the output's period is exactly `b` gun periods): `b = 5, 6, 7, 8` all
  UNSAT (52, 177, 73, 55 s). With `b = 3, 4` at `W = 30`: no gun-frame
  object of 27 cells makes any period from 3 to 8.
