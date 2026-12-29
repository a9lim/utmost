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
