# Rule 110's right wall and the table stream

Started 2026-12-28. Lane: on a finite configuration over a 0 background,
Rule 110's rightmost 1 never moves, so the right edge is a fixed wall.
Cook's construction needs a periodic stream of left-moving table gliders
from the right. This lane asks what the wall does next to ether, what it
does to gliders that hit it, and whether a finite structure next to it can
emit the table stream forever (a gun, several guns, or wall plus gun).

Siblings (read, not edited): Cook spec and bench at
`agent-a67b798d89ce383d2/universality/rule110-cook.md`, left front at
`agent-a30c59d9948882894/universality/rule110-left.md`, halting and TM side
at `agent-a6cdbd171a64f97b2/universality/rule110-halt.md`.

Scripts: [`scripts/rule110/wall/`](scripts/rule110/wall/).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

- Read `no-shuttle.md` (whole) and its probe scripts.
- Read Cook 2004 §3–4 and Cook 2009 §1–2 (from PDFs already in the session
  scratch) **[read]**. What the right side has to be: leaders (raw `K`,
  short `L`) and components (primary `H`, standard `I`, `J`), every one a
  cluster of `E`-family gliders (`Ē` period `(30, -8)`, `E^n` period
  `(15, -4)`, so all at speed `-4/15`). Cook 2009: appendant `Y -> II`,
  `N -> IJ`, first `I` of an appendant -> `KH`, empty appendant -> `L`, the
  first `K` moved to the end; the block word repeats. So the table stream is
  a periodic sequence of `E`-family gliders only, all at one speed (they
  never meet each other in flight). Glider periods in `(A, B)` units
  (Cook Fig. 5): `A (1,0)`, `B (0,1)`, `C (1,1)`, `D (2,1)`, `E^n (1,3)`,
  `Ē (2,6)`, `F (4,6)`, `G (2,9)`, `H (8,17)`. The only right-movers are
  `A^n` (`2/3`) and `D1`, `D2` (`1/5`); `C`s are stationary.
- **Count of wall collisions [hand].** The wall is stationary with period
  `(7, 0)` (it inherits the ether's period at a fixed cell), `(1, 1)` in
  `(A, B)` units. Cook's cross-product count `|p_a q_b - p_b q_a|` gives one
  collision for `A` against a given wall type (`|1·1 - 0·1|`) and one for
  `D` (`|2·1 - 1·1|`). So for each wall type the whole wall-collision table
  is one outcome per right-moving glider, no phases to choose.

## 1. The wall next to ether [ran]

`scripts/rule110/wall/r110.py` (bit-parallel stepper on Python big ints,
bit `b` = cell `-b`, zero comes in from the right), `wall_ether.py`,
`wall_types.py`, `hit2.py`, `lib.py` (glider words found by a periodicity
search, `gliders.py`), `classify.py`. Everything here runs in under a
second.

- **There is one wall.** Ether cut so that its rightmost 1 is at a cell of
  ether phase `q` (`q` in `3 6 7 9 10 11 12 13`, the phases where the
  ether is 1). The five odd cuts `q = 3 7 9 11 13` are periodic with
  period 7 from the first step, with the ether intact up to the wall cell,
  and they are all the same boundary at different times: its 7-cycle runs
  through wall phases `13 3 7 11 1 5 9`, and at five of the seven the row
  is exactly ether cut at that phase (at `1` and `5`, where the ether is 0,
  the wall cell is a 1 anyway). Call it `W`. Under the ether lattice
  (`(t, x) -> (t + 1, x - 4)`) only the parity of the cut phase is an
  invariant, and Rule 110 conserves glider width mod 2, so `W` is the odd
  class.
- **The even cuts are one-shot emitters.** `q = 10` and `q = 6` each emit one
  `Ē` (width 7) and become `W` (quiet after about 240 steps); `q = 12`
  emits one `F` (width 1) and becomes `W` (about 530 steps). So the wall
  *can* make the table glider, once, when it is put in the even class.
- **Gliders that hit `W`.** By the cross-product count there is one
  collision per glider. `A` is absorbed with no output (the wall is back to
  quiet within about 10 steps of contact; `A, A` and `A, A, A` 30 cells
  apart, the same); `D1` and `D2` are each reflected as one `F` (left, speed
  `1/9`), `W` restored. Checked at all five odd cut phases with identical
  results. So `W` is a perfect `A` absorber and a `D -> F` mirror, and
  nothing that `W` does by itself is periodic.
- (Detector fix, 2026-12-28: the first glider detector looked only for cells
  outside every ether window and missed `A`, `C2` and `D1`, which are bare
  phase junctions whose two ethers overlap by a few cells; `r110.defects`
  now flags changes of ether alignment. Rerun with it: the list above
  stands, and the only extra output was `A`s from the far left end of the
  field, the left front's gun, an artifact of the probe.)
- **C gliders parked next to `W` are stable** (`cwall.py`): `C1`, `C2`, `C3`
  at every gap from 0 to 41 cells and every internal phase stay put, the
  window stays 7-periodic, nothing is emitted. So `W` plus any row of `C`s
  is a stable wall of either parity.

## 2. Collisions with stationary gliders that matter for a wall gadget [ran]

`collide.py`, `collide2.py`: every relative placement of a `C` and a
left-mover (left glider's phase over its period, gap over two ether
periods); outputs classified by Cook's periods and widths (unnamed ones
shown as `family?wN`, `?wN` if not periodic at all, usually two gliders
still close together).

| collision | outcomes (left to right) |
|---|---|
| `C2 + F` | `F C2` (crossing); `B̂? F C1`; two messy ones |
| `C1 + F` | `F C1` (crossing); **`Ē C2`**; one messy |
| `C3 + F` | `B̂? F C2`; `C?w12`; two messy |
| `C2 + Ē` | `Ē C2` (Cook's crossing); `F C1`; `B̄ A`; `B?w10` |
| `C1 + Ē` | `Ē C1` (crossing); `B?w10 A`; `A5` |
| `C3 + Ē` | `F C2`; `B?w4`; `C?w4` |

`C1 + F -> Ē + C2` turns the slow `F` that `W` makes out of a `D` into the
table glider, at the price of turning the `C1` into a `C2`.

## 3. The full two-glider catalog and what it rules out [ran]

`catalog.py` (every relative placement; `catalog_1200.txt`,
`catalog_movers_C.txt` hold the raw output, 2 s each). The lines that bear
on a gadget at the wall:

- **Right-movers against tape data.** `A + C1 -> F`, `A + C2 -> C1`,
  `A + C3 -> C2` (one collision each, Cook's cross-product count `1`), and
  every `D + C` is a single destructive collision (`B?, A's`). Since `A`
  `(1,0)` and `D` `(2,1)` each have exactly one collision with `C2` `(1,1)`
  and both destroy it, **nothing that moves right can cross Cook's tape**.
  So the table stream cannot be made on the left (from the left front's
  free `A` gun) and sent across; it has to be generated on the right, by a
  finite autonomous structure between the tape and the wall. **[ran + hand]**
- **Crossings that exist:** `Ē/C2`, `Ē/C1` (Cook's), `F/C1`, `F/C2`,
  `A/Ē` (`A + Ē -> Ē A` in 12 of 18 placements, the other 6 give `E2`).
- **No crossing between `D` and `F`.** `D1 + F` and `D2 + F` give `C?w12`,
  `A2`, `B B A2 A2`, `G4`, ..., never `F D`. So a cavity between `W` (which
  turns `D` into `F`) and a left mirror cannot hold more than one signal at
  a time: two would have to cross.
- **Converters into the table glider:** `C1 + F -> Ē C2`, `A + F -> Ē`
  (15 of 18), `A + E3 -> Ē A`, `C2 + B̄ -> Ē`, `D2 + B -> Ē A`,
  `C3 + E3 -> Ē D1`.
- **Ratchet:** `A` turns `C3 -> C2 -> C1 -> F`, so `A`s pump a parked `C`
  until it leaves as an `F`.
- **The fast left-movers:** `C2 + B -> D1`, `C1 + B -> C2`, `C3 + B -> E1`,
  `D1 + B -> E1`, `D2 + B -> Ē A`.

**Parity [hand].** `W` is the odd class and stays odd only by absorbing even
total width, so a cycle `R -> W -> L` has `R - L` even. A stationary gadget
that is periodic (same cells, same place, up to a time shift) must emit an
even total width per period, since the ether next to it on the left is
shifted by what it has emitted, and a time shift moves the phase at a fixed
cell by 4, an even amount. Every `E`-family glider has odd width (`Ē` 7,
`E^n` `5 13 7 1 9`), so a gun emits an even number of them per period. For
the cavity this means a mirror that turns `L` back into `R` and leaks one
`Ē` per round trip is impossible; it has to leak two (or an even number).

## 4. Literature on guns and mirrors (Gemini search, job `gm-20261228-175507-7538`) [read by Gemini; not re-opened here]

- **One gun is known in ether**: Cook's, period `(77, -20)`, velocity
  `-20/77`, one `A` right and one `B` left per cycle (Cook 2004 Fig. 4;
  McIntosh's Rule 110 notes, node49; all 77 phases as cell strings in
  Martínez et al., arXiv:0706.3348 App. A.16, e.g.
  `gun(A, f1_1) = 11111010110011101001100101111100000100110` against
  `e = 11111000100110`). The extended `gun^n` is internally extended by
  `Ē`s; it does not emit them. Guns can be made by a `D1 + C1 + Ē` triple
  collision; several can ride in a phalanx since `A + B` annihilate.
- **No stationary oscillator of period other than 7, no reusable mirror,
  no `E`-emitting gun** is listed by Cook, McIntosh or Martínez et al.
  Martínez et al.'s flip-flop is a ring of 16 synchronized collision pairs
  in a 7,464-cell cyclotron, not a localized object.
- **Martínez et al. wrote Cook's right side into the initial condition**
  (arXiv:1609.05240 §1.4; 56,240 cells, 57,400 generations); in their
  collider framing both periodic sides come from fixed "cyclotrons". No
  one has generated the table stream with a gun.
- Universality from finite configurations on 0 is not settled either way
  in anything found (Ollinger's and Ollinger–Richard's open problems are
  about intrinsic universality; Cotler–Hongler–Hudcová 2025 list Rule 110
  self-replication as unknown). McIntosh (node92): a single 1 in vacuum
  settles to `A`s from the left meeting `C`s at the right edge.

**Seen here, too** [ran]: `junk.py` (5,000 random 40-cell seeds between
ether and `W`, 6,000 steps, 30 s) left `W` quiet in 4,998; the other two
had formed Cook's gun, which walks off left at `20/77` laying `B`s every
18.5 cells (`gunlook.py`), its `A`s arriving at `W` every 107 steps and
being absorbed. So the gun arises from junk at about 1 in 2,500 here.

## 5. Looking for a left mirror [ran]

A stationary gun at `W` without a known engine has to be a cavity: `W`
turns `D` into `F`, so the other end needs a mirror `M` that turns `F` (or
anything `W`'s reflections make) back into a right-mover and is restored.

- **Single `C`s** (the catalog): no `F + C` gives a `D` or an `A`.
- **Pairs of `C`s** (`mirror2.py`, 17 s): every type pair, the second `C`
  at every phase and at three spacings 14 apart, hit by each of `E1 E2 E3
  Ē F G1 B B4` at every phase and two distances; kept only runs where the
  pair is found again (same cells up to a time shift of up to 7 and a
  displacement of up to 28 cells) and a right-mover (`A` or `D` family)
  leaves. **None.** (2,136 runs restore the pair, all with no right-mover:
  the left-mover crossed both `C`s.)
- Naming note: the `(12, -6)` word I first called `Bbar` is in fact
  `(4, -2)`-periodic, a `B` train; its rows above stand as "`B4`". True `B̄`
  / `B̂` show up only as `Bb?wN` (period `(12, -6)`, not `(4, -2)`).
- **Random cavities** (`cavity_rand.py`, `cavity_recheck.py`, 25 s): 3,000
  random assemblies of 1 to 5 parked `C`s (type, phase, gaps 0–40) with a
  `D1`, `D2` or `A` kick between them and `W`. 2,800 were quiet by step
  5,000 and the other 200 by step 20,000 (slow `F`s leaving). No perpetual
  activity. **[dead]** for small cavities.
- **Other backgrounds next to the wall** (`backgrounds.py`, `bgwall.py`):
  the 24 attractors of Rule 110 on rings of size up to 16 (ether among
  them), each laid between ether and `W`. Ether eats most of them; two
  stationary ones (`000000111`, `00000010011`, period 7) hold a fixed
  boundary; none makes the wall active.

## 6. What the right side needs, given all this [hand]

Putting §1–5 together, the right side of a finite configuration has to
contain an **engine**: an autonomous structure, stationary or slower than
the tape front, that emits a perpetual stream whose leftward part is only
`E`-family gliders (plus slow ones that later `E`s convert), with an even
number per period.

- *Why autonomous:* nothing that moves right crosses tape data (§3), so
  nothing from the left front or from the computation reaches the wall.
  The acceptor/rejector `A`s that the tape sends right are absorbed by the
  next leader, and they could not cross a leader's `E^n`s anyway
  (`A + E1 -> D1 | C3`, `A + E2 -> E1`).
- *Why stationary or slow:* an engine that walks left at speed `v` runs
  into the tape front unless `v` is below the front's speed, which is about
  one tape character (about 50 cells) per appendant's worth of table, of
  order `10^-2` cells per step or less. Cook's gun walks at `20/77`.
- *Why only `E`s leftward:* `B` (`1/2`) and `G` (`1/3`) outrun the table
  stream, reach the tape and wreck it (`B` has one collision with each `C`,
  always destructive: `C1 + B -> C2`, `C2 + B -> D1`, `C3 + B -> E1`).
- *Why the wall cannot be the engine:* `W` is passive. It absorbs `A`s,
  returns `D`s as `F`s, holds parked `C`s, and otherwise sits at period 7;
  random junk next to it goes quiet or forms Cook's gun, which leaves.

Known engines in Rule 110 on a 0 background: the left front (speed `-1`,
`A`s rightward; the left lane's raw material) and Cook's gun (`-20/77`,
`A` right and `B` left). Neither fits the right side: the left front is at
the wrong end, and Cook's gun is too fast and leaks `B`s. A phalanx of guns
leaks the same (internal `A`/`B` pairs annihilate one for one; only the
leftmost `B`s and the rightmost `A`s escape), and a `C` parked in front of
a gun kills it (the first `B` turns the `C` into a `D1` or `E` that hits the
gun; `gunfront.py`). So with the gliders and the one gun known today,
**the table stream cannot be made**, and the right side reduces to finding
one new object: a stationary `E` gun, or equivalently (via `W`'s `D -> F`)
a stationary mirror for `F` that leaks an even number of `E`s per bounce.
Nothing like it is in the catalogs (§4) or in the small searches here (§5).
