# Rule 110: the two-gun cavity, and whether it has an output port

Started 2026-12-29. Lane: two Cook guns at one speed face each other across
a cavity (gun 1 on the left, its `A`s going right into the cavity; gun 2 on
the right, its `B`s going left into it; they annihilate pairwise). The
program lane read it as a delay-line store with no output port
([`rule110-program.md`](rule110-program.md), "Two guns at the same speed
form a shielded cavity"). This lane re-runs it, looks for a port (gun 1's
`B`s left, gun 2's `A`s right, a third gun, a `B` escaping through a hole),
or says why there can't be one. Background:
[`rule110-supply.md`](rule110-supply.md) (gun-frame arithmetic, the clean
model), [`rule110-wall.md`](rule110-wall.md) (the phalanx, the `B`
reactions).

Scripts: [`scripts/rule110/cavity/`](scripts/rule110/cavity/) (`cav.py`
builds and runs cavities with the wall lane's `compose` and identifies
objects with the source lane's `identify_str`). Marks: **[ran]**,
**[hand]**, **[read]**, **[open]**, **[dead]**.

## Where it stands (2026-12-29)

**The cavity is a counter, not a delay line [ran].** Its only state is the
pairing offset `c` (gun 2's `B` number `i + c` annihilates gun 1's `A`
number `i`), which fixes where the two streams meet in the gun frame. For
each `c` the cavity is exactly periodic, period 77 in the gun frame. A hole
in gun 1's `A` stream doesn't circulate: it travels right to the meeting
point and moves it `7918/539 = 14.69` cells toward gun 1, for good (seven
`A`s deleted from a settled cavity: the meeting point goes from 875.9 to
773.0, i.e. `7 x 14.69`, and stays there through the run). A `B` hole
moves it the same distance the other way. Nothing comes back toward gun 1,
so no hole pattern circulates and no returning `B` re-cuts a hole. What the
cavity holds is one integer in a range of about `D / 14.69` values (`D` the
gun separation), set by transients and then frozen.

**Neither gun can be reached except to kill it [ran + hand], so there is no
port.** A live gun's external streams depend only on its own phase. In the
gun frame both of its streams flow away from it, so anything that changes
it has to cross one of them first.

- *Gun 1 from the cavity (behind).* A `B` at every one of 10,188
  placements within 40 cells behind the core, at all 77 gun phases and 4
  `B` phases, is cancelled by an `A`. The gun keeps its place and phase,
  and its front stream matches the control's cell for cell
  (`hitgun.py B 0:77 0:40 2000 600`). The other catalog gliders that move
  left in the gun frame lock as escorts or dissolve in the `A` stream
  (program and supply lanes).
- *Gun 2 from the cavity (ahead).* An `A` placed 17 or more cells ahead of
  the core is cancelled by a `B`, and the gun is unchanged at all 77
  phases. Placed within 16 cells it can kill the gun, but an `A` arriving
  from the cavity never gets that close: it passes 17–29 first, where every
  phase gives `same` (`hitgun.py A@L 0:77 0:30`, 6,598 same, 332 dead, all
  at `d <= 16`). The gliders that cross gun 2's `B` stream (`F`, `Ebar`)
  kill it on arrival, at every phase and gap (supply lane's ahead census).
  Everything else that the `B`s meet is converted to left-movers, which
  drift back toward the meeting point.

So both guns' outputs are the pristine Cook streams for as long as both
live: gun 1's `B`s at `(77, -20)` spacing, gun 2's `A`s in class `k = 2`.
The cavity's one way out is to kill a gun, which happens once.

## Log (appended as work proceeds)

- Read the program, supply, wall and plug notes and the gun scripts
  (`gunarr.py`, `gapcheck.py`, `ahead.py`, `near.py`).
- **Steady cavities [ran]** (`cav.py`; scratch probes). `[gun][L][gun]`,
  `L = 300, 600`: the window from gun 1 to gun 2 repeats exactly every 77
  steps, shift `-20`, from step 616 to 6,160. The first `A` and the first
  `B` meet at `214/231 : 37/154` of the way across, i.e. at `0.794 D` from
  gun 1. Every later pair meets at the same gun-frame point, since `A + B`
  has a single collision class (annihilation, swap catalog).
- **A hole moves the meeting point and stays absorbed [ran]**
  (`holes.py 1000 2310 A 7 2 20`, 5 s). Seven consecutive `A`s of gun 1's
  stream (width 42, 0 mod 14, so the edit is ether-consistent) replaced by
  ether in a settled cavity: the meeting zone (max rightmost `A`, min next
  defect, over one period) goes from (875.9, 876.4) to (773.0, 773.6)
  within 8 periods and is constant for the rest of the run; gun 2's `A`
  stream right of it is unchanged. The shift per hole is
  `77 v_A v_B / (v_A + v_B)` with gun-frame speeds `v_A = 214/231`,
  `v_B = 37/154`: `7918/539 = 14.69`, and `7 x 14.69 = 102.8` is what moved.
- **Pre-running gun 2 [ran]** (`walk.py`; `cav.gun_window`). Starting gun 2
  `n` periods early puts its `B` train in the cavity and walks the meeting
  point toward gun 1 (`n = 55, 58, 60, 62` at `D` about 1,200: 231, 206,
  212, 206, matching `0.794 D - 14.69 n` given each run's separation). The
  meeting point can't come closer than the gun's mouth this way, since the
  `B` train has to start right of gun 1's word. The first `B`s of a gun
  started from Martínez et al.'s phase are a transient (`A~w10`, `?w10`
  before the regular train), so `n` counts are off by a few where the
  window keeps them.
- **`B`s behind a gun [ran]** (`hitgun.py B 0:77 0:40 2000 600`, 33 s). A
  lone gun run `tau` steps (all 77), a `B` (all four phases) inserted `d`
  cells right of the core's end (`d = 0..39` wherever those cells are
  ether; 10,188 placements), 2,000 steps, then the gun's phase-0 core looked
  for in the next period and the 540 cells ahead of it compared with a
  control run: `same` in 10,188 of 10,188. No death, no displacement,
  nothing extra ahead. (The supply lane's `near.py` counted a displaced
  live gun as period 1 too, since its window doesn't track the gun's
  position, so its census couldn't have seen a modulated gun; this scan
  checks place and phase directly.)
- **`A`s ahead of a gun [ran]** (`hitgun.py A@L 0:77 0:30 2000`, 12 s): 6,598
  `same`, 332 `dead`, every death at `d <= 16` (43, 40, 37, ... at `d = 0, 1,
  2`, ...). An `A` coming from the cavity passes `d = 17..29` before it can
  reach `d <= 16`, and all of those placements, at every phase, are cancelled
  by a `B` with the gun unchanged.
- **What gets through an `A` [ran]** (`leftcat.py`, swap catalog with the
  cavity's `B`-family products registered). `A + B` annihilate (1 class);
  `A + Bbar -> B~w10` (3 of 3), `A + B~w10 -> B~w2` (1 of 1): a `B`-family
  glider of width `8n mod 14` loses one `B` per `A` it meets, so a `Bbar`
  coming through gun 1's stream ends as a single `B` and then cancels one
  more `A`. `A + E2 -> E1`, `A + E3 -> E2 | Ebar A`, `A + E1` makes
  right-movers; `Ebar` locks (program lane); `G1` passes in one class of
  nine and ends as escorts in the gun's stream (program lane). So of
  everything that moves left in the gun frame, only single `B`s arrive in
  gun 1's near field from the cavity, and a single `B` is cancelled at every
  phase (above).
- **Other gliders in a gun's near field [ran]** (`hitgun.py`, exact place
  and phase, 2,000 steps). Behind (`d = 0..39` after the core):
  `Bbar` 20,126 same / 10,438 dead (dead only at `d <= 30`, falling from 691
  at `d = 7` to 1 at `d = 30`), `G1` 106,878 / 96 (dead at `d <= 8`), `Ebar`
  76,410 / 0, `E1` 38,205 / 0. Ahead (`d = 0..23` before the glider word's
  28-cell margin): `F` 66,528 dead of 66,528, `Ebar` 55,440 of 55,440, `D1`
  18,480 of 18,480, `A^3` and `A^4` all dead, `A^2` 6,059 dead / 871 same,
  `G1` 77,616 same of 77,616. No single glider, at any phase and
  distance, leaves a live gun displaced.
- **An escort is a threshold, read by killing gun 2 [ran]** (`thresh.py
  1200 300 30000 n ...`). Gun 1, an `Ebar` locked about 500 cells behind
  it, gun 2 about 1,200 away started `n` periods early. For `n <= 22` the
  meeting point is right of the escort (577 at `n = 20`, 547 at `n = 22`)
  and the cavity stays at gun-frame period 2 with both guns alive. For
  every `n` from 24 to 45 the meeting point would lie left of the escort,
  so gun 2's `B`s reach it before gun 1's `A`s. The two meet in a composite
  that absorbs both streams (`?w11`, `E~w5`, `?w9`, `?w7` in turn), drifts
  right at about 0.036 cells per step in the gun frame, and kills gun 2
  (dead by step 30,000 in all nine runs). Gun 1 is untouched and its `A`s
  then run out through the cavity. So the counter can be compared with a
  stored position, but the comparison comes out once, as a gun's death.
- **Junk next to a gun can displace it, from ahead only [ran]**
  (`junkgun.py`, random bits of width 6–30 at `d = 0..40`, random gun
  phase, 3,000 steps, exact place and phase). Behind: 16,535 same, 3,465
  dead of 20,000, no displacement. Ahead: 3,077 same, 16,912 dead, and 11
  live guns displaced, at five offsets (`(dt, dx)` mod `(77, -20)`:
  `(28, -50)` four times, `(16, -44)` three, and `(5, -70)`, `(60, -20)`,
  `(61, -62)`, `(64, -68)` once each; seeds 1396, 4136, 4522, 5314, 7428,
  10636, 15490, 16302, 17540, 18492, 19966). The junk merges with the gun
  at once; the gun runs a transient of about 400 steps (an odd `B`-family
  glider ahead, an `E2` and an `A~w2` behind) and comes back whole, 40–60
  cells forward. So a modulated gun exists as a one-shot event (the supply
  lane's route 2, "multi-glider dressings"), but only from junk already in
  the front near field. Nothing reaches that from the far side except `F`,
  `Ebar` and single `A`s, and those kill or cancel at every phase.
