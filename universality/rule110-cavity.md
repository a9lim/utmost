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

Short version: the cavity doesn't hold a pattern, and nothing in it can
reach either gun except to kill it, so it has no port. The obstruction is
dynamical (each gun shields itself behind its own two streams), not
arithmetic. Two side results: a stored position can be compared with the
count, once, by killing gun 2; and junk in a gun's front near field can
displace a live gun, once, which the supply lane's near-field census
couldn't have seen.

**1. The cavity is a counter, not a delay line [ran].** Its only state is
the pairing offset `c` (gun 2's `B` number `i + c` annihilates gun 1's `A`
number `i`; `A + B` has one collision class). That offset fixes where the
two streams meet in the gun frame, and for each `c` the cavity is exactly
periodic, period 77 in the gun frame. A hole in either stream travels to
the meeting point and moves it `7918/539 = 14.69` cells, toward the gun
that lost the glider, for good:

- Seven `A`s deleted from a settled cavity (width 42, so the edit is
  ether-consistent) move the meeting point from 875.9 to 773.0 from gun 1
  (`7 x 14.69 = 102.8`).
- Twenty-eight `B`s deleted move it from 3,655.1 to 4,066.4
  (`28 x 14.69 = 411.3`).
- Nothing travels back. So no hole pattern circulates, no returning `B`
  re-cuts a hole, and the program lane's "returns holes as `B`s and
  restores itself" doesn't happen: the cavity keeps the count instead.

What the cavity holds is one integer, in a range of about `D / 14.69`
(`D` the gun separation), clamped at both mouths (below). It is set by
transients and then frozen. Objects added to the cavity don't make it
dynamic in the clean model: in gun 1's `A` stream they become escorts
(period 2), and nothing locks in gun 2's `B` stream (an `Ebar` there is
pushed about 17.5 cells right per crossing, an `F` about 4.9). So a
cavity's gun-frame period is at most 2, the same barrier as a single gun's
payload **[hand, from the catalog displacements]**. Bound states are
outside this: one (below, "threshold") drifts until it kills gun 2.

**2. No port: each gun is shielded by its own streams [ran + hand].** A
live gun's external streams depend only on its place and phase. In the gun
frame both of its streams flow away from it, so whatever changes it has to
reach its near field (within about 30 cells of the core) by crossing one of
them.

- *Gun 1, from the cavity (behind).* Crossing `A`s: a `B`-family glider
  of width `8n mod 14` loses one `B` per `A` (`A + Bbar -> B~w10`,
  `A + B~w10 -> B~w2`, then `B`, then nothing), `Ebar` locks, `G1` ends
  as escorts, `E^n` steps down to right-movers. So only single `B`s
  arrive, and a single `B` in any ether gap within 60 cells behind the
  core, at every gun phase and `B` phase, is cancelled. The gun keeps its
  place and phase, and its front stream matches the control's cell for
  cell (10,188 of 10,188 on a gun 0–1 period old, 8,903 of 8,903 on one
  2–3 periods old).
- *Gun 2, from the cavity (ahead).* Crossing `B`s: only `F` (3 of 4
  classes) and `Ebar` (both) get through. `C`, `D`, `A^n` become
  left-movers or single `A`s, and `E^n`, `G^n` absorb `B`s and drift back.
  A single `A` in any gap within 40 cells ahead of a gun 2–3 periods old is
  cancelled with the gun unchanged (3,826 of 3,826). `F` and `Ebar` kill it
  at every phase and distance (62,990 and 51,862 of the same, as in the
  supply lane's ahead census).
- *At the clamps.* When `c` is extreme, the meeting point sits at a gun's
  mouth and the annihilations happen in its near field. The scans above
  are exactly that case, so the counter saturates there with the guns
  intact.
- *Three or more guns.* A middle gun is shielded on both sides the same
  way. `[gun][600][gun][900][gun]` run 12,000 steps keeps all three guns at
  their unperturbed place and phase, with gun 1's front and gun 3's rear
  pristine.

So gun 1's `B`s (left) and gun 2's `A`s (right, class `k = 2`) are Cook's
pristine streams for as long as both guns live, whatever the cavity holds.
The cavity's only output is a gun's death, which happens once.

**3. What arithmetic says [hand].** It doesn't close the port; the shield
does.

- A gun displaced by `delta_j` at its `j`-th period with no net drift
  emits `A` gaps `g + delta_j - delta_(j-1)`. Summing `phi` gives
  `sum k = 2p (mod 6)` over a modulation period `p`, the supply lane's
  condition for a transparent payload. So at `p = 3` the pluggable
  necklaces `(0,0,0)`, `(4,4,4)`, `(0,1,5)`, `(0,5,1)` are all allowed for
  a modulated gun.
- By width, a `B` absorbed from behind with the front stream intact costs
  `1 (mod 7)` `A`s, so one-for-one cancellation is the cheapest outcome
  but not the only one. Displacements in the ether lattice are allowed.
- What forbids a port is that nothing but `B`s (behind) or `A`, `F`,
  `Ebar` (ahead) ever arrives, and those cancel or kill.

**4. Side results [ran].**

- *An escort is a threshold, read once.* A locked `Ebar` in gun 1's stream
  with the meeting point walked past it (gun 2 started 24 or more periods
  early): gun 2's `B`s reach the escort first, the two streams meet in a
  composite that absorbs both and drifts right at about 0.036 cells per
  step, and gun 2 dies (eight of eight runs to 30,000 steps). With the meeting
  point right of the escort (`n <= 22`), period 2 for ever.
- *Junk ahead of a gun can displace it, once.* Random bits (widths 6–30)
  written within 40 cells ahead of a gun leave a live, displaced gun in 11
  of 20,000 trials on a young gun and 1 of 10,000 on one 2–3 periods old.
  The displacements, `(dt, dx)` mod `(77, -20)`, are `(28, -50)` four
  times, `(16, -44)` three times, and `(5, -70)`, `(60, -20)`, `(61, -62)`,
  `(64, -68)`, `(26, -64)`, about 40–60 cells forward. Written behind
  (30,000 trials) the junk never does this. So a modulated gun exists as a
  one-shot event (the supply lane's route 2), but only from material
  already in the front near field. No single glider does it, at any phase,
  on either side (about 870,000 placements), and neither do pairs of `F`
  and `Ebar` ahead (about 70,000).
- *A blind spot in the earlier census.* `near.py`'s window test is anchored
  on the unperturbed gun, so it counts a displaced live gun as period 1,
  the same as an untouched one. The scans here check place and phase
  directly. Behind the gun they agree with it: nothing displaces.

**5. Open.** A front dressing that displaces a gun and is itself restored,
which would make a repeatable modulation. The only material that reaches a
gun's front from afar is `F`, `Ebar` and single `A`s (those cancel or
kill), so such a dressing would need its own supply arriving with it. That
is the supply problem again, one level down.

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
  2`, ...). Correction (below): those deaths are on a gun less than one
  period old, which hasn't made its first `B` yet; on a gun 2–3 periods old
  every placement is `same`.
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
  (dead by step 30,000 in all eight runs). Gun 1 is untouched and its `A`s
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
- **The scans again on an older gun [ran]** (`hitgun.py X 154:231 ...`,
  `junkgun.py ... 154`). Inserting a glider needs 42 cells of clean ether,
  so on a gun 0–1 period old the newest `B` or `A` may be missing between
  the glider and the core. Run at gun ages 154–230 steps: `B` behind
  (`d < 60`) 8,903 same of 8,903; `A` ahead (`d < 40`) 3,826 of 3,826
  same (the young-gun deaths were placements with no `B` in the way, which
  a gun older than a period always has); `F` ahead 62,990 dead of 62,990;
  `Ebar` ahead 51,862 of 51,862 dead; `Bbar` ahead 24,735 same; `G1` ahead
  91,532 same; `Bbar` behind 21,427 same / 5,048 dead (`d <= 21`); `G1`
  behind 92,775 / 78 (`d <= 8`). Junk ahead 10,000: 2,064 same, 7,935 dead,
  1 displaced (`(26, -64)`, seed 8291); junk behind 10,000: 8,258 same,
  1,742 dead. A full front `B` stream has no 42-cell gap (`B`s are 18.5
  apart), so arrivals deep in it are covered by the supply lane's ahead
  census (gaps to 340) and the pair scan, which start the glider far out.
- **`B` holes [ran]** (`holes.py 4500 9240 B 7 1 40`, 20 s): seven of gun
  2's four-`B` clumps (28 `B`s, width 0 mod 14) deleted from a settled
  cavity move the meeting point from 3,655.1 to 4,066.4 (`28 x 14.69 =
  411.3`) and it stays.
- **Pairs ahead [ran]** (`pairahead.py X1 X2 0,7,14,28 0,20,60,140`): `F F`
  18,224 dead / 2,512 same, `F Ebar` 11,891 / 5,389, `Ebar Ebar` 13,107 /
  1,293, `Ebar F` 17,280 dead of 17,280. A second crosser sometimes saves
  the gun (each alone kills it), but none of the 69,000 runs displaces it.
- **Three guns [ran]** (`three.py 600 900 12000`): all three at their
  unperturbed place and phase, gun 1's front clumps `4444...` and gun 3's
  rear classes `2222...`.
