# Rule 110 from finite rows with halting event `eventD`

Started 2026-12-28. Lane: `R110.Universal R110.eventD`, the half that would
make `R110D63` at `(6, 3)` and `R110D36` at `(3, 6)` universal. An encoding
of Turing machines as finite rows on a 0 background whose right wall stays
in the ether's period-7 class `W` (A's allowed) while the simulated machine
runs, and receives a `D` (D1 or D2) after it halts. Background:
[`rule110-engine.md`](rule110-engine.md) §2–4 (the detector and what fires
it), [`rule110-cook.md`](rule110-cook.md), [`rule110-left.md`](rule110-left.md),
[`rule110-wall.md`](rule110-wall.md), [`rule110-swap.md`](rule110-swap.md),
[`rule110-halt.md`](rule110-halt.md).

Scripts: [`scripts/rule110/eventd/`](scripts/rule110/eventd/) (they import
the swap lane's `st.py`/`catalog.py` and the wall lane's `lib.py`).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

- Read the six sibling notes, `R110.lean` (`Universal`, `Valid`) and
  `R110D63.lean` (`eventD`).
- **A overtaking a D [ran]** (`swap/catalog.py A D1`, `A D2`; one collision
  class each, by Cook's cross-product count `|1·1 − 0·2| = 1`):
  `A + D2 → D1` and `A + D1 → C2`. So a `D2` survives one overtaking `A`
  (as a `D1`) and a `D1` none; the front's five-`A` objects kill any `D`.
  With the D-vs-everything rows of the wall lane's catalog (every `D + C`
  destructive, `D + Ebar`, `D + F`, `D + E1/E2` destructive, `D1 + E3 →
  Ebar D1` the one pass-through), a `D` that fires `eventD` has a path to
  the wall that is empty except for at most one overtaking `A` (if it
  started as a `D2`) and `E3`s (if it is a `D1`).
- **Parked receivers [ran]** (`receiver.py`, `receiver2.py`, 75 s). A `C1`,
  `C2` or `C3` parked next to a `W` wall (every phase, gaps 0–27, five cuts)
  never fires `eventD` alone (0 of 2,940). A train of `k` equally spaced
  single `A`s (spacing 0–40, every phase) hitting a parked `C1` fires it for
  **exactly `k = 5` or `k = 6`** (1,239 and 1,344 of 2,583 placements; the
  spacing classes split between the two, presumably by whether one `A`
  crosses the intermediate `Ebar` rather than converting it), and never for
  `k ≤ 4` or `k ≥ 7`. `C2` needs one more `A` (6/7), `C3` two (7/8). The
  chain is the catalog's: `A + C1 → F`, `A + F → Ebar`, `A + Ebar → E2`
  (or a crossing), `A + E2 → E1`, `A + E1 → D1`, and the `D1` runs into
  the wall; one more `A` turns the `D1` into a `C2` (`A + D1 → C2`) before
  it gets there. So a parked `C` next to `W` is a halt receiver for a
  layout in which nothing reaches the wall before the halt, and a hazard in
  one where the stream does.
- **The front's own stream on a parked C [ran]** (`lit.py`, 55 s). The
  front's exact eventual pattern (states 3 and 4, depth 700), ether, a
  `C1`/`C2`/`C3` at 33 positions, the wall at gaps 0–40 and two cuts, 6,000
  steps: `eventD` never fires except at step 1 on a few gap-0/4 cuts (a cut
  artifact of putting the `C` against the wall). Without the `C`, never.
  So the stream's five-`A` packets (`A^4 + A`, not five spaced `A`s) do
  not complete the receiver chain near the wall. A stray `C` near a wall
  that the raw stream reaches is not a hazard, and "stop plugging the
  stream" is not by itself a halt signal for a parked `C`.
- **Plugs in the stream [ran]** (`plug.py`, `bursts.py`, `look.py`; a few
  minutes). Random junk of `J` cells dropped 200 cells past the front's
  state-3 pattern, a probe column 150 cells right of it, 8,000 steps
  (`out_plug3.txt`). Calibration: no junk, a gap of at most 51 steps
  between passages; any single `C`, `Ebar`, `D1` gives an eater, gaps of
  233; `F` a 1,360-step transient, then the same; `B`, `G` are destroyed.
  Of 2,000 seeds each, the probe was dark from step 1,200 to 8,000 for 3
  (`J = 20`), 12 (`J = 40`) and 31 (`J = 80`). Three `J = 20` ones run to
  60,000 steps with the wall 48,500 cells away: one is a 24-to-1 divider (a
  passage every 1,920 steps at the probe, steps 13,516–44,236) that then
  collapses to the raw stream; the other two converge to one structure, a
  first eater (moving left at about 0.11) whose output is triples of `A`s
  every 1,840 steps, and a second stage that absorbs every triple with
  nothing passing to its right for about 48,000 steps, then breaks at step
  49,699 (both seeds, the same step), after which the triples flow. So a
  dark stretch of `10^4` steps is cheap (two eaters from 20 random cells),
  and none of these is permanent: every chain here ends as the left lane's
  chains did, a later stage destroyed and an earlier one's output flowing.
- **Coordinator's relay from the passes lane (2026-12-28) [read, not
  re-checked here]:** at a `W` wall the first firing of `eventD` is a pure
  suffix event: a row ends `1^6` ⟺ the next ends `00001` ⟺ the one after
  ends `00011`, which implies `eventD`; on every D placement in the hit
  battery the first `eventD` is the first "ends `00011`", 2 steps after the
  first "ends `111111`"; A trains and quiet rows never push the wall's
  trailing run of 1s past 5 (`rule110-passes.md` on branch
  `worktree-agent-ae6098846a5209be6`). So the halt is "the trailing run
  reaches 6", whatever does it. Bearing on this lane: the argument below
  about what can reach the wall is about any object that makes the run 6,
  not only a D; it still needs non-`A` material in the wall's last cells,
  and that material can only have come from the left (the wall emits
  nothing), so the lineage argument is unchanged. The parked-`C1` receiver
  fires through a `D1` that the chain makes, and its firings are first
  firings.
- **A receding plug for single-`A` trains [ran]** (`plug2.py`, 46 s;
  `st.py`, `plug3.py`). A `C2` hit by a uniform train of 40 single `A`s
  (spacing parameter 0–129, every phase): in about half the spacing classes
  (period 28 in the spacing; 21 of 21 phase pairs inside a class, 7 or 14
  at its edges) nothing at all passes a probe 100 cells to its right, and
  `eventD` never fires; in the other half `A`s get through. The defect
  picture (`st.py 12 24 0 0 60 1500 700`) shows what it is: the receiver
  chain run as a loop, `C2 → C1 → F → Ebar → E2 → E1 → D1 → C2`, seven
  `A`s per turn and nothing out, the `D1` caught by the next `A` before it
  gets anywhere, the whole thing receding about 60 cells per turn (about
  0.1 cells per step at this spacing). Width check: 7 `A`s = 42 ≡ 0
  (mod 14), the condition for a pure absorber. In the leaking classes one
  `A` crosses the `Ebar` (4 of 6 classes do). 200 `A`s at spacing 24: one
  `A` leaked in the whole run (the start, or a long beat, not looked at).
  So a single `C2` is a permanent dark-maker for a single-`A` stream of the
  right spacing class, at the cost of receding; and if its stream stops
  just after an `E1 → D1` turn, the `D1` runs to the wall in the dark.
- **Coordinator's relay from the detectors lane (2026-12-28) [read]:**
  `R110D36` at `(3, 6)` is now in Lean on `eventD` (same `halts_iff`,
  `witness` on `propext`, `Quot.sound`), so `Universal eventD` moves both
  cells; `run6` ("the row ends `1^6`") has an exact `(3, 6)` detector
  (`R110R36`, simulation only) but differs from `eventD` on transients (798
  of 8,192 14-cell rows show `eventD` with no `run6`), and none of 13
  candidate events is cheaper. This lane stays on `eventD`; everything
  below is about the CA side and holds for either event behind ether.
- **Gun streams are not plugged by a parked C [ran]** (`gunplug.py`,
  6 s): Cook's gun with a `C1`/`C2`/`C3` parked to its right (every phase,
  42 gaps), wall 400 cells further: 882 of 882 still lit in the second half
  of 6,000 steps. In the one case looked at, the `C`'s lineage becomes a
  left-mover at `−4/15` that the gun's `A`s cross, catching up with the
  gun from behind (presumably the `gun^1` escort, an `Ebar` riding on the
  gun's right; Gemini's scan, below). Consecutive gun `A`s differ by
  `(77, −20)`, not by a translation of a same-phase train, and they land
  in a leaking class.
- **Literature scan** (Gemini, `gm-20261228-215310-2d7b`; Gemini says it
  opened arXiv:0706.3348, 1609.05240, 1301.6258, Cook 2004/2009, McIntosh's
  RULE110W nodes 49–92, Martínez–McIntosh's collision atlas, Cotler et al.
  2510.08342 App. D.3, and 2026 preprints; I have not re-read them):
  `gun^n` is Cook's gun escorted by `n` `Ebar`s on its right, same speed
  `−20/77`, period 154, still only `A` right and `B` left; no other gun,
  stationary oscillator with output, or reflector is known; no finite-row
  Rule 110 computation exists anywhere. Two collision-atlas reactions it
  reports and says it re-ran: `A + F → 4B + C2` at one alignment (our
  catalog's `A + F → (B-family w4) C2` class, 1 of 6) and `A A + F → G +
  C2`; with `A + C2 → C1`, `A + C1 → F` these are cycles with no output to
  the right whose left-movers must get back through the incoming `A`s.
  McIntosh's node92 (per Gemini) has a single 1's right side settling into
  `A`s against `C3`s with period 240, which matches the eaters.
- **A halt channel into a lit single-`A` stream: emit `C2` then `D`
  [ran]** (`haltpair.py`, 38 s; `haltlong.py`). Row: ether, 30 later `A`s,
  a `C2`, a `D1` or `D2`, 3 earlier `A`s, wall 400 cells on; uniform
  spacing, every `A` phase, 4 `D` phases × 4 `C2` phases × 3 `C2`–`D` gaps.
  In the five pluggable spacing classes tried (20, 24, 28, 48, 52):
  **1,440 of 1,440 fire `eventD`**; the same rows without the `C2`: 0 of
  1,440 (the next `A` overtakes the `D`); the `C2` with no `D`: 0 of 15.
  In two leaking classes (10, 38): 0 of 1,440. At distance (150 later
  `A`s, wall 1,500 cells on, spacings 24 and 52, 8 placements each) the
  event comes at the `D`'s free-flight time (about 5 × 1,830 steps, 8 of 8
  each): the earlier `A`s die at the wall, the receding `C2` loop eats the
  later ones, and the `D` crosses about 1,800 cells of empty ether. This is
  the window lemma below satisfied by a plug instead of by the stream
  stopping.
- **Gun death leaves no `D` [ran]** (`gunkill.py`, 6 s). Cook's gun walking
  into a `C1`/`C2`/`C3` parked on its left (every phase, gaps 0–96), wall
  600 cells on: 0 of 1,029 fire, nor the gun alone (0 of 49). The defect
  picture: the gun dies, and the debris is two `E`-family left-movers and
  one `A^2` (`C2`, `C3`), or an `E` and an `F` (`C1`). So the death itself
  isn't a halt channel; it only makes the wall dark behind the gun's last
  `A`.

## Where it stands (2026-12-28)

**Window lemma [hand, from `A + D2 → D1`, `A + D1 → C2`].** A `D` born
at distance `ℓ` from `W` at time `t₀` arrives at `t₀ + 5ℓ`; an `A` that
passes the birth point at `t₀ + δ` reaches `W` at `t₀ + δ + 1.5ℓ`, so it
overtakes the `D` iff `δ < 3.5ℓ`. A `D` reaches the wall only if, for
`3.5ℓ` steps after its birth, at most one `A` (and only for a `D2`) gets
past the birth point. Every other right-mover is worse: every `D + C`,
`D + Ebar`, `D + F`, `D + E1/E2` is destructive and `D1 + E3 → Ebar D1`
is the one pass-through. By the passes lane's suffix equivalence, any
other way of making the wall's trailing run 6 still needs non-`A` material
from the left in the wall's last cells, so the lemma bounds the halt
channel whatever object carries it.

**So there are two halt channels, both now working in isolation:**

1. *Dark wall* (nothing reaches `W` before the halt): a `C1` parked by the
   wall, then 5 or 6 `A`s after the halt (receiver battery, 2,583 per
   `k`). `C2` takes 6–7, `C3` 7–8.
2. *Lit wall with a single-`A` stream of a pluggable class* (half the
   spacing classes, period 28 in the spacing): the halt emits a stationary
   `C2` and a right-moving `D` into one gap. The `C2` runs the receiver
   chain as a loop (`C2 → C1 → F → Ebar → E2 → E1 → D1 → C2`, 7 `A`s per
   turn, 42 ≡ 0 mod 14 cells of width, nothing out to the right) and recedes
   at about 0.1 cells per step; the `D` outruns everything. This answers
   my earlier hand claim that a lit layout needs a plug whose life grows
   with the run: for single-`A` streams of the right class the loop is
   such a plug, and permanent (200 `A`s, one leak).

**Supply is where every layout breaks [hand, from the sibling lanes and
the runs above].**

| layout | what lights `W` before the halt | halt channel | missing |
|---|---|---|---|
| Cook's (stationary tape, program from the right) | the program source, if it emits right | dark: parked `C1` + 5–6 `A`s; lit by single `A`s: `C2·D` | a stationary program source; the only gun known moves at `−20/77`, and no gun exists at the wall (wall lane); a left divider/shaper |
| `E`-speed (swap lane: tape at `−4/15`), trailing Cook gun | the gun's `A`s | none yet: the gun's `A`s aren't plugged by any single `C` (882 of 882 lit); killing the gun with a deposited `C` leaves no `D`; a later `D` from the tape has to cross the gun's last `B`s (`D1 + B → E1`, `D2 + B → Ebar A`) and the debris | modulator, `A`-family read/reject chemistry, `B`-to-blank converter, and a halt channel |
| Lit by the front's `A^5` stream | `A^5` objects every 32 steps | none: single `C`s make eaters (thinned output), random junk goes dark for 10⁴–5·10⁴ steps and never permanently (3–31 of 2,000 seeds dark at all) | a permanent plug for `A^5`, or a converter to a single-`A` stream of a pluggable class |

The trailing gun in `E`-speed layouts is the one free supply found here: it
lags the tape by `4/15 − 20/77 = 8/1155` cells per step forever, its `B`s
(`−1/2`) catch the tape end, and its `A`s are absorbed at `W` (they never
fire `eventD`). Its cost is a lit wall whose stream the plug can't eat:
consecutive gun `A`s differ by `(77, −20)` and come in a period-3 spacing
pattern (70, 71, 73 cells), not as translates of one train.

**Open [open], cheapest first:**

- A periodic single-`A` source, or a converter from the front's `A^5`
  stream or the gun's stream to single `A`s of a pluggable class. With
  one, channel 2 closes the halt half outright. A non-uniform periodic
  stream could still be pluggable if every 7-`A` turn lands in
  non-leaking classes; untested beyond the gun.
- A one-collision source of the `C2·D` pair. The catalog's `C1 + E1/E2 →
  C2 D2 (A)` makes exactly that pair; untested inside a stream.
- A stationary or dark-rightward program source for Cook's layout (no
  candidate in the literature, per the Gemini scan).
- The encoding itself: no finite-row Rule 110 computation exists anywhere
  (Richard 2008, Cotler et al. 2025, as reported by Gemini), so
  `Universal eventD` stays open; nothing here rules it out.
