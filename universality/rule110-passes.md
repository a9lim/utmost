# Rule 110 detectors on other passes, for the 15- and 16-entry cells

Started 2026-12-28. Lane: `eventD` (a `D` glider reaching the ether's
period-7 wall, `R110D63`'s event) at `(4, 4)`, `(3, 5)`, `(5, 3)`, through a
pass other than `R110F`'s one-sweep, read-at-the-right-end architecture, or a
detector outside it. Background: [`rule110-engine.md`](rule110-engine.md)
§2–4 (the search that came up empty at 15 and 16 entries with `R110F`'s
pass), [`4x4-design.md`](4x4-design.md) §4 (`R110T35`'s folded return).
Sibling lanes: detectors (`rule110-detectors.md`, `(4, 4)` with the extra
symbol a `1` cell under `R110F`'s pass), eventD (`rule110-eventd.md`).

Scripts: [`scripts/rule110/passes/`](scripts/rule110/passes/).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Summary (end of lane)

No cell moves: nothing I could build or find reads a `D` at the wall in 15
or 16 entries, and each route the brief named fails for a reason that can
be counted.

1. **The event is a pure suffix (§ log, [hand + ran]).** At a `W` wall,
   "a row ends `1^6`" ⟺ "the next ends `00001`" ⟺ "the one after ends
   `00011`" (exact, by hand and over every row of up to 16 cells), and
   `00011` implies `eventD`. On every `D` the engine lane's batteries
   deliver (257 rows) the first `eventD` is the first `00011` and comes
   two steps after the first `111111`; `A` trains of 1–8 never make a wall
   run over 5 in 2,000 steps. So the quiet condition is "the wall's
   trailing run stays at most 5" and the halt is "it reaches 6", which is
   also the cleanest target for the eventD lane.
2. **Other passes cost more (§1.1, §1.2, [ran + hand]).** Minimal sweep
   transducers: left to right 3 states (`R110F`), right to left 4, two
   steps a sweep 7 or 12. The three-state fold is unique (`R110T35`), and
   its four free entries can't count three or four equal cells, which
   every form of the event needs. A pass that reads the wall first is the
   4-state one: 14 of `(5, 3)`'s 15 entries for the simulation alone.
   Nothing reaches the left end. A non-computing sweep needs a rightward
   non-pass state: `(4, 4)` and `(3, 5)` have none spare, and `(5, 3)`'s one
   spare state is then a one-state automaton, which reads nothing.
3. **Marks (§1.3, [ran]).** `(4, 4)` with the fourth symbol a persistent
   mark (the pass reads it mid-row, outside `detsearch`'s architecture):
   `decor.py` 3,456 tables, `decor2.py` 103,680 with routing at the wall,
   `decor0.py` 288 with a `0`-cell mark; none halts on a `D` without
   halting on an `A`. Marks move left one cell a step and never come back,
   so the turn sees one bit, and a shallow multi-round detector needs three
   states of memory on the wall's 3-suffixes, four on the classes the pass
   sees there **[hand]**.
4. **Other events (§1.4).** One-round events of depth up to 4 fire on every
   row (engine lane); the hit's shallowest one-round forms are the depth-5
   and depth-6 suffixes of item 1; shallower events are multi-round and
   need the memory of item 3.

Open: `(4, 4)` under `R110F`'s pass with the extra symbol a `1` cell is the
detectors lane's search, the one case of the architecture not yet run in
full. `(5, 3)` with return-phase value flips allowed (pruned by `detsearch`)
is searched in full: 0 candidates. With a reader allowed to hand back to a
pass state mid-row the search didn't finish (4 minutes on 4 threads, about
1G nodes, every thread still on the first quiet row, 0 candidates so far);
by hand, a pass state that meets a cell symbol computes on it, so the
handback has to land where recomputing changes nothing, and I found no
such place near the wall.

## Log (appended as work proceeds)

- **`eventD` at a `W` wall is a pure suffix event, three ways [hand + ran].**
  Write `E6` for "the row ends `1^6`", `E5` for "ends `0 0 0 0 1`", `E3` for
  "ends `0 0 0 1 1`". By hand from `F(l, 1, 1) = ¬l`, `F(l, c, 0) = c` and
  `F(l, 0, 1) = 1`: a row ending `1^6` is followed by one ending `0^4 1` and
  then one ending `0^3 1 1`, and each of these has only that predecessor
  shape, so `E6(x) ⟺ E5(next x) ⟺ E3(next² x)`; and `E3 ⟹ eventD` (the
  run ending `next x` is `1 1 1` with `0 0` in front). `e3e6.py`
  (exhaustive, every row of up to 16 cells ending in `1`): `E6(x) ⟺
  E3(next² x)` with no exception; `E3 ⟹ eventD` with no exception;
  `eventD` without `E3` on 2,069 rows (runs longer than 3 in front of the
  `00`). `qseq.py` (the engine's hit placements, 84 ether cells, every
  phase, gaps 0–13, 600 steps): on all 225 `D` rows that fire `eventD`,
  the first `eventD` is the first `E3`, and the first `E6` is exactly 2
  steps earlier; none of the 42 `A` rows fires any of them. So "a `D`
  reached the `W` wall" is, for a detector, "the row ends in six `1`s",
  or "ends `00001`", or "ends `00011`" (depth 6, 5, 5), and `A`s never make
  a run longer than five there. A machine halting on any of the three
  needs its own `R110.Universal E` (not implied by `Universal eventD` in
  Lean), but the physical construction the eventD lane is after gives all
  of them at once if its `D` arrives at a `W` wall in one of these
  placements.
- **Persistent marks at `(4, 4)` [ran + hand].** `decor.py`: the fourth
  symbol `M` a 1 cell that the pass reads mid-row and carries on over
  (outside `detsearch`'s architecture, which lets a pass state onto a cell
  symbol only at the left end). Then the tape is Rule 110 with a 1-bit
  decoration on some 1 cells: the pass reading cell `p` in class `q` writes
  cell `p - 1`'s mark from `(q, x_p, m_p)`, so a mark moves left one cell a
  step along a diagonal of 1s, and marks never meet. Every table of the
  family (value-1 pass writes `2` or `M`; `AM`, `BM` pass on writing `2` or
  `M`, or halt; `CM` pass or halt; the new wall `2` or `M` after a `B` or `C`
  pass; `DM` keep, erase or halt): 3,456 tables, 16 entries with `A_` to
  spare. 856 survive 40 quiet rows (`detsearch.make_quiet`, 150 rounds);
  none of them halts on any of 75 `D` hits or any `A` hit. Sanity check:
  the member that is `R110H4` (mark after a `B` pass, halt on `M` in `C`)
  halts on all 40 quiet rows, as `ends101` says it must. **[dead]** for
  this family.
- **Wall routing on top [ran].** `decor2.py`: the same family, with each
  mark entry also allowed to send the pass to any end state when the mark
  is the wall (so `A_` becomes a third turn), each turn writing `2` or `M`;
  a routed entry read mid-row breaks the simulation and rejects the table.
  103,680 tables (walk home keeping marks or halting on one; erasing them
  is `detsearch`'s space), 3,585 survive the quiet rows, **0** halt on a
  `D` without halting on an `A` (on a 1-in-7 sample, every quiet survivor
  halts on no hit at all). The reason, by hand: marks move left one cell a
  step and never come back to the wall, so the only thing that reaches the
  turn is the wall's own mark, one bit; a one-bit memory over the wall's
  classes can't count the `s` blocks between two `l` blocks (next item).
- **`E6` on the longer batteries [ran].** `e6check.py`, 1,400 ether cells
  on the left (as `d63grid`): A trains of 1–8 (every phase, spacings 0, 3,
  7, 13), 96 rows, 2,000 steps: no row ever has a run of six `1`s at the
  wall (the longest is 5, which `W` itself has once a period, in the first
  row of its `l` block), and none fires `eventD`. A `D1` or `D2` behind 1–4
  A's: all 32 fire, and in every one the first `eventD` is the first `E3`
  and comes exactly 2 steps after the first `E6`. 60 quiet rows (120
  steps): none. So the quiet invariant the eventD lane needs can be stated
  as "the wall's trailing run of `1`s stays at most 5", and the halt as
  "it reaches 6".
- **Sweep transducers [ran].** `mealy.py`, minimal Mealy machines (least
  delay, partition refinement): Rule 110 left to right **3** states
  (`R110F`'s `A B C`), right to left **4**, two steps per sweep (`F²`) left
  to right **7**, right to left **12**. So every other pass costs at least
  a state and two entries more than `R110F`'s before any detection.

## 1. The routes, priced

The budget. `R110F`'s simulation is 11 entries in both of its shapes
(pass 6, walk home 2, left turn 1, right turns 2; in `R110T35` the walk
home is `A` on the two `b` symbols). That leaves 4 at `(5, 3)` and
`(3, 5)` and 5 at `(4, 4)`. The cheapest known detection, `R110D63`'s, is
7 (two reader states and the padded turn), and `R110D36`'s is also 7. Every
hit shows at depth 5 in one round at the least (engine lane §2), so a
15- or 16-entry detector has to read depth 5 with 4 or 5 entries, or carry
memory across rounds.

### 1.1 A different fold, or a pass that reads at the left end [hand + ran]

- **The fold is unique at three states.** With three states every state
  is a pass state, so the cells the pass writes have to be symbols the pass
  doesn't read (else the walk home would be a pass), which takes two more
  symbols, one per value, and the walk home is a pass state on them. It is
  `A`: the walker reaches a blank at the left end, and `B_`, `C_` are
  already the right turns (they move left; a left turn moves right). So
  `R110T35`'s layout is the only one, and `detsearch` ran all of it at
  `(3, 5)` (0 candidates).
- **Its four free entries can't read the event, by hand.** The reader is
  entered from `C_` only (`E3`, `E6` and the l-block end are `C`-ended
  rounds) and reads the new row from `new_{n-2}` leftward. For `E3` it has
  to halt on `1 1 0 0`: if `P` is the entry state and `Q` the other, the
  halting read is `Q` on `b0` (it can't be `P`, which reads `new_{n-2} = 0`
  on every row ending `111`), so the third read is `P` on `b0` going to `Q`,
  and then a row ending `1111` (the first row of `W`'s own `l` block) reads
  `0, 0` and halts. `E6` (`0 0 0 0` after a `C` pass) and `E5` (`1 0 0 0`
  after a `B` pass) fail the same way: a two-state reader without a loop
  can't count three or four equal symbols. With a loop it reads a regular
  pattern of unbounded depth, which `detsearch` covered.
- **Leaving a cell in `b` form for the next pass** (a mark that survives the
  round): the next pass reads it with an entry that the reader also uses
  moving left, so the two jobs conflict, and the only harmless reading is
  the pass's own, which carries no information. **[dead]**
- **A pass that reads at the left end.** Nothing about the wall reaches the
  left end: the walk home is one state (or `A` in the fold), and the left
  front's depths depend only on shallower depths. Carrying a bit home
  needs a second walker, and the bit then has to come back to the wall in
  the next pass's state, which `R110F`'s pass can't hold. **[dead]**
- **A pass that starts at the wall** (the row stored mirrored, or a sweep
  right to left) is the 4-state transducer. At `(5, 3)`: pass 8, walk to
  the wall 3, the left end 3 (new `x_0` and `x_{-1}` both have to be
  written), 14 of 15, and the free entry (`(0,0)` on a blank) is never
  read; its states reuse `(0,0)` in the interior, so it doesn't know the
  depth either. At `(4, 4)` it needs a fifth state. **[dead]**

### 1.2 Two sweeps a round [hand + ran]

- Computing on the way back costs the 4-state right-to-left transducer, so
  a zig-zag is 7 states; two steps per sweep is 7 pass states. **[dead]**
- Computing every other round needs a sweep over cell symbols that doesn't
  compute, so a non-pass state moving right; with one such state it is a
  one-state automaton and reads nothing, and at `(4, 4)` there is no state
  for it at all. `R110F`'s pass states compute on every cell symbol they
  meet. **[dead]**

### 1.3 Reading on the walk home, or leaving marks [ran + hand]

- The walk home is one state over arbitrary rows, so it reads nothing by
  itself; a pass state can walk left only over a symbol the pass doesn't
  read, which at `(4, 4)` is the one extra symbol, and a pass state that
  meets a cell symbol moves right and computes.
- Marks that the pass writes mid-row are local (a function of the cell and
  its two left neighbours), and every word of length up to 7 occurs in
  every row's front region, so a mark read mid-row is not a wall event.
- Marks that persist are `decor.py` / `decor2.py` above: they move left one
  cell a step and never return to the wall, so the turn sees only the wall's
  own mark, one bit. **[dead]**
- The wall's mark as memory: at `(4, 4)` it is one bit per round (the pad
  is the same bit: a padded round always ends in `A`). How much memory a
  shallow multi-round detector needs: on the wall's 3-suffix letters
  (`111, 101, 001, 011`) the hit's first block-level change is `l s l`
  where `W` has `l s s l` and an A gives `l s s s l`; recognising it is
  counting the `s` blocks between two `l`s as 0, 1 or "2 or more", three
  states. On the classes the pass sees at the wall for free (`C, A, A, B`:
  `101` and `001` merge) it is `B (C A)^2 B` against `B (C A)^j B`, `j >= 3`,
  and a counter whose value after two steps never recurs needs four states
  (the orbit `s0, s1, s2` must be a tail off its cycle). Even "two `l`
  blocks in a row" needs three. **[hand]** One bit is short in every case,
  which is `decor2`'s result from the other side.

### 1.4 Other events [hand + ran]

- One-round events of depth up to 4 fire on every row (engine lane §2).
- `eventD` = `E6` = `E5` = `E3` above: depth 6, 5, 5, no shallower
  formulation of the same hit. A shallower event would have to be a
  different hit, and every glider's one-round signature is depth 5 or more;
  the only shallow events are multi-round ones, which need the memory of
  1.3.
- **A `0`-cell mark [ran, rough model].** `decor0.py`: the fourth symbol a
  persistent `0` cell. The new wall is a `1` cell, so marks are made only
  mid-row by local rules (`A` reading `0`, `C` reading `1`) or as an `X` pad
  past the wall, which the next pass turns into the new wall. 288 tables,
  103 quiet survivors, none halts on a `D`. **[dead]**
- **`(5, 3)` with `detsearch`'s prunings relaxed [ran].** `detrelax.rs` is
  `detsearch.rs` with two prunings optional: `RELAX1` lets a free entry put
  a pass state on a cell symbol mid-row (the decode is then checked only at
  the left end), `RELAX2` lets return-phase writes change a cell's value
  (temporary flips, restored or not, caught by the decode). The engine's
  battery (`detdump.py`, 59 quiet rows, 87 hits), vals `001`, 4 threads.
  Unrelaxed it reproduces the engine lane's run exactly (27,324,430 nodes,
  2,461 surviving machines, 0 candidates, 34 s). `RELAX2`: **804.7M nodes,
  3,528 surviving machines, 0 candidates** (88 s, finished), so flips don't
  give `(5, 3)` a detector.
  `RELAX1` (pass states allowed mid-row): stopped at the 4-minute cap,
  about 1G nodes, 0 candidates, every thread still branching on the first
  quiet row, so the handback freedom makes the tree far larger without the
  decode check to cut it. **[open]**, not finished; reasons above for not
  expecting anything.
