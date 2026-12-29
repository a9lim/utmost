# Rule 110 from finite configurations: halting, the machine, and Lean

Started 2026-12-28. Lane: turn a Rule 110 construction on a 0 background
into a standard UTM claim. Three parts: (1) which universal system with a
halting condition suits Cook's machinery, what Rule 110 event its halt
becomes, and how a Turing machine sweeping the configuration detects it,
with a table and its entry count; (2) a kernel-checked proof that `R110F`
(or the halting version) runs Rule 110 exactly on finite configurations;
(3) a Lean interface "Rule 110 is universal from finite configurations with
halting event E" that, with (2), yields a `StandardUTMWitness`.

Sibling lanes (read, not edited): Cook's spec
(`agent-a67b798d89ce383d2/universality/rule110-cook.md`), the left front
(`agent-a30c59d9948882894/universality/rule110-left.md`), the right wall
(`agent-aba788f6357f57511/universality/rule110-wall.md`).

Scripts: [`scripts/rule110/halt/`](scripts/rule110/halt/).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

- Read AGENTS.md, `no-shuttle.md`, `Utmost/Universality.lean`,
  `Simulation.lean`, `Sweep.lean`, `TM.lean`, `Halting.lean`,
  `scripts/noshuttle/r110fin.py`.
- `R110F` read directly from `r110fin.py` **[hand]**: one rightward pass in
  `A B C` writes new `x_{i-1}` into the cell that held old `x_i` (output
  shifted right one cell), so tape cell `j` holds `x^t_{j-t}` after `t`
  rounds. In CA coordinates the tape's left end moves left at speed 1 (the
  CA's left edge, which is why the left blank costs one entry) and the right
  end stays put (the wall). The pass state at a blank is `A` iff the cell
  just left of the blank holds CA 0 (symbol `1`); the wall makes the
  rightmost cell CA 1 for ever, so `(A, _)` is never read at the right end.
- Cook 2009 §1 **[read]**: halting is "the bit sequence `01101001101000`
  will eventually be produced iff the Turing machine halts" (or the time
  word `110101010111111` at one cell), the first-time words of the collision
  in which an ossifier's `A4`s hit tape data and make an `F` (Fig. 12z). The
  tag system's halting symbols have empty productions, so appending stops.
  `F` has period `(36, -4)` (Cook 2004 Fig. 5): it moves **left** at `1/9`,
  into the ossifier stream, away from the wall. Cook 2004 §2.3 says the same
  event "can lead to a new kind of glider being produced". So Cook's halting
  event is in the middle of the configuration, left-moving, and a 14-cell
  word: a sweep that recognizes it costs about 14 states. **[read]**
- Ether facts (`scripts/rule110/halt/ether.py`, instant) **[ran]**: the 7
  rows of ether; longest 0-run 3, longest 1-run 5; all 8 words of length 3,
  13 of 16 of length 4, and exactly 14 of each length from 5 on.
- The wall against ether (`wall.py`, `wall2.py`, seconds) **[ran]**: all 14
  ether cuts settle to **one** wall type, period 7, whose 6-cell suffixes
  (ending at the wall cell) are `000111 001101 010011 011111 110001 110111
  111101`. Its 3-suffixes are all four of `001 011 101 111`; its 4-suffixes
  are `0001 0011 0111 1101 1111` (absent: `0101 1001 1011`). The left edge's
  `A` gliders reach it around `t = 465` (strip of 280), and the wall
  survives with the same 7 suffixes afterwards; the arrival's only new
  6-suffix (12 of 14 cuts) is `011101`, whose 4- and 5-suffixes are normal.
- Longest runs in the places a whole-sweep detector would cross (`runs.py`,
  seconds) **[ran]**: the left front on zeros has 0-runs of 14 and 1-runs
  of 16 within 64 cells of the leftmost 1 (6 and 8 within 32); against
  ether the same; the 40 cells at the wall reach a 0-run of 7 and a 1-run of
  9 while gliders arrive. **So a detector that counts a run anywhere in the
  sweep fires on the left front: [dead].** (Splitting `A` into "two zeros"
  and "three zeros" would detect `0000` at `(6, 3)`; the front makes `0000`
  all the time.)
- Facts about the wall that bound every wall detector **[hand]**: `x_b = 1`
  for ever; `x_{b-1}` becomes 0 at `t+1` iff `x_{b-2} x_{b-1} = 1 1` at `t`;
  a 0 at `b-1` is followed by a 1, and `x_{b-1} = 1` holds at most two steps
  running (if `x_{b-2} = 0` with `x_{b-1} = 1`, then `x_{b-2} = 1` next, and
  then `1 1 1` sends `x_{b-1}` to 0). So `111` is a suffix at least every
  third step at any wall, and `011` is avoided only by a wall whose `x_{b-1}`
  is `(10)^ω`. The pass reaches the right blank in `B` (`x_{b-1} = 0`) or
  `C` (`x_{b-1} = 1`), never `A`: in `R110F` the free entry `(A, _)` is
  unreachable at the right end for ever, and the machine writes no internal
  blank, so it is unreachable everywhere.
- **Every wall shows the ether wall's short suffixes** (`suffix.py`,
  `classes.py`, under a second) **[ran, exhaustive]**. Of the 4-cell
  suffixes ending at a wall, `0101` never occurs after `t = 0`; of the rest,
  the ether wall misses only `1001` (made only from `01111`) and `1011`
  (made from `11001`, itself made only from `x01111`). Backward from
  `01111`: `01111 <- 111011 <- 011001 <- x01111`, because `00101` and
  `01001` have no preimage at a wall. Checked over every 8-cell context
  (the 5-suffix at `t = 3` depends on exactly those): every one that shows
  `01111` at `t = 3` showed it at `t = 0`. So the class `P3` of walls
  showing `01111` (where `x_{b-1}` runs `(011)^ω`) can be left but never
  entered after `t = 2`, and **every other wall, from `t = 3` on, shows only
  the 4-suffixes `0001 0011 0111 1101 1111`: exactly the ether wall's.**
  Random seeds: 0 entries into `P3` in 300 × 3000 steps; seeds started in
  `P3` leave it within 24 steps.
- Consequence **[hand]**: a halting detector that reads at most 4 cells at
  the wall, in the old row (the pass) or the new one (the return), cannot
  tell any wall from the ether wall, whatever has hit it. At depth 5 the
  non-`P3` walls add exactly `00001` and `00011` to the ether wall's seven
  5-suffixes, both made from `111111` (six 1s at the wall). Recognizing one
  of them costs four extra states in every layout I found (count zeros
  `A1..A4` plus a `B` that remembers them, or a return chain `E1..E4`
  whose first state is a pure skip because new `x_{b-1} = 1` after `B`):
  `(8, 3)`, no open cell. With one or two extra states, the classes a
  chain or split can isolate (`111`/`011`; `{0001,1001}`, `{0101,1101}`,
  `{0011,1011}`, `{0111}`, `{1111}`; `001`) all contain normal suffixes.
  **[dead]**: a 3-symbol `R110F` plus a wall detector that reads one row
  cannot land on `(5, 3)`, `(6, 3)` or `(7, 3)` unless the normal wall is
  in `P3`. (I first guessed that `P3` forces one periodic background to its
  left; `p3.py` says no, see below.)
- `(4, 3)` **[hand, dead]**: `(A, _)` is read iff the region's last cell is
  CA 0, and that cell's value never changes (`F(·,1,0) = 1`;
  `F(·,0,0) = 0`), so the free entry is read every round or never.
- `P3` walls are plentiful (`p3.py`, a second) **[ran]**: the `L`-cell
  contexts that keep a wall in `P3` for as long as `L` cells decide
  (`t <= L - 5`) number 4 at `L = 8` and 6144 at `L = 24`, about
  `2^(0.66 L)`. A spatially periodic one is `(001111011)^∞` (`p3bg.py`),
  a period-3 background (each step shifts it 6 cells) whose 18 rotations,
  cut at a 1, hold a `P3` wall for 240 steps; no other period up to 12
  does. Against ether it does not last (`bg9.py`, `bg9b.py`): with a
  3080-cell ether strip (so the left front's `A`s arrive after about 4500
  steps) and 270 cells of the background, every phase pair that starts in
  `P3` leaves it at steps 615–632, so the ether/background interface eats
  the background at about 0.44 cells per step. A permanent `P3` wall needs
  a structure next to it that is stable, which is a question for the wall
  lane. **[open]**
- **`P3` is left for good, and `101` says so** **[ran + hand]**. In `P3`
  the 3-suffixes are only `111 001 011` (the cycle `01111 -> 11001 ->
  11011`), never `101`. Outside `P3` (two steps after leaving it) every
  `x_{b-1} = 0` comes as `0001` or `1101`, `x_{b-1} = 0` at least every
  third step, and `0001` turns into `1101` exactly three steps later in all
  256 contexts (`p3bg.py` (a)). So the 3-suffix `101` appears within 8 steps
  of leaving `P3` (5 at most in 200 random exits), never inside it, and at
  `t >= 3` a `101` means the wall is outside `P3` for ever. **The halting
  event `E` = "the configuration ends `1 0 1`" is the wall leaving `P3`,
  up to a bounded delay.**

## Halting design (summary so far)

The machine side, measured: a Rule 110 sweep can only afford to look at
the wall, since nothing reaches the left front and the left front makes
every short word. At the wall, every wall outside `P3` looks like the
ether wall to depth 4, whatever hits it, so the cheapest detectors are:

| wall in normal operation | event detected | table | entries |
|---|---|---|---|
| ether class (any wall not in `P3`) | a 5-suffix `00001`/`00011` (six 1s at the wall a step earlier) | `R110F` + 4 return states | `(8, 3)`, 18: no open cell |
| `P3` | the wall shows `101` (it left `P3`) | `R110H6` | `(6, 3)`, 14 |
| `P3` | the wall showed `101` a round ago | `R110H4` | `(4, 4)`, 14 |

    R110H6 = ---1RA2RB_2LE2RA2RC_2LD2RA1RC_0RA1LD2LD_------2LF_---1LD---
    R110H4 = ---1RA2RB---_3LD2RA2RC2RC_2LD2RA1RC1RA_0RA1LD2LD---

Here `---` with a used halt is `(F, 2)` in `R110H6` and `(A, _)` in
`R110H4`; the other `---` are never read (for words of length at least 3
ending in 1). Counts: `R110H6` has 13 moves and one halt (the `R110F` core
of 11, `(E, 2)` and `(F, 1)`); `R110H4` has 13 moves and one halt (`(B, 3)`
and `(C, 3)` added). `R110H6`: at the right blank in `B` (`x_{b-1} = 0`)
the return goes through `E`, which skips new `x_{b-1}` (always 1 after
`B`), and `F`, which reads new `x_{b-2}`; since `F(a, b, 0) = b` that is
old `x_{b-2}`, so `F` halts exactly when the old word ended `1 0 1`.
`R110H4`: a round that ends in `B` writes the new wall as `3` (CA 1,
marked); next round, `(C, 3)` means the marked wall is reached with
`x_{b-2} x_{b-1} = 1 1`, which given the mark is again "the previous word
ended `1 0 1`", and it sends the pass to `A`, whose blank entry halts.
Both are exact against Rule 110 and halt in the predicted round on 300
words × 60 rounds (`bench.py`) **[ran]**.

What this asks of the construction, then: a Rule 110 configuration that
keeps its wall in `P3` for as long as the simulated machine runs and
knocks it out of `P3` when it halts. Equivalently (by the facts above):
`M` halts iff some later configuration ends `1 0 1`. Cook's own halting
event (an `F` moving left from the tape's left end) is not that; a
halting signal has to cross the table stream to the wall, and Cook's
leaders absorb the right-moving acceptors and rejectors by design, so the
channel would be new. **[open]**
