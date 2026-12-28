# Zigzag 6: `---0LB_1LC1RD_1LA1LC_1RB0RB`

Started 2026-12-27. Machine 6 of "The zigzags" in [`4x2-docket.md`](4x2-docket.md).
Probes: [`zigzag6.py`](../docket4x2/zigzag6.py),
[`zigzag6walk.py`](../docket4x2/zigzag6walk.py),
[`zigzag6abs.py`](../docket4x2/zigzag6abs.py). Marks: **[ran]**, **[hand]**,
**[lean]**, **[open]**.

`A`: 0 halts, 1 → 0LB. `B`: 0 → 1LC, 1 → 1RD. `C`: 0 → 1LA, 1 → 1LC.
`D`: 0 → 1RB, 1 → 0RB.

The claim: every run halts or becomes the glider (`B` arriving on a blank
right of everything, with `0 1 1` the three cells behind it, nearest
first). A proof in three steps, each checked by computer, and all of it in
Lean: `Decidability.M4N2.Docket.Zigzag6.decided` (section 4).

## 1. Visits to the left end, by induction on length [hand, ran]

A *visit* to the left: from the head stepping left onto a cell until it
steps right off it, or halts. It is entered in `A`, `B` or `C` and comes
back in `B` or `D`. Words nearest first, `x :: v`:

    LA(0 v) = halt
    LA(1 v): x := 0; LB(v) -> D: x := 1, back B
                           -> B: x := 1, LC(v') -> D: x := 0, back B;  -> B: back D
    LB(1 v) = back D, nothing changed
    LB(0 v): x := 1; LC(v) -> D: x := 0, back B;  -> B: back D
    LC(0 v): x := 1; LA(v) -> D: x := 0, back B;  -> B: back D
    LC(1 v):         LC(v) -> D: x := 0, back B;  -> B: back D

Checked against simulation on every word to 11 cells, all three states, no
disagreement [ran]. A visit that reaches the blank end halts: on a blank,
`A` halts, `B` writes 1 and visits in `C`, `C` writes 1 and visits in `A`.
So a visit that comes back has written only inside its word, and every
call, the nested one in `LA` included (it is on the word `LB` left, one
cell deeper), is on a word shorter than its caller's. Visits end by
induction on the length. [ran]: every visit to every word to 14 cells
ends, the longest in 75 steps.

## 2. The run is a walk to the right [hand]

A cell the head reaches for the first time from the left, in `B` or `D`:
`D` flips it and moves on in `B`; `B` on 1 moves on in `D`; `B` on 0
writes 1 and makes one visit in `C`, and coming back in `D` (the cell is 1,
written 0) or `B` (`B` on 1) it moves on. The start cell makes at most two
visits. So the run walks right through the support, halting only inside a
visit, and then on over blanks.

## 3. Over blanks: at most four cells to halt or glide [ran]

Over blanks the walk is a map on left words. `B` arrives on a blank with
left word `w`, writes 1 and visits in `C`: back in `D`, the cell becomes 0
and `B` meets the next blank with left word `0 :: w'`; back in `B`, `D`
writes 1 on the next blank and `B` meets the one after with `1 1 :: w'`.
Call that `Phi(w)`. Then `Phi(0 1 1 v) = 0 1 1 1 v` without reading `v`:
the glider, which never halts.

Iterating `Phi` from every word to 14 cells halts or reaches a `0 1 1`
prefix within 4 steps [ran]. That holds for all words, by a finite
abstraction (`zigzag6abs.py`): keep the first K cells of a word and forget
the rest, and compute the least fixpoint of the visit equations over sets
of outcomes (halt, or the exit state and the first K cells left). Because
every visit ends (section 1), each real outcome lies in that fixpoint.
From the word about which nothing is known, the abstract `Phi` graph has
no cycle outside the glider for K = 7 or 8 (13 and 14 abstract words), and
its longest path to `0 1 1` or a halt is 4 steps. For K = 4, 5, 6 it has a
cycle (`0 1 0 1 ...`), so seven cells are needed.

So the machine is decided by simulation until it halts or meets the glider.
All starts to span 12 do so [ran]: 174,240 halt within 100 steps and
22,368 reach the glider within 116.

## 4. In Lean [lean]

`lean/Decidability/M4N2/Docket/Zigzag6.lean`, 704 lines, of which the
table is 109: `theorem decided : MachineDecidedBy machine decider`. The
decider simulates until the machine halts or meets the glider
(`decideByStop machine glider settles`). `#print axioms` gives `propext`
and `Quot.sound` for both `decider` and `decided`; no `Classical.choice`.
The module elaborates in about a second, the two kernel checks included.

- **Section 1** is `visit`, a predicate proved by induction on the length
  of the word rather than a function: from `A`, `B` or `C` on
  `Tape.atL w R` the run halts, or reaches `Tape.atR w' R` in `B` or `D`
  with `|w'| = |w|`. The same induction proves that the table covers the
  outcome, so sections 1 and 3 share one induction. `visit_nil` is the
  blank end; `visitA1` is the nested call.
- **Section 3** is the table (`table`, emitted by
  [`zigzag6lean.py`](../docket4x2/zigzag6lean.py)): the abstraction of
  `zigzag6abs.py` for K = 7 with halting outcomes dropped, since a halt
  needs no covering, and restricted to the 60 keys (210 outcomes) that
  four `Phi` steps from the empty prefix look up. The full fixpoint without
  halts has 740 outcomes over 765 keys. `table_check` (kernel) says each
  key's outcomes contain what the equations compute from the keys they
  look up, and that those keys are present; `table_ok` (kernel) is the
  four-step bound `ok table 4 []`; `phi_sound` turns them into "over
  blanks every run halts or meets the glider".
- **Section 2** is `arrive`, by induction on the cells right of a head that
  has just stepped right in `B` or `D`. Only the empty right half needs the
  blank phase, since an arrival on a cell moves on after at most one visit.
  Starts in `A` and `C` are one visit from an arrival (`settles`). The
  two-sided closed set needed no form of `reaches_of_blank_right`.
- **The glider** (`glider`, `closed_not_halts`): seven steps from `B` on a
  blank with `0 1 1` behind it and blanks ahead to the same with `0 1 1 1`
  (`glider_return`), so no run from it halts.

Against `Utmost.run` (the harness of `DeciderTest.lean`, copied): on every
tape of exactly 8 cells with the head on each cell, from every state,
8,192 configurations, 7,502 halting within 2,000 steps and within 20,000
(longest 57), no disagreement; on 6 cells 1,536 and 1,435, none.

The abstraction in section 3 is general: it is Typed's idea with sets of
outcomes instead of one, and a prefix instead of a type, sound wherever
visits are known to end. It may take other machines whose visits cannot
grow the word. In the Lean module the table machinery (`get`, `has`,
`keyOK`, `check`, `Pre`, `table_at`) is not about this machine; the
visit equations (`stepAt`, `refsAt`), their real counterparts (`visit`,
`visitA1`), the walk and the glider are. Moving the first group to
`Utmost/` would make the next such machine a matter of its equations.

## Lean progress

Done 2026-12-27, in the order planned: the table and its two kernel checks
(both under a second), the visit induction, the glider, `phi_sound`, the
walk, `settles`. No dead ends. One wrong turn worth recording: the blank
phase's visit is on `Tape.atL w [I]` (the 1 that `B` wrote is on its
right), not on `Tape.atL w []`.
