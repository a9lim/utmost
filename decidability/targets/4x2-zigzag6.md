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
first). A proof in three steps, each checked by computer, none in Lean yet.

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

## 4. For Lean [open]

- A decider: simulate until halt or the glider configuration.
- Section 1 as a function on words with `termination_by` the length, and a
  lemma that it computes the machine's visit (as `Zigzag1.lean` does by
  hand).
- Section 3 as a checked table: the abstract fixpoint for K = 7, about
  1,200 outcomes, verified by `decide`, with a soundness lemma (each real
  outcome lies in the table), then the four-step bound.
- Section 2 joining them, in the manner of `reaches_of_blank_right` but
  for the walk.

The abstraction in section 3 is general: it is Typed's idea with sets of
outcomes instead of one, and a prefix instead of a type, sound wherever
visits are known to end. It may take other machines whose visits cannot
grow the word.
