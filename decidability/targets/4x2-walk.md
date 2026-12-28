# The walk family: zigzag 6's proof, for any machine

Started 2026-12-27. The argument that decides zigzag 6
([`4x2-zigzag6.md`](4x2-zigzag6.md), Lean: `Decidability.M4N2.Docket.Zigzag6`)
uses only three facts about that machine, each a finite check. Run over the
5,836 uncertified core machines it takes 668, 207 of them with no trail
that passes ([`4x2-trail.md`](4x2-trail.md)). Prototype:
[`walkabs.py`](../docket4x2/walkabs.py), sweep
[`walksweep.py`](../docket4x2/walksweep.py), list
[`4x2-walk-pass.tsv`](../data/4x2-walk-pass.tsv). Marks: **[lean]**,
**[ran]**, **[hand]**.

## The argument [hand]

Visits go to the left (the mirror image is the same with sides exchanged).

- **V, visits end.** A visit on an all-blank half-tape halts, or it reaches a
  fresh blank (everything deeper blank) in a state whose moves on blanks all
  go left, for ever (an *escape*). And the cell process of a visit has no
  cycle: at a cell, the state the head arrives in, the symbol, and the states
  sub-visits can come back in allow only finitely many sub-visits. Then by
  induction on the length of the word below the head, every visit halts,
  escapes, or comes back without having read past its word.
- **W, the run walks right.** The cell process of a cell reached from the left
  has no cycle either. So every run halts, escapes in a visit, or its head
  reaches the blank part to the right of everything.
- **A, over blanks.** There the run is a map on (arrival state, left word).
  Abstract a left word by its first K cells (rest unknown). The visit
  outcomes are the least fixpoint of the cell process over that finite
  domain, with an escape added for a visit on a blank tail. That is sound
  because every real visit ends, so it has a finite derivation. The glider
  `G` is the greatest set of abstract arrivals closed under the map with no
  halt or escape below it. Every path from the unknown word that avoids `G`
  is finite.

Then every run halts, escapes, or arrives on a blank right of everything
with its left word in `G`. None of the last two halts. The decider
simulates until one of the three. Zigzag 6 has K = 7, a glider whose
prefixes all start `0 1 1`, and at most 6 steps to it.

## What it takes [ran]

| | machines |
|---|---|
| uncertified core | 5,836 |
| walk, K = 7 | 599 |
| walk, K = 9 more | 40 |
| walk, K = 11 more | 29 |
| walk, in all | 668 (402 to the left, 266 to the right) |
| trail passes (Typed check 2) | 3,487 |
| both | 461 |
| trail or walk | 3,694 |

Of the 1,060 with neither a trail table nor a walk, 808 fail V on both sides
(a visit on blanks comes back, or a cell process has a cycle) and 246 fail A
on one side at K = 7 (of the 566 machines that fail A, K = 9 takes 40 and
K = 11 takes 69 in all). Each sweep takes seconds.

Zigzag 7 fails A at every K tried, up to 16 (see [`4x2-zigzag7.md`](4x2-zigzag7.md)):
its visits read through 0-runs of any length. Zigzags 4 and 5 fail V,
because their visits read past the word and come back.

## Lean [open]

`Zigzag6.lean` proves the three steps for one machine, with a kernel-checked
table of visit outcomes (60 keys, 210 outcomes once halts are dropped and
only keys the walk looks up are kept). The table machinery in it is not
specific to the machine. A family module would take the machine's table,
the cell-process checks and the glider as data.
