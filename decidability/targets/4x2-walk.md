# The walk family: zigzag 6's proof, for any machine

Started 2026-12-27. The argument that decides zigzag 6
([`4x2-zigzag6.md`](4x2-zigzag6.md), Lean: `Decidability.M4N2.Docket.Zigzag6`)
uses only three facts about that machine, each a finite check. With the
first one widened to allow a finite set of tails (below), it takes 969 of
the 5,836 uncertified core machines when run over them, 333 of them with
no trail that passes ([`4x2-trail.md`](4x2-trail.md)). Prototype:
[`walkabs.py`](../docket4x2/walkabs.py), sweep
[`walksweep.py`](../docket4x2/walksweep.py), list
[`4x2-walk-pass.tsv`](../data/4x2-walk-pass.tsv). Marks: **[lean]**,
**[ran]**, **[hand]**.

## The argument [hand]

Visits go to the left (the mirror image is the same with sides exchanged).

- **V, visits end.** Let the *tails* `R` be the least set of words (trailing
  blanks dropped) that holds the blank word and every word left by a visit on
  a tail (from a left-entered state, blanks beyond the word). Each such visit
  has to halt, come back, or reach a fresh blank (everything deeper blank)
  in a state whose moves on blanks all go left, for ever (an *escape*), and
  `R` has to be finite. Also, the cell process of a visit has no cycle: at a
  cell, the state the head arrives in, the symbol, and the states sub-visits
  can come back in allow only finitely many sub-visits. Then by induction on
  `|w|`, every visit on `w u` with `u` in `R` halts, escapes, or comes back
  leaving `w' u'` with `|w'| = |w|` and `u'` in `R`. The base case is the
  finite check on `R`, and every word is `w` followed by the blank tail. For
  zigzag 6, `R` holds only the blank word: no visit reads past its word and
  comes back. For 772 of the 969 that is so. The rest have 2 to 64 tails.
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
| walk, K = 7 | 888 |
| walk, K = 11 more | 81 |
| walk, in all | 969 (552 to the left, 417 to the right) |
| of them with one tail (the blank word) | 772 |
| trail passes (Typed check 2) | 3,487 |
| trail or walk | 3,820 |

Before tails (`R` = blank only) the walk took 668, 207 beyond the trail.
Where it fails, counting the two sides of every machine: more than 64 tails
(5,195), a visit on a tail that does not end in 5,000 steps (2,688), a visit
cell process with a cycle (2,100), A at K = 7 (754), and a walk cell process
with a cycle (47). Each sweep takes seconds.

Zigzag 7 fails A at every K tried, up to 16 (see [`4x2-zigzag7.md`](4x2-zigzag7.md)):
its visits read through 0-runs of any length. Zigzags 4 and 5 fail V:
their visits read past the word and come back with ever longer tails.

## Lean [open]

`Zigzag6.lean` proves the three steps for one machine, with a kernel-checked
table of visit outcomes (60 keys, 210 outcomes once halts are dropped and
only keys the walk looks up are kept). The table machinery in it is not
specific to the machine. A family module would take the machine's table,
the cell-process checks and the glider as data.
