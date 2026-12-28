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

## Two widenings that add little [ran]

- **Translated cyclers as escapes.** A visit on a tail can also run left for
  ever as a translated cycler: at two fresh frontiers, the same state and the
  same 8 cells behind it, with the head never more than 8 cells behind the
  first in between. Seeding an escape at every prefix of such a tail takes
  the walk from 969 to 1,100, but 98 of the gained machines pass the trail
  already, so trail or walk goes from 3,820 to 3,853.
- **Runs of 0 kept by parity** ([`walkabs2.py`](../docket4x2/walkabs2.py),
  K = 8, c = 3, 5 s a machine): of the 387 machines that only A stops, it
  takes 7.

Of the 2,016 machines in neither family, the best side fails at: a visit
cell process with a cycle (628), a visit on a tail that does not end (512),
more than 64 tails (442), A (387), a walk cell process with a cycle (47).

## Lean [open]

`Zigzag6.lean` proves the three steps for one machine, with a kernel-checked
table of visit outcomes (60 keys, 210 outcomes once halts are dropped and
only keys the walk looks up are kept). The table machinery in it is not
specific to the machine. A family module would take the machine's table,
the cell-process checks and the glider as data.

## Lean progress

Started 2026-12-27 (generalizing `Zigzag6.lean` to `lean/Utmost/Walk.lean`).
Design, as planned:

- **Visits with tails.** `Visit q v`: for every tail `u` (equal up to
  trailing blanks to a word of the certificate's tail list), from `q` on
  `Tape.atL (v ++ u) R` the run escapes, halts (and the table covers the
  halt), or comes back on `Tape.atR (w' ++ u') R` in a right-entered state
  with `|w'| = |v|` and `u'` a tail (and the table covers how). Induction on
  `|v|`; the base case is a kernel simulation of each visit on each tail,
  with the tail's halts and come-backs checked against the table directly.
- **Cell processes** by induction on a rank of (state, symbol) that the
  certificate supplies and the kernel checks to fall along every sub-visit
  edge (this is the acyclicity of V and W in one check).
- **Halts are kept in the table** (escapes dropped): the glider's
  non-halting needs to know that no visit from it halts.
- **The walk bound** as a flat list of non-glider walk nodes with depths
  (each successor in the glider or of smaller depth), not a recursive `ok`,
  so the kernel evaluates each node once.
- **Mirror** through `TM.reflect` and `haltsFrom_reflect`, as in `Trail`.
