# The walk family: zigzag 6's proof, for any machine

Started 2026-12-27. The argument that decides zigzag 6
([`4x2-zigzag6.md`](4x2-zigzag6.md), Lean: `Decidability.M4N2.Docket.Zigzag6`)
uses only three facts about that machine, each a finite check. With the
first one widened to allow a finite set of tails (below), it takes 969 of
the 5,836 uncertified core machines when run over them, 333 of them with
no trail that passes ([`4x2-trail.md`](4x2-trail.md)). All 969 are
decided in Lean, with certificates checked in the kernel (below). Prototype:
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

## Lean [lean]

`lean/Utmost/Walk.lean` is the family. `Walk.decided` says that a machine
whose certificate passes `Walk.check` is decided by `Walk.decide`, which
simulates until the run halts, escapes, or meets the glider; the decider and
the theorem rest on `propext` and `Quot.sound`. Certificates come from
[`walkcert.py`](../docket4x2/walkcert.py), which recomputes what
`walkabs.py` checks. A `Walk.Cert` holds the side (`mirror`, through
`TM.reflect`), K, the escape states, the
tails with the fuel to simulate visits on them, the table of visit outcomes
(halts kept and escapes dropped, only the keys the walk and the cell
processes from the empty prefix look up, closed under the table's own
lookups), the glider, and the other walk nodes with
their depths. Keys, glider, nodes and each key's outcomes sit in search
trees numbered by `Walk.code`; lookups that go astray find nothing, so the
trees' order is never proved.

- **V.** `tailOK` simulates every visit on every tail (`bsim`) and checks
  that it halts, escapes or leaves a tail, and that the table covers it.
  `procOK` asks that the cell process from every (state, symbol), read
  through the table from the empty prefix (`refs`), end within the fuel
  `m * n + 1`: a sub-visit comes back only as the table holds, so this is
  the acyclicity of both cell processes in one check. Until 2026-12-27 it
  was a rank on (state, symbol) falling along a return in *every*
  right-entered state; reading the returns through the table adds 350
  machines ([`4x2-remaining.md`](4x2-remaining.md)). `tableOK` closes each
  key under the abstract cell process `proc`. `visit` is the induction on
  `|w|` for visits on `w u`, carrying `u ∈ R`, with the tails as the base
  case; `cell_lands` is the step, by induction on the fuel of a `refs` that
  succeeds at a prefix of the word below.
- **W.** `arrive`: by induction on the cells right of the head, each one
  visited by `cell_lands` at any word (any word is itself followed by the
  blank tail).
- **A.** `gliderOK` (the step keeps the glider inside it and never halts),
  `nodesOK` (depths fall outside the glider), `startOK` (every
  right-entered state starts at a node). The glider never halts by
  induction on the halting time; an escape never halts by an invariant.

Checked in the kernel:

- `Decidability.WalkSamples` (default build, 4.8 s): zigzag 6 itself, and
  four new machines: 28 tails with an empty glider, mirrored with escapes,
  mirrored with K = 11, and mirrored with 56 tails. Against a plain run on
  every tape of up to 6 cells from every state (3,000 steps), the five
  deciders disagree nowhere. Since the later widenings
  ([`4x2-remaining.md`](4x2-remaining.md)) also `m5`, `m6` (cell processes
  read through the table) and `m7` (translated cyclers as escapes).
- `lake build WalkBatch` (not a default target): all **969** machines of
  [`4x2-walk-pass.tsv`](../data/4x2-walk-pass.tsv), emitted by
  `python3 decidability/docket4x2/walkcert.py --emit decidability/data/4x2-walk-pass.tsv lean`
  as 20 modules of 50 under `lean/Generated/Walk/` (gitignored). 38 jobs,
  40 to 55 s wall and 7 to 9 CPU-minutes on an M5 Max, at most 3.7 GB per
  process. With the 466 of
  [`4x2-walkref-pass.tsv`](../data/4x2-walkref-pass.tsv) after them
  (`--emit` with both lists, comma-separated): **1,435** machines, 29 parts,
  82 s wall, 13.8 CPU-minutes.

`Zigzag6.lean` stays as the hand proof the family generalizes.

## Lean progress

Done 2026-12-27; the summary is in the Lean section above. The log:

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

2026-12-27, later: `lean/Utmost/Walk.lean` compiles with every proof in
place (`Walk.check`, `Walk.decide`, `Walk.decided`; the decider's proof
term, through `cellAt`, rests on `propext` and `Quot.sound`). The emitter
is `decidability/docket4x2/walkcert.py` (`--stats FILE` for sizes,
`--test FILE.txt` for a scratch module). First kernel checks: three
machines (one mirrored, one with 28 tails) in 0.7 s; 40 new machines in
6.6 s; broken certificates (a dropped outcome, a dropped halt, too little
simulation fuel) fail. A 650-outcome certificate takes 0.5 s to elaborate
and 1.7 s to check; the largest (4,778 outcomes, 594 keys) times out the
default heartbeats while elaborating its literal.

Sizes over the 969 (median / 95th percentile / max): tails 1 / 14 / 64,
simulation fuel 2 / 22 / 60, table keys 25 / 122 / 594, outcomes
48 / 379 / 4,778, glider nodes 7 / 34 / 299, other walk nodes 8 / 28 / 315.
Every rank is at most 2.

2026-12-27, later still: **all 969 pass the kernel.** Linear lookups made
the large certificates slow (the 333 new ones took 3 CPU-minutes and 10 GB
in one file; one with 2,110 outcomes took 12 s and 3.9 GB, most of it in
`o ∈ get q p` membership, 157k comparisons). Keys, glider and walk nodes
now sit in search trees (`Walk.BT`, numbered by `Walk.code`; a lookup that
goes astray finds nothing, so the trees' order is never proved), and so do
each key's outcomes (by `Walk.ocode`). That certificate now takes 4.8 s and
1.5 GB. `walkcert.py --emit` writes the whole pass list as 20 modules of
50 under `lean/Generated/Walk/` (gitignored), and the non-default target
`lake build WalkBatch` checks them: 38 jobs, 55 s wall, 9.3 CPU-minutes on
an M5 Max, at most 3.7 GB per process (the slowest part, with the 4,778
outcome certificate, 54 s). The family also takes zigzag 6 itself (0.6 s).
