# The walk family's A check, made more precise

Started 2026-12-27. One lane of the (4, 2) push: the 387 machines of
[`4x2-core-remaining.tsv`](../data/4x2-core-remaining.tsv) whose walk column
reads "A fails at K=11" (V and W hold on that side; 179 on the left, 208 on
the right), and zigzag 7 ([`4x2-zigzag7.md`](4x2-zigzag7.md)), which is one
of them (left). The family is [`4x2-walk.md`](4x2-walk.md). Marks:
**[ran]**, **[hand]**, **[lean]**, **[open]**.

## Log

### First probe: how many steps the real walk takes [ran]

For each of the 387 (on its A-failing side), the real walk over blanks from
every left word of up to 11 cells, every right-entered state, and 300 random
words of 11 to 40 cells, run until it halts, escapes or meets the K = 11
glider of `walkabs.py` (sound even where A fails), capped at 60 steps.
Of the first 268 machines:

| class | machines | what it means |
|---|---|---|
| plateau | 92 | the most steps stops growing with the word (zigzag 7: 7, 7, 8, 8, random 9) |
| growing | 84 | the most steps grows with the length (often by one every cell or two), G often empty |
| unresolved | 92 | some walk not settled in 60 steps (a glider the K = 11 prefixes miss, or long transients) |

This matters for the design. Any finite abstraction whose walk graph is
acyclic outside the glider bounds the number of steps to the glider
uniformly in the word. So only the plateau class can pass A with any
finite prefix-like domain, however precise. The growing class needs a
ranking that falls along a cycle of the abstract walk (the word's length,
or a pointer moving deeper), and the unresolved class first needs its
glider.

### Where precision is lost in zigzag 7 [ran, hand]

At K = 12 `walkabs.py` has the one-step cycle `B:000000101000 -> itself`.
No real word with that prefix maps to a word with that prefix (none among
the prefix followed by any word up to 14 cells): the spurious edge comes
from inside one visit, not from the walk's truncation. `σ(00u)` calls
`σ(u)` and then `σ(0u')` on what the first left; the first call reads
through `101` and leaves `000000X`, and the second reads that 0-run into
`X`. Outcomes are truncated to K cells at every nesting level, and a
second sub-visit that reads more than K cells below its own position finds
"anything" where the first one had written. The outcome of a key is exact
as a set only while no outcome is truncated; the loss is the correlation
between what one sub-visit wrote deep down and what the next one reads.

All 387 [ran]: **plateau 118, growing 129, unresolved 140** (zigzag 7 is
plateau). A growing example, `---0LB_0LA1LC_1RD0LB_0RC1RD` (right side):
`C:1 0^k 1^j -> C:1 0^(k+2) 1^(j-1)`, one cell of the 1-run per step, until
`C:1` escapes. Its argument is a ranking (each pass reads one cell further
into the word, and the word is finite), which no acyclic walk graph can
express.

### Run tokens (`walkabs3.py`) [ran]

`walkabs2.py` generalized: tokens are symbols or runs `b^n` (n >= c,
n mod P) of blocks from a list, normalized on the fly. On zigzag 7 with the
block `0` alone it fails at K = 8 (cycle through `B:1 0^odd 1 0 1 0`), and
the cost grows about tenfold per K (0.1 s at K = 6, 2 s at 8, 23 s at 9, over
60 s at 10); with blocks `0, 10` it does not finish K = 8 in three minutes.
Too many token words; dropped as a sweep tool.

### How many visit types (zigzag 7) [ran]

`β_k(u)`: for each entry state, the outcome of the visit on `u` and
`β_(k-1)` of what it leaves. Distinct `β_k` over words of n cells,
n = 0..14: `β_1` stops at 14 types from n = 9 on; `β_2` reaches 156 and is
still growing (by 15 to 19 a cell); `β_3` 609; `β_4` 1,333. So one visit
has 14 behaviours, but the second visit on what the first left already
needs a lot more of the word.

### Three domains that do not carry zigzag 7 [ran]

- **A tail automaton** ([`walkabsD.py`](../docket4x2/walkabsD.py)): the
  unknown tail summarized by a state of an automaton read from the far end
  (`walkabs.py` is the one-state case; splitting the tail is exact through
  predecessor states, truncation folds dropped cells into the state, and
  escapes only where the tail can be blank). Blank-or-not (`-Dblank`),
  leading 0-run length to 3 (`-Dlead3`) and its parity (`-Dpar4`) all leave
  a cycle on zigzag 7 at K = 11. Blank-or-not takes none of the first 58
  plateau machines at K = 11. Knowing that the tail is blank is not what is
  missing.
- **Exact walk prefixes** ([`walkexact.py`](../docket4x2/walkexact.py)):
  walk nodes with exact prefixes and the K-table only for unread cells. It
  does not terminate: a come-back from unread cells makes K more cells known,
  and the next sub-visit at the same cell reads past those, without end. A
  depth cap makes it `walkabs.py` again.
- **Relational run tokens with fresh reads** ([`walktok.py`](../docket4x2/walktok.py)):
  outcomes keep every cell read (normalized into runs of `0, 1, 10, 01`), so
  the tail below a visit's reach is still the original word, and a cycle is
  allowed if it reads an unread cell (the word's support shrinks; the blank
  case is checked apart). Meant for the growing class. On two growing
  machines at 6 tokens it fails through cut words: the first visit on a fully
  unknown word reads an arbitrary region (σ parses any sequence of `100` and
  `00` blocks), which is not a short run word, and once cut, the fresh
  frontier is lost. Over 20,000 random 40-cell words, zigzag 7's first visit
  leaves a region of 1 run token in 48%, 2 in 7%, and up to 10.

### Larger K [ran]

`walkabs.py` at K = 13 (still the existing `Walk.lean` certificate shape):
6 of the first 80 plateau machines pass, 3 time out at 60 s.

### The number of 1s as a ranking for the growing class [ran]

Over real walks (all words to 8 cells and 300 random ones to 30, outside
the K = 11 glider) of the first 30 growing machines, the step changes the
number of 1s in the left word by: never up in 4 of them (one never changes
it at all), and in the other 26 up in 9% to 98% of steps. An additive rank
is not what the growing class has in common; the shared shape is a run that
grows on top while the step reads one cell further into the original word.

### The bucket grew: 850 (2026-12-28) [ran]

Main merged `procOK` (the cell-process rank read through the table) and
translated cyclers as escapes; the A bucket is now the 850 rows of
[`4x2-remaining-after-walkref.tsv`](../data/4x2-remaining-after-walkref.tsv)
whose bucket reads "A fails" (one A-failing side each; the 387 are among
them). Probes from here on use `walkref.py`'s tail set with cyclers.

### Zigzag 7's visit is not finite-state [ran]

Three measurements, all on `σ` (the visit from `A`):

- Top-down residuals of its exit state (prefix classes, told apart by 255
  test suffixes to 7 cells and 600 random ones to 24): 1, 2, 4, 6, 7, 9, 11,
  14, 19, 24, 32, 45, 59 classes for prefixes of 0..12 cells, still growing
  by about a third a cell. The language "σ comes back in `D`" looks
  non-regular.
- Crossings: one visit crosses one cell boundary up to 26 times on words to
  16 cells and 44 times on random words to 80. Visits are not bounded-crossing
  two-way transducers, so no crossing-sequence automaton describes them.
- Time: the slowest visit on words of 10, 12, .., 18 cells takes 65, 117,
  169, 221, 273 steps (`0^k 1 0^5 11`).

So no finite typing of left words captures `σ` (the trail's and the
`β_k` counts agree), and any finite abstraction of the visit table is wrong
for some words. What a proof needs is only that the walk settles, which is
coarser. Over 40,000 random words (10 to 60 cells) the deep reads all come
in the first five steps (the deepest read at step 0..7: 45, 43, 38, 24, 35,
9, 5, 5 cells), and a walk has at most three reads of 10 cells or more; the
last steps are a short script (read depths ending `8, 4, 9, 2, 5`). A
search over 60,000 words built from runs of `0, 10, 100, 00, 1, 01, 11, 101`
(up to 173 cells) found nothing slower than 9 steps.

The loss in `walkabs.py`, traced on one spurious outcome (A on
`00001010000`, K = 11, `deriv.py`-style replay against simulation): ten
levels down, the key `A:00` combines a real outcome of `B:0` (it leaves
`000010`) with a real outcome of `A:000010` that reads 11 cells and is cut;
the parent's next sub-visit then reads past the cut into "anything" where
the real visit had written. No real word with prefix `00001010000` has `σ`
come back in `D` (none to 14 cells after it, none among sparse words to 25).

### A ranking in the A check: the 1s below the known prefix (`walkw.py`) [ran]

[`walkw.py`](../docket4x2/walkw.py). Since only cycles of the abstract walk
stop A, let cycles through if each round provably shrinks something finite.
A key `(q, p)` stands for `p X`; call `X` the part below. Every outcome
carries an upper bound `d` on how much the visit changed the number of 1s
below: a cell read from `X` (heads on an empty prefix) counts -1 if it holds
a 1 (it moves into the prefix), and a cell cut off the bottom of a word past
K cells counts +1 if it holds a 1 (it moves back below). A sub-visit's part
below is the parent's (the sub-key is the rest of the parent's prefix), so
bounds add along the cell process; the table keeps the largest bound per
outcome. A walk edge carries the largest bound behind it, and A passes if
every cycle outside the glider has negative weight (Bellman-Ford on each
strongly connected part). Soundness [hand]: a real step changes the 1s below
by at most the edge's bound, the count is never negative, and with
`dist(v) >= dist(u) + N d + 1` along edges, `N * ones - dist` falls by one
every step outside the glider. `walkabs.py` is the case where no cycle is
allowed.

On the 850 at K = 11 with bounds clipped to [-3, 3] (3.5 minutes for all):
24 pass, every one through a real cycle. The clip costs: a sub-visit that
takes 5 cells out of the part below and a later cut that puts 4 back come
to +1 when -5 is held as -3. With [-20, 20]: **68 pass** (8 time out at 60
s), all through cycles; 61 of them are still open after the trail family
(`4x2-core-open.tsv` on main, which holds 650 of the 850). K = 9 with
[-20, 20] takes none of the other 589 open ones.

A check against simulation [ran] (`wsanity.py` in the lane's scratch): for
each of the 68, 300 random left words (to 40 cells) walked for up to 400
steps, each real step matched to an abstract edge whose prefix fits and
whose bound covers the real change in the 1s below. No step failed to
match. The longest walk was 89 steps (`1LA0RB_1RC0RA_1RD---_1LA0LD`); the
walks left unresolved are visits the simulator gave up on (20,000 steps),
mostly translated cyclers it does not recognise.

It cannot take the growing machines whose growing run is of 1s (`B:1^k 0 1^j
-> B:1^(k+2) 0 1^(j-1)`: the 1s below rise by one a step at any K), and it
fails on `---0LB_0LA1LC_1RD0LB_0RC1RD` although its steady state
`C:1 0^k 1^j` loses a 1 below each step: the same abstract edge also stands
for words where the step erases 1s or reads none, and the largest bound is
taken (a 2-cycle `C:10000000000 <-> C:10000000001` of weight 0).

### `Utmost/WalkW.lean`: the ranked walk family in the kernel [Lean]

[`WalkW.lean`](../../lean/Utmost/WalkW.lean) is `Walk.lean`'s argument
with bounds. A certificate (`WalkW.Cert`) holds a `Walk.Cert` for the
escapes, translated cyclers, tails and glider (its table and nodes unread),
a table whose outcomes carry an `Option Int` bound, walk nodes with a level
and a potential, and a scale. What changes:

- `Visit`, `CovB` and `PB` carry `Ok (cnt (L'.drop p'.length))
  (cnt (L.drop p.length)) d`: the non-blank cells past the outcome's prefix
  in the word left are at most those past the key's prefix in the word
  found, plus `d`. `cell_lands` adds bounds along the cell process
  (`Ok.trans`); a step right that cuts the prefix at `K` adds
  `cnt ((w :: p).drop K)` (`cnt_drop_pre`: below a known prefix the count
  splits at any cut inside it); `keyOK` adds `hw p x` for reading the first
  cell of an empty prefix (`hw_spec`) and asks for a stored bound at least
  as large (`memW`, `wle`). Tails check the bound by simulation (`okB`; the
  count ignores blanks at the end, `cnt_ez_drop`).
- `nodesOK` asks of every step from a node of level `l` and potential `φ`
  (`stepOK`): into the glider, to a lower level, or to the same level with a
  bound `d` and potential `φ'` with `φ' + scale * d < φ`. `walk_blank` is
  induction on the level and, along a level, on `scale * cnt + φ`.
- Everything after the walk (`arrive`, `settles`, `glider_runs`, the
  decider) is `Walk.lean`'s with `c.base`; `Lands`, `settles_of_lands`,
  `glide_settles` and `bsim_spec` are used as they are.

[`walkwcert.py`](../docket4x2/walkwcert.py) emits certificates: levels are
the strongly connected parts in Tarjan's order (edges between parts go
down), potentials the longest-path distances with weights `scale * d + 1`
turned around, `scale` the count of nodes outside the glider plus one. The
table is restricted to the keys `procOK`, the walk and the keys look up, as
in `walkcert.py`. `#print axioms` on a decided theorem: `propext`,
`Quot.sound`. A certificate with `scale := 0` fails its check (the bounds
are read). `lake build WalkWBatch` checks the pass list
[`4x2-walkw-pass.tsv`](../data/4x2-walkw-pass.tsv).

The list holds the 60 machines the ranked walk takes at K = 11 that are
still open; all 60 were checked on jobe (`lake env lean` on the emitted
parts, 1 to 131 s a part of ten, up to 7 GB; ten single modules for the
first part, 1 to 42 s each). The 61st, `0LB---_1LB0LC_1LA0RD_1RD0RC`
(539 keys, 24,126 outcomes, a glider of 208), passed 12 GB before it
finished and is left out. The whole batch is some 10 CPU-minutes.

At K = 13 (bounds to [-20, 20], timeout 300 s) the ranked walk was run on
561 of the 589 open ones it does not take at 11: 16 pass, all of them among
the 26 that the plain walk takes at 13 or 15 (acyclic walks), 12 time out.
So the ranking's gain is at K = 11; at larger K the passes are the plain
walk's.

### Counts (against the 850 A fails, the 387 within, and the 650 still open)

| idea | the 850 | the 387 | open (650) | kernel |
|---|---|---|---|---|
| ranked walk, K = 11 (`walkw.py`) | 68 | 32 | 61 | 60 (`WalkW`) |
| plain walk at K = 13 or 15 | 26 | 16 | 26 | 25 (`Walk`) |
| both, union | 92 | 46 | 85 | 83 |
| ranked walk, K = 9 / K = 13 | 0 / 16 (in the 26) | | | |
| run tokens, tail automata, exact prefixes, relational tokens | not swept: none takes zigzag 7 or the growing examples | | | |
| tail-automaton counts (`walkwD.py`) | 1 of 30 sampled | | | |

Zigzag 7 falls to none of them (the ranked walk at K = 11 and 13 finds a
cycle of weight at least 0 through `B:1000101000000`, `D:0001000101010`, ..).

Scratch: the sweeps, probes and logs of this lane are in the session
scratchpad (`lane-precision/`) and on jobe in `~/scratch/utmost-precision/`
(with a copy of `lean/` used for the checks).

### Larger K over the 850 (jobe) [ran]

`walkref.analyze` with translated cyclers at K = 13, then K = 15 where 13
fails (timeout 300 s each): 18 pass at 13 and 8 more at 15, **26 of the
850** (16 of the 387); 802 fail A at both, 22 time out. All 26 are still
open after the trail family. They are plain `Walk.Cert`s: the pass list is
[`4x2-walkK-pass.tsv`](../data/4x2-walkK-pass.tsv) in `walkcert.py`'s format
(window 8), for `walkcert.py --emit` beside the other two lists. Kernel
checks, by `walkcert.py --test` modules: 25 of the 26 pass (10 on the Mac
in 2 minutes, 15 on jobe in 1 to 27 s each, at most 2.5 GB). The 26th,
`---0LB_1RC0LD_0RB1LD_0LA1LB` at K = 15 (4,313 keys, 91,295 outcomes), was
still running at 459 s and 12.8 GB when a watchdog stopped it; it is left
out of the list.

### The 850 by probe class [ran]

The step-count probe over all 850 (the 463 new ones with `tc_tail_set` and
`walkref.lfp`'s glider, words to 12 cells and 200 random to 30): plateau
181, growing 276, unresolved 393. The ranked walk's 68 are 31 growing, 28
plateau and 9 unresolved; the 26 of larger K are 18 plateau, 3 growing, 5
unresolved (the probe's lengths stop at 12, below K).

### Why the rest fail the ranked walk [ran]

On every fourth of the 589 open ones the ranked walk does not take (147,
K = 11, bounds to [-20, 20]): 112 have an unbounded edge on a cycle, 23 a
cycle of weight 0, 10 a cycle of positive weight, 2 time out. An unbounded
edge comes from a visit that can go arbitrarily deep and leave more 1s than
it found (turning 0s into 1s on the way back), so the 1s below are the wrong
measure there. Counting other things below with a tail automaton read from
the far end (`walkwD.py`: the 0s inside the support, the cells of the
support, the 1s of the last run) takes 1 of 30 of the unbounded ones at
K = 11 (the 0s inside the support). The growing machines whose growth is
of 1s (`B:1^k 0 1^j -> B:1^(k+2) 0 1^(j-1)`) decrease the 1s below the
topmost 0 of the part below, which no bottom-up count sees: reading that 0
lowers it by the run under it, and cutting a 0 back raises it by the run
under that, an unbounded pair that cancels only symbolically.
