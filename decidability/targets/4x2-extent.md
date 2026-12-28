# The extent family: visits ended by induction on the extent of the word

Started 2026-12-28 (overnight lane on the machines whose visits are not
shown to end). Starts from `gtli.py` and section 5 of
[`4x2-remaining.md`](4x2-remaining.md). Marks: **[ran]**, **[hand]**,
**[lean]**, **[open]**.

## Log

### 0. Plan [hand]

Lean in a file of its own (`lean/Utmost/Extent.lean`), one table with
end-marked words and growth bounds for V', W and A alike, borrowing Walk's
escapes and `bsim` (through a `Walk.Cert` holding only `esc`, `tcs`,
`bfuel`). Certificates from a Python script that computes exactly what the
kernel checks (`extcert.py`), not from `gtli.py`.

One soundness gap in `gtli.py` to close on the way: a call edge whose growth
bound is "any" (`CAP`) gets weight 100 there, which a cycle can't get past
but an acyclic path can; the potential argument then has no bound on the
extent of the sub-visit's word. Here such an edge passes only if its target
is an exact word (`$`), whose extent is known: `ext f * B + pot f <
lo κ * B + pot κ`, with `lo κ` the least extent of a word with key `κ`.

### 1. `extcert.py`: gtli with the kernel's definitions [ran]

[`extcert.py`](../docket4x2/extcert.py) recomputes gtli's argument with the
definitions planned for Lean: words `(p, e)` (`e` false: exactly `p` up to
blanks; true: prefix `p` and a nonblank past it), `cons`, `heads`, full keys
(`ext ≤ K`: the exact word; else the first `K` cells and `+`), refinement of a
coarse word into the full keys it can be, growth bounds capped at 4. The
potential is one number per full key (`pot`), with `B` = number of full keys
+ 1 and the kernel's edge condition `pot f + G * B < pot k + B` (or the exact
route above); found by longest paths on strongly connected components.

On the 625 (`gtli.py`'s sweep list), K = 7, both sides: **137** pass, against
`gtli.py`'s 127; 117 in common. The 10 that `gtli.py` passes and this does
not all have a sub-visit after growth "any" on a `+` word, the unsound edge;
the 20 this passes and `gtli.py` does not are the exact route.

On all 1,550 (`4x2-remaining-after-walkref.tsv`), K = 7, 30 s for the 625
and 75 s for all:

| bucket (better side, walkref) | pass |
|---|---|
| A fails | **137** of 850 |
| more than 64 tails | **133** of 563 |
| a tail visit does not end | 4 of 62 |
| visit cell graph cycle | 6 of 43 |
| walk cell graph cycle | 0 of 32 |
| total | **280** of 1,550 |

So the end marker helps the walk's A as well: 137 of the A lane's 850 pass
here. Sweep [`4x2-extent-sweep.tsv`](../data/4x2-extent-sweep.tsv), pass
list [`4x2-extent-pass.tsv`](../data/4x2-extent-pass.tsv) (first side that
passes). Kernel cost estimate (nodes the recursions visit): 2,756 on
average, 8,289 at most.

A bug found by the kernel on the way: the potential's edge weights took the
minimum over the growth values an edge is reached with, where every one of
them has to hold (the maximum). Fixed; the counts above dropped from 280 to
**262**, and `Extent.check` agrees with `extcert.py` on the samples tried.

### 2. In Lean [lean]

`lean/Utmost/Extent.lean` (about 1,290 lines, beside `Walk.lean`, which is
unchanged): words and extents, abstract words, `full`, `refine`/`allRef`
and their specs; the table, `proc`, `refs`, `trefs`; `cell_gen`, one cell
lemma for both the termination of visits (with `trefs` and the induction
hypothesis) and the walk (with `refs` and `visit`); `visit_lt`, the
induction on `ext L * B + pot (q, full L)`; the walk and the decider as in
Walk. Escapes, translated cyclers and the simulation of the blank word are
Walk's (`Cert.toWalk`). `Extent.decided` and `Extent.decide` rest on
`propext` and `Quot.sound`.

Certificates at the least K that passes (3 for 173 machines, 4: 37, 5: 28,
6: 20, 7: 4) and the potential only where it is not 0 are small: 3.8 MB for
the 262. `lake build ExtentBatch` (lakefile `lean_lib`, root
`lean/ExtentBatch.lean`, modules from `extcert.py --emit
../data/4x2-extent-pass.tsv ../../lean`, 25 machines a part): **all 262
pass the kernel**, 19.5 s wall, 3.0 CPU-minutes on an M5 Max.

### 3. What a perfect V' would take [ran]

With the potential check skipped (everything else as before: the blank
word's visits, cell graphs, the walk), K = 3, 5, 7, the machines that fail
V' on a side only through the potential would pass on that side:

| bucket | pass if V' held |
|---|---|
| A fails | 587 |
| more than 64 tails | 136 |
| a visit does not end | 9 |
| visit cell cycle | 32 |
| walk cell cycle | 27 |
| total | **791** |

So the termination of visits is the lever for most of the 1,288 left, not
A: on the side where the potential fails, the end-marked walk passes.
(An upper bound: some of these visits may not end at all.)

### 4. Why the growth bounds compound, and a way around them [hand]

`extcert.py` now reads the class of the cells past a prefix with a reverse
DFA (`dfa[class(u)][x]` is the class of `x :: u`; class 0 is the blank
word, reached only from itself by a blank). The default two-class DFA is
`$`/`+`; on the 262 it gives the same verdicts.

On the hand example `---0LB_1RC0LC_1RD1LA_1LC1RB` (left), with the DFA whose
classes are blank, `1^+` and "has a 0" (`((0,1),(2,1),(2,2))`), visits on
`1^+` words get exact growth 1, but the potential still fails: the growth
compounds on the words with a 0, whose cell processes make two or three
sub-visits (B on 1 visits C; if C comes back in D, D visits C again), each
of which the table lets grow. Those words are not tails: the tails here are
exactly `1^n`.

The way around: Walk's induction on the cells before the tail, with an
infinite but regular tail set `R` (a set of classes, closed under tails and
under visits). Write `v(L)` for the cells before the longest suffix of `L`
in `R`. A visit on `L` with `v(L)` nonempty makes its sub-visits on words
with a shorter `v` (the first on `L.tail`, the later ones on what the
earlier ones left, as visits don't lengthen `v`), so it ends by induction
on `|v|`, with no growth bounds at all. Only visits on words of `R` need
the extent and the potential, and on `R` the classes make the growth
bounds exact. With `R` all classes this is the extent family as it is.

### 5. First probe of the tail languages [ran]

`extcert.py` takes `R` (a set of classes of the DFA, closed under tails,
holding the blank word): the potential only over full keys of `R`, and the
check that the visits on `R` leave words of `R`; the other keys need only
the table and the cell graphs. The candidate `R`: k-testable languages read
off 200 sampled tails (the words the visits from the blank word reach,
breadth first), a word allowed when every window of length k of `u$` is a
window of a sample (scratch `ktest.py`; the DFA's classes are the front k-1
cells of the far part, plus a dead class).

On 30 random machines from the 791 (oracle passers on a side whose V'
fails by the potential), k in 2..4, K in 3, 5: **10 pass** (DFAs of 4 to 11
classes). The rest: call cycles without net descent and unbounded growth on
`R` words (the visits on tails themselves do not end by the extent), and the
k-testable `R` not being closed under visits.

Why the induction on `|v|` is free (and needs no growth bound): a visit on
`L` not in `R` makes its first sub-visit on `L.tail`, whose `v` is one
shorter; by induction every visit on a word whose `v` has length j comes
back with a word whose `v` has length at most j (the cell rewritten in
front adds at most one), so every later sub-visit is also on a shorter `v`.
For j = 0 that is the closure of `R` under visits, which is checked.

### 6. Strata, and classes learnt from the visits [ran]

**Strata.** The potential now runs over the strongly connected components
of the call graph of full keys: an edge into a lower component holds
whatever the growth (the measure is the pair (component, ext * B + pot),
ordered lexicographically), so only edges inside a component need a weight.
`extcert.py` takes `strata=True`. On the 1,288 left, K 3..7, the default
DFA: **+34** (97 s).

**Why k-testable classes fall short.** Two hand examples:
- `---0LB_0LC1LB_1RD0LC_1RC1RA` (left): the tails are `1^n`; B on `1^n`
  comes back in C with `1^(2n+2)`, C on `1^n` comes back in C or D by the
  parity of n. With `$`/`+` the parity is lost, the table lets B come back
  in A as well, and A then calls B after unbounded growth.
- `---0LB_1RC0LD_1RC0LA_0RC1LA` (left): the tails are `1^n`; the visits from
  A, B and D on `1^n` halt or come back by n mod 3.
k-testable languages cannot count, so they do not see either.

**Classes from behaviour.** `sigdfa.py` (scratch): sample the tails, take
their suffix closure, label each suffix by the states the visits from each
left-entered state come back in (H, E, or `?` past 20,000 steps, a
wildcard), and merge the tree of reversed suffixes RPNI-style (red/blue,
folding, labels compatible), the blank word kept alone; what is never
reached goes to a dead class, and `R` is every class but the dead one.
Both hand examples pass with strata (K = 3; 4 and 5 classes, the parity and
n mod 3).

### 7. In Lean: classes, tails and strata [lean]

`Utmost/Extent.lean` now carries all three (commit `56f8ceb`, choice-free
again: `decided` and `decide` on `propext` and `Quot.sound`):

- `DFA` (rows, clamped by `step` so that class 0 is the blank word alone
  whatever the rows say; `nc` classes, at least two), `cls`, `clsFrom`.
  `AW n := List (Fin n) × Nat`; `ma (p, 0)` is `ez p`, `ma (p, l + 1)` is
  `pre p` and the class of the rest. `full`, `consA`, `headsA`, `allRef`,
  `refine`, `lo` take the DFA; `DFA.two` is `$`/`+`.
- `Cert` gains `dfa`, `tl` (the classes of the tails besides 0) and `rk`
  (strata, 0 by default). New checks `rOK` (tails closed under tails) and
  `closedOK` (table keys of tails have tail outcomes); `trefs` checks that
  every sub-visit's word is a tail; `edgeOK` lets a lower stratum through
  whatever the growth.
- `visitR_in`/`visitR`: induction on the stratum, then on the measure.
  `visitV`: induction on `vlen` (cells before the longest tail), with
  `cell_gen` generalized by an invariant of the word below (`vlen` at most
  that of the rest), and `sub_vlen` for a sub-visit through a table key
  (on a tail, `closedOK` gives a tail back). `visit` puts them together.
- Debugging choice: `omega` closing a goal that is not arithmetic (it
  starts by contradiction, classically), `simp` closing `0 = l + 1` and
  `omega` proving an `↔` all pulled in `Classical.choice`; `exfalso; omega`,
  `absurd` and `Nat.pos_iff_ne_zero` do not.

The emitter writes `dfa := ⟨[...]⟩`, `tl`, `rk`, codes `code q p * nc + l`.
`extcert.py --test` on three of the 262 and three with learnt classes
(parity, n mod 3, and a 32-class DFA of cost 6,260): all six pass the
kernel, 6.3 s.

The pass list takes two more columns, the DFA's rows and R (`all` for
every class); the 262 pass unchanged with strata (no stratum needed: all
ranks 0).

### 8. The search, and the batch at 559 [ran, kernel]

`extcert.py --search FILE PROCS` (jobe, 6 processes, about 25 minutes): for
each side, the candidates in order (`$`/`+` at K 3..7, then the DFAs
learnt at depth 1 and 2, each with the dead class outside R and with every
class a tail, at K 3 and 5), strata always on, 10 s a try. Output
`decidability/data/4x2-extent-search.tsv` (machine, then for each side:
verdict, K, DFA, R, cost; seconds).

Of the 1,288 left: **297 pass** (34 with `$`/`+` and strata alone, 263
with learnt classes, nearly all with R a proper subset). Classes: 2 (34), 4
(26), 5 (81), 6 (31), 7 (29), 8 (32), up to 32.

`decidability/data/4x2-extent-pass.tsv` now holds 559 rows (machine,
side, K, DFA rows, R): the 262 with `$`/`+` and R all, and the 297, at the
side of least cost. `--emit` groups certificates into parts of at most
400 KB (a larger one alone): 43 parts, 16 MB.

`lake build ExtentBatch`: **all 559 pass**, 224 s wall, 1,207 CPU-s user
(about 20 CPU-minutes), peak 33 GB in the part with the largest
certificate (1.25 MB, `1LA0RB_1RC0LC_1LD0RA_1LB---` left, 7,233 keys);
the costliest part 162 s.

### 9. By bucket, and what is left [ran]

Against the walkref buckets (better side) of the 1,550:

| bucket | total | extent ($/+) | + strata, learnt classes | + k-testable |
|---|---|---|---|---|
| more than 64 tails | 563 | 117 | 194 | 199 |
| A fails | 850 | 135 | 329 | 369 |
| a tail visit does not end | 62 | 4 | 7 | 7 |
| visit cell graph cycle | 43 | 6 | 12 | 12 |
| walk cell graph cycle | 32 | 0 | 17 | 17 |
| total | 1,550 | 262 | 559 | 604 |

On gtli's 625 (more than 64 tails, or a tail visit that does not end):
121, then 201, then 206.

The 991 left, by the last verdict of each side (the last candidate tried):
766 have a side where V' and W pass and only A fails (260 with the other
side failing V' by unbounded growth, 186 by a visit cell cycle, 171 by a
call cycle, 124 A on both sides); 225 fail V' or W on both sides. Hand
reads of the V' failures suggest three shapes, none of which the measure
here can see: cell processes that loop a number of times set by the word
below (cell cycles; a counter's carry), sub-visits on a word of the same
key and extent (call cycles without descent; termination by the contents
of the word, e.g. a binary value), and growth inside one stratum.

`ktest_dfa` (k-testable classes, k = 2..5) joins the candidates after the
learnt DFAs: it takes three of the seed-2 sample that the learnt ones miss.

### 10. k-testable candidates, and the batch at 604 [ran, kernel]

A second `--search` over the 991 left (jobe, 6 processes at nice 10,
about 25 minutes), with `ktest_dfa` (k = 2..5) after the learnt DFAs:
**45 more**, all with k-testable classes. They are appended to the pass
list (after the 559, so that the parts already built stay as they are):
604 rows, 49 parts. `lake build ExtentBatch` on the 7 new or changed parts:
20 s wall, 127 CPU-s; **all 604 pass**. From scratch the batch is about
1,330 CPU-s (22 CPU-minutes), 4 minutes wall on an M5 Max, peak 33 GB.

## Second lane: extent visits with a ranked walk (2026-12-28, after the merge)

### 11. Where the combination can help [ran]

Against `4x2-core-open.tsv` on main (629 rows, 617 without a hand proof),
by side, the walk family's verdict (walkref) against the extent family's
(the last candidate of `--search`):

| walk \ extent | V' fails | A fails | W fails |
|---|---|---|---|
| V fails (more than 64 tails) | 589 | 171 | 14 |
| V fails (a visit does not end) | 122 | 3 | |
| A fails | 55 | 269 | |
| W fails | | | 11 |

So 422 of the open machines have a side where the extent family proves the
visits end and only its walk abstraction fails (202 left, 183 right, 37
both): 443 sides. On 174 of them (143 machines) the walk family cannot
prove the visits end, so the extent visits are new there; on the other 269
both families have the visits and both walks fail (the ranked walk of
`WalkW` among them).

Plain extent at larger K is not the way: K = 7, 9, 11 with every candidate
(30 s a try) took 1 of the first 31 of the 174 (at K = 11, 9 classes, cost
95,130).

### 12. The ranked walk on extent words, with a weighted measure [ran, hand]

`WalkW`'s idea on the extent family's words: every outcome of the table
carries an upper bound `d` on the change of a measure of the part below the
prefix, and a cycle of the walk outside the glider is allowed if every
round has a negative sum. Prototype: `extw.py` (scratch; to go into
`extcert.py`).

The measure need not be the 1s. Since the extent family reads the part
below with a reverse automaton anyway, any weight per cell and class of
what lies beneath it composes: `μ(x :: V) = μ(V) + wt[cls V][x]` with
`wt[0][0] = 0`, so `μ` ignores trailing blanks and is never negative.
Reading the first cell of an empty prefix moves `wt[l2][x]` into the
prefix (the heads of `([], l)` are `(x, ([], l2))`, so `l2` is known), a
cut at `K` moves `μ` of the cut cells over the class below, and the blank
word's outcome carries `μ` of what lies past its full key. Weights tried:
the 1s (`WalkW`'s), the 0s inside the support (`wt[l][0] = 1` for `l ≠ 0`),
the extent (both), and 1s + 2 * 0s.

By hand on `---0LB_1LC1LA_0LD0LC_1RD1RB` (left): from B over blanks the
visit from C turns the top run of 1s into 0s, D turns them back and absorbs
what is below: `B: 1^k 0 0 Y -> B: 1^(k+3) Y`. The 1s below the prefix
rise by 3 a round; the 0s inside the support fall by 2. With the 0s it
passes at K = 5 (4 classes learnt from the visits, one ranked cycle).

On the first 8 of the 174: 4 pass, all with the 0s, at K = 3 or 5 (none
with the 1s). A sweep over all 443 sides is running on jobe (K = 3, 5, 7,
every candidate class structure, the four weights, 20 s a try).

### 13. Weights and the ranked walk in Lean [lean]

`Utmost/Extent.lean` (commit `abfe9a4`; `decided` on `propext` and
`Quot.sound`):

- `wtAt W l x` (0 for a blank on class 0, whatever the rows), `muW`,
  `muFrom`, with `muW_append`, `muW_cells` / `muW_drop_ez` (the weight
  ignores blanks at the end), `hw` / `hw_spec` (the first cell of an empty
  prefix moves into it), `cutW` / `cut_spec` (a step right moves the cut
  cells past the new prefix; for an exact word through `ez`, for a class
  word through `split_of_pre`).
- Outcomes are `(Outcome, Option Int)` (`WOuts`, at the outcome's code);
  `memW` asks for a stored bound at least the computed one (none for a
  halt), as in `WalkW`. `CovB` and `PB` carry `WB` (`WalkW.Ok` on the
  weights past the two prefixes); `cell_gen` adds the bounds along the
  cell process (`Ok.trans`), `cover` shifts by `hw` (`Ok.shift`) and raises
  to the stored bound (`Ok.mono`), `blankAt` checks the bound of the blank
  word's simulated outcome (`okB`).
- `nodes` carry a level and a potential, `scale` weighs the weight against
  it, `stepOK` and `walk_blank` are `WalkW`'s (induction on the level, then
  on `scale * muW (L.drop |p|) + φ`).
- An unranked certificate has `wt := []`, every bound `none`, levels by
  depth and `scale := 0`: the old checks, with a little more to carry.

`extcert.py`: `Machine(..., wt=...)` tracks the bounds (`procd`, clipped
to [-20, 20] as `walkw.py` does: above is no bound, below is raised) and
ranks the walk (Tarjan's order for levels, Bellman-Ford for potentials,
scale the number of nodes plus one); without `wt` the bounds are all
`none`. The pass list takes a sixth column, the weights (`zeros`, `ones`,
`ext`, a pair `(a, b)` for a * 1s + b * 0s, or `-`).

Kernel checks [ran]: the five samples and four test certificates (two
unranked, three ranked with the 0s) pass in 2.6 s; a ranked certificate
with `scale := 0`, or with one bound lowered by one, fails its check. The
604 still pass in Python with the new code. `ExtentSamples` has a sixth
machine with a ranked walk (`---0LB_1LC1LA_0LD0LC_1RD1RB`, left, K = 5).

### 14. The ranked sweep and the batch at 636 [ran, kernel]

`wprobe` (scratch, on jobe, 8 processes at nice 10, about 50 minutes) over
the 443 sides of §11: for each candidate class structure of `--search`,
K = 3, 5, 7, the weights 0s, 1s, extent, 1s + 2 * 0s, 20 s a try. Output
in `decidability/data/4x2-extent-ranked-sweep.tsv` (machine, side, verdict,
the first pass or the verdicts seen, seconds).

- **34 sides pass, 32 machines**, all with the 0s inside the support:
  29 of the 174 sides where the walk family cannot prove the visits end, 5
  of the 269 where both families have the visits. Three of the 32 need no
  ranked cycle at all, only K = 7 with learnt classes, which `--search` did
  not try.
- The other 409: 323 fail every weight both ways (a cycle of weight at
  least 0 for one, an unbounded step for another), 79 only by cycles that
  do not lose weight, 7 only by unbounded steps.
- By hand, `0LB0RA_0RC1LD_1RA0LA_1LA---` (left, one of a family of seven
  near-identical machines): from A the walk writes `(100)^j` on top and
  eats the word below a cell or two a round, `A: (100)^j Y -> A:
  (100)^(j+1) Y'` with `Y'` shorter. Every weight read from the far end
  either counts the `100`s it pushes below the prefix or misses what `Y`
  loses; what falls is the cells below the top periodic run, which only a
  measure read from the near end of the part below sees. Every 0/1 weight
  on the learnt DFAs of up to 6 classes, K = 3 and 5, fails it. This is
  the walk-precision lane's `1^k 0 1^j` shape again: the measure has to
  know what lies above a cell, and a step right changes that for cells
  arbitrarily deep.

The 32 are appended to `4x2-extent-pass.tsv` (now 636 rows, with a sixth
column for the weights). `extcert.py --emit` writes 59 parts (the 604 in
the new format, `none` bounds and depth levels: 20 MB, up from 16).
Kernel [ran]: the seven parts holding the 32 (Part52 to Part58) pass, 35 s
wall, 134 CPU-s, 7.6 GB peak; Part0, 1, 26 and 52 of the old rows in the
new format pass (48 CPU-s). The whole batch from scratch is some 25
CPU-minutes, with the 32 GB part (the 1.25 MB certificate of
`1LA0RB_1RC0LC_1LD0RA_1LB---`) as before.

### 15. Visits measured by weight first [lean, ran, kernel]

Most extent sides that fail V' fail by "a sub-visit after unbounded
growth" or "a call cycle without net descent": a visit makes a sub-visit
on a word longer than its own, so no measure by extent falls. Often the
word has fewer 1s, or fewer of some cell on some class. `ExtentSamples.m6`
(`---0LB_1LC1LB_1RD0RA_1RB0RC`, left): from B on `1 u` the visit goes on
to `u`, comes back in A with `u` grown to `u'`, turns its own 1 into a 0
and visits `u'` from B (`1111011` gives `00101101`, longer with fewer 1s).

Lean (`Utmost/Extent.lean`, commit `0967733`; axioms `propext`,
`Quot.sound`):

- `Cert.wv`. With it the measure of visits on tails is lexicographic:
  stratum, then the word's weight `muW` (`wm`), then `ext * B + pot`
  (`visitR` on the stratum, `visitRW` on the weight, `visitR_in` on the
  rest).
- `trefs` carries `z`, a bound on the weight past the prefix of the word
  below against the visit's word past its key's prefix: `hw` to start, then
  the table's bounds added (`WalkW.wadd`). `wdl` turns it into a bound on
  the whole word's weight against the visit's (`muW_ma`: a word weighs its
  prefix on top of the class of the rest, plus the rest). `edgeOK` takes it:
  a lower stratum, or with `wv` a word at least one lighter, or a word no
  heavier (anything, without `wv`) with the old `muOK`.
- `cell_gen` threads `z` beside the growth `g`, with the invariant
  `Ok (muW (Lb.drop |a|)) w0 z`; the `refs` users pass `none`.
- Old certificates: `wv := false`, the old check.

`extcert.py`: `Machine(..., wt=W, vw=True)`; `potential` tracks the bound
in its states and makes an edge free when the weight falls, the old edge
when it stays, a lower stratum when it may rise. The pass list's seventh
column is `vw` or `-`.

Sweep (`vwprobe`, on jobe, 8 processes at nice 10, about 25 minutes in
all; `decidability/data/4x2-extent-weighted-sweep.tsv`): K = 3, 5, the
candidate classes of `--search` with up to 8 classes, the weights 0s, 1s,
extent and every 0/1 weight on up to 4 classes, 40 s a side.

- 386 V'-failing sides of the 204 open machines with no A-failing side:
  **34 machines**.
- 379 V'- or W-failing sides of machines whose other side fails the walk:
  **34 more**.
- Of the 68, 60 need `wv`. The other 8 pass with ranked weights at a K and
  class structure the §14 sweep never tried on that side.
- The weights: the 1s on two classes ($/+, 30), one 0/1 weight on 4
  classes (25), the 0s (11), others (2).

Kernel [ran]: rows 637 to 704 are in Part58 to Part63, which pass (164
CPU-s in all, 2.9 GB peak); Part0 and Part30 pass in the new format. A
certificate with `wv` switched off, or with its weights zeroed, fails.

The class run's holes after its third emission are 529 orbits
(`4x2-holes.tsv` on the class lane's branch). Under states permuted and
the tape reflected, 69 of the 100 rows added here are in those orbits: 18
of the ranked walk's, 51 of the weighted measure's. The other 31 orbits
were closed meanwhile by other lanes, and none of the first 604 is a hole.
21 holes are in orbits outside `4x2-core-open.tsv`.

### 16. The holes outside the open list [ran, kernel]

The 21 holes in orbits outside `4x2-core-open.tsv` (the class run's
earlier families had them; their certificates failed). Both sweeps on
their 42 sides (jobe, 6 processes, about 8 minutes): **15 pass**, 13 by
the ranked walk with the 0s or 1s (most at K = 3 with $/+), 2 with `wv`.
They are rows 705 to 719 of the pass list (Part63 to Part66: 52 CPU-s,
5.1 GB peak, all pass).

So 84 of the 529 holes have a row in the pass list
(`decidability/data/4x2-extent-holes.tsv`: row, machine, the hole's
representative and code): 18 by the ranked walk, 51 by the weighted
measure, 15 of the new orbits.
