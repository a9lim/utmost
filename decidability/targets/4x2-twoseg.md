# (4, 2): an Extent family with two-segment abstract words (2026-12-28)

One of about ten parallel lanes. The slice: the gap in `Extent`
(`lean/Utmost/Extent.lean`) that four lanes converged on for the category-d
T/AT sides (`4x2-catd.md`, `4x2-growth-induction.md`, `4x2-repeat.md` §3–5,
`4x2-tails.md`). When a word grows past K cells the cells beyond K fold into
the class, so the abstract word for a first sub-visit's output covers more
words than the visit leaves, and a second sub-visit on the extra words can do
what the real one never does. The design from the repeat lane (§5): an
abstract word of two segments, a prefix and a class for the region the first
visit touched, a cut, and the class of the untouched deep part.

Targets: the ten sides on which an extent-type measure fits the real visits
(growth-induction §2), cleanest `0LA0LB_1RB0RC_0RD---_1LA1RA` R and
`---0LB_0LC1LC_1RD0LA_1RC0RD` L.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Summary

No two-segment table, and no Extent or ExtentRep certificate from any class
family tried, closes any of the ten. A sweep of all 108 holes with the new
class families took one machine, `1LA1LB_1RC0RC_1LD0RB_0LA---` (N), on its
right side, with seven run classes. It is kernel-checked as
`ExtentSegBatch` (§7). A two-segment word
is a DFA class (§1), so a two-segment certificate would be an Extent one
with a generated DFA and needs no new Lean family. What blocks it is the
same pumping every lane saw, and on both clean sides the growth congruence
that a closing table needs looks infinite (§2–3). A table keyed on sessions
(§4) avoids growth altogether, but it needs bounded crossing sequences, and
these grow on both clean sides, side 2 included (§5).

## Collatz watch

Nothing. Both clean sides read as binary counters (§2).

## Log

### 1. A two-segment word is a DFA class in disguise [hand]

Write the two-segment word as `(p, t, l)`: the words `p ++ m ++ d` (up to
blanks) with `m` of class `t` in a reverse automaton `T` for the touched
region (a class `t0` for the empty region alone) and `d` of class `l` in the
tail DFA `D`. Its language `p · T_t · D_l` is regular, and so is every
`T_t · D_l`. Let `X` be any reverse DFA each of whose classes lies inside or
outside each `T_t · D_l` (the subset construction of the NFA for `T · D`,
minimized, is one). Then Extent run with `X` in place of `D` is at least as
precise as the two-segment table, step for step:

- `headsA` on `([], c)` splits `X_c` exactly into `x · X_c'`; each `X_c'`
  meets, hence lies in, one of the pieces the two-segment `heads` gives
  (`x · m2 · d` with `δT(t2, x) = t`, or for `t = t0` a cell of `d`).
- `consA` pushes a cell into the class: `δX(c, w)` is the class of
  `w · X_c`, inside `T_{δT(t, w)} · D_l` because `w · m` is in that `T`
  class.
- Lookups: by induction on the fixpoint, each `X` key's outcomes refine
  the outcomes of the two-segment key that covers it, with growth no
  larger (`gadd`, `wgrow` and the blank cases are the same computation).

So if a two-segment table closes with growth 2, `Extent` closes with `X`,
and the Lean side is the existing `Extent` (or `ExtentRep`) family with a
generated DFA: no new module, nothing near the class run. This is the
repeat lane's §3 reading ("a search for a DFA") restored; §5's point that
no *far-end* class can keep the cut is right, but `X` is not a far-end
class: it knows, for every split of the word, which `(t, l)` pairs fit.
The catch is size: `X` can have exponentially many classes in `|T| · |D|`,
and the two-segment form is the compact way to write it. Which `T` is the
real question; the table is finite for any finite `T` (keys are a state, at
most `K` cells, a `T` class and a `D` class), so the question is only
whether it closes at growth 2.

### 2. `0LA0LB_1RB0RC_0RD---_1LA1RA` R: what the second sub-visit needs to see [ran, hand]

Scratch: the session scratchpad `twoseg/` (`seg.py` the two-segment table
probe, `wf.py`/`wf2.py`/`segwf.py` well-founded derivations: the table run
in rounds, each outcome with the cell-process path that first made it).

- **The real fact.** No cell process on any word up to 15 cells (every
  word is a tail on this side) has two sub-visits that both grow the word;
  the same on `---0LB_0LC1LC_1RD0LA_1RC0RD` L up to 16 cells (`t5.py`). So
  the relational hypothesis is exactly "at most one growing sub-visit per
  cell process".
- **Where the table adds two growths** (`wf.py`, DFA2, K = 3): `D:|1` on
  top cell 1 asks `A`, then `C:0|1 -> B:000|1 g2`, then
  `B:000|1 -> B:000|1 g2`. Real: `C(0101) = (B, 000101)` grows 2, and `B`
  on `000101` escapes; `B` grows 2 on `0001`, the same key. The two words
  differ only in where `C`'s write stopped.
- **Deep-end windows as the touched class** (`seg.py`, two-segment table,
  `T` = the last j cells above the cut, j = 1 to 4, K = 3 and 5): the table
  still reaches the cap. The middle of the touched region is unknown, and a
  `B` sub-visit rides zeros down it: `B:000<..01>$` peels `0`, `01` and
  ends `B` on `1$`, which grows.
- **Refining by hand, one pump at a time** (DFA2 → an "exactly `1`" class →
  zero-skipping windows j = 2 to 4 → alternating runs, with lengths capped
  at 3 to 6, K = 3 and 5): each refinement moves the pump to the next cell
  where a fresh output and a growing word part. `B` rides zero runs
  (`B(0u) = 1 . B(u)` with the loop above), so the cell that decides is at
  unbounded depth.
- **The separation is parity-like.** `C`'s growing outputs that come back
  `B` (`t8.py`) are, past `0001`, of the form `(01)^a 0^(odd) 1` (g = 1) and
  `... (01)^b` (g = 2); the words with the same K-prefix and far-end window
  on which `B` grows have an *even* last zero run (`0001010000001` against
  the fresh `00010101000001`). A run-parity class is regular, so this
  composition is separable; whether every composition is at once is the
  question.
- **The growth congruence** (`ner.c`: rows = growth and return of the visit
  from each state on `v . w` for every prefix `v` of at most J cells): over
  all words, the rows do not settle in J (`B` alone: 5, 46, 127 at J = 0, 2,
  4; `C` alone: 5, 32, 166) and, with all four states, new rows appear at
  every length up to 16 (J = 2 to 6). So no DFA is a congruence for growth;
  a table need not be exact, only exact enough on the compositions it meets.

### 3. Classes tried, as two-segment tables and as DFAs [ran]

All on `0LA0LB_1RB0RC_0RD---_1LA1RA` R first, with extcert (strata, sim K,
cap 4; `tryx.py`) unless marked. Every one reaches the cap; the verdict is
always "a sub-visit after unbounded growth".

| classes | as | K | keys |
|---|---|---|---|
| deep-end window of the touched region, j = 1 to 4 | two-segment table (`seg.py`, cap 8) | 3, 5 | 129 to 1117 |
| `X(T, D)` for `T` = deep-end window j = 1, 2 (subset construction, `subset.py`: 10 and 60 classes) | DFA | 3, 5 | 282 to 7608 |
| "exactly `1`" / longer | DFA | 3 | |
| no `11` (4 classes) | DFA | 3, 5, 7 | 106 to 1816 |
| alternating, by first cell and length capped at 3 to 6 | DFA | 3, 5 | 164 to 1086 |
| zero-skipping window (leading zeros capped at j, then the next j cells), j = 2 to 4 | DFA | 3 | 282 to 1772 |
| runs (symbol, length exact below c then parity): first rf and last rn runs, (rf, rn, c) = (1,1,2), (0,2,2), (0,2,3), (1,2,2) | DFA | 3 | 896 to 2770 |
| RPNI-learned from the growth signature of every word up to 9 or 11 cells (J = 0, 1) | DFA (64 to 122 classes, not converged) | 3 | 1878 to 3596 |

`X(win j)` is strictly stronger than the two-segment table with the same
`T` (§1), so it failing too says the window is the wrong `T`, not that the
two-segment form lost something. The learner's class count grows with the
sample (64 at 9 cells, 104 at 11), the same signal as `ner.c`.

### 4. A family that needs no growth bound: sessions [hand]

The pumping comes from one place: a later sub-visit is read through the
table on the *abstract* output of an earlier one. Both are visits on the
same word below the cell, one after the other. Key the table on the
sequence instead.

- **Sessions.** A session on a word `u` is a list of entries `q1 .. qk`, each
  a visit on what the visit before left: `Sess u [] u`, and
  `Sess u ((q, r) :: τ) u''` when the visit from `q` on `u` comes back in
  `r` leaving `u1` and `Sess u1 τ u''` (a halt or an escape ends it). The
  cell above does what it likes between entries without touching `u`.
- **Table.** Keys are Extent's abstract words; each holds the traces
  `((q1, r1), .., (qi, ri))` of length at most `c`, with what the word looks
  like after them. A blank or short exact key is simulated. Any other key is
  closed under `heads`: for each top cell `x` over `a0`, run the cell process
  of `x` for every entry list of at most `c` entries, and each time it goes
  left, extend *one* trace of `a0` by that entry. All the sub-visits of all
  `k` visits on `x :: v` are one session on `v`, so the table check is that
  this session stays within `c` entries.
- **No measure.** Induction on `ext u` alone: the session on `x :: v` is a
  session on `v` of at most `c` entries, and `ext v < ext (x :: v)`. A later
  sub-visit on a grown word is not a new visit on a longer word; it is the
  next entry of the same session on the shorter one. Growth never enters.
- **Exact.** Every trace of the least table is realized by a real word of
  its key: a trace of `x :: v` is built from one trace of `v`, so by
  induction it comes from a chain of top cells ending in a simulated word.
  So the table closes with bound `c` exactly when every real session on a
  tail (of at most `c` entries) makes sub-sessions of at most `c` entries,
  that is, when the visits' crossing sequences are bounded by `c`. Hennie's
  condition, checked by a finite table, per visit and on tails only.
- **What it is not.** Not a DFA in disguise (§1): the second sub-visit
  never meets an abstract output. Not `Crossing.lean`, which bounds the
  crossings of a whole halting run; here only visits on tails are bounded,
  and the walk over blanks is Extent's, reading single-visit outcomes.
- **Where it can apply.** Only where crossing sequences of visits are
  bounded. catd §4 found them growing on 33 of its 34 sides; the exception
  was `---0LB_0LC1LC_1RD0LA_1RC0RD` L, one of the two cleanest targets. There
  (`cs2.py`, every tail up to 20 cells, every left-entered state) a visit
  that comes back crosses a boundary at most 3 times, one that halts 3, one
  that goes deep (an escape) 4. On `0LA0LB_1RB0RC_0RD---_1LA1RA` R they grow
  (5, 5, 7 at 8, 10, 12 cells), so sessions cannot take it. Side 2 fails too,
  past 20 cells (§5).

### 5. The ten, and sessions on side 2 [ran]

**Sweep.** `twoseg/sweep.py`: each of the ten sides, with the product of its
tail DFA (`catd/dfas.tsv`) and each of nine candidate families (none,
`X(win1)`, `X(win2)`, alternation c = 3, 5, zero-skipping windows j = 2, 3,
runs (0,2,2), (1,1,2), (0,2,3)), at K = 3 and 5, extcert with strata, sim K,
cap 4: 200 runs, about 25 minutes, no pass (`twoseg/sweep_ten.tsv`). 167 fail
on unbounded growth, 3 on a cycle in the visit cell graph (all on
`---1LB_1RC1LD_1RD0RB_0LA0LB` L, before any table), and 30 on "a call
cycle without net descent", all on four sides of the R family
`1LA0RB_1LC1RA_0LD---_*` and `1LA0LB_0LC---_0RA1RD_1LD0RC` R. On those 30
the growth table closed and only the measure failed, so I reran each with
ExtentRep's non-strict edges and all three weightings (`twoseg/rep2.py`).
The cycle comes back as unbounded growth (a growing call cycle, not a
nested repeat), or the run times out at 20 s for K = 5 on
`1LA0RB_1LC1RA_0LD---_0LA0LC` R.

**Sessions on side 2.** `twoseg/beh.py` builds the exact crossing
behaviours of §4. The behaviour of a word maps each entry list of at most
`c` visits from above to the last response: a state, `H`, `I` (never comes
back, never halts) or `O` (some boundary below needs more than `c`
crossings). It gets `beta(x :: v) = F_x(beta(v))`, with the blank's
behaviour the limit of `F_0^k` from all-`I`. This limit is reached when it
repeats: a visit that comes back or halts does so within finite depth, and an
`O` in an approximation is an `O` in reality. It then closes the behaviours
over the tail DFA.

| c | blank settles at | (class, behaviour) pairs | tails with `O` |
|---|---|---|---|
| 2 | 4 | 104 | 11 |
| 3 | 5 | 709 | 27 |
| 4 | 6 | 2914 | 66 |
| 5 | 6 | 9672 | 164 |
| 6 | 7 | 29640 | 423 |

It overflows at every c. The shortest witnesses (`twoseg/behw.py`) are at
13, 24 and 30 cells for c = 3, 4, 5. Checked by direct simulation, the
visit from `B` on `1110 (111110)^k 11111101` comes back with longest crossing
sequence 2, 3, 5 for k = 0, 1, 2, then halts with 6 from k = 3 on (30 to 54
cells). The first overflow at c = 3 is an escape: `B` on `1110111110111` goes
deep crossing boundaries 4 times. So the "perhaps bounded" of
growth-induction §2 was a horizon effect: crossings stay at 3 to 4 up to 22
cells and pass 5 at 24. Like every other side, side 2 has no
bounded-crossing description, and sessions cannot take it.

### 6. What is open

- **The congruence question, properly.** §2's growth-row counts rise at
  every J and n on both clean sides. That is evidence, not proof, that no finite
  class family closes Extent's table there. A proof would exhibit words
  `u_k` in pairwise different classes of every closing table. The
  candidates are side 1's `C(0 (10)^k 1)` against its neighbours, where the
  second sub-visit's fate depends on the parity of the last zero run (§2).
- **Keys that remember the first sub-visit's output exactly**
  (catd's suggestion, the image of a growing visit). By §1 this is still a
  DFA, unless the image language is non-regular. On side 1 the fresh
  outputs grow in Fibonacci-like numbers and their sampled Nerode rows rise
  (12 at J = 4, 17 at J = 6; `t9.py`), so it is not obviously regular.
- **Induction on content rather than extent.** On catd §2's side what falls
  along the bad cycle is the word read from the top as a number, not its
  extent. Both clean sides here are counters (side 1, roughly: D is `+1` except on
  `1 mod 4`, C is `+2` on evens, B is `+3` on `1 mod 4`), so a
  lexicographic or numeric measure of the touched region, in place of
  `ext * B + pot`, is the untried idea that fits what the machines do.

Probe sources: `decidability/docket4x2/twoseg/`. `seg.py` is the two-segment
table; `subset.py` builds `X(T, D)`; `prod.py` takes products of DFAs;
`tryx.py`, `tryrep.py`, `sweep.py` and `rep2.py` run extcert and repcert;
`beh.py` and `behw.py` compute crossing behaviours; `cs2.py` measures
crossings. `holes.py` and `holes2.py` are the two hole sweeps. `t5.py`, `t8.py` and `t9.py` cover sub-visit pairs and fresh
outputs, `wf2.py` derives the pumps, `learn.py` is the RPNI learner,
`zsw.py`, `altc.py` and `runs.py` are the candidate families, and
`ner4.c` and `ner5.c` count Nerode rows. They import from `..` and read
`../catd/dfas.tsv`.

### 7. The 108 holes: one machine, by the parity of the top run [ran] [lean]

`twoseg/holes.py` ran both sides of the 108 machines of `4x2-holes-left.tsv`.
Each side was tried with its tail DFA times `X(win1)` and times runs (0,2,3),
under Extent and ExtentRep at K = 3 with 5 s a run: 864 runs, about 8 minutes.
One passed: `1LA1LB_1RC0RC_1LD0RB_0LA---` R, under both. `segcert.py
--search` then tried the smaller run families (0,1,1), (0,1,2) and (0,2,2),
alone and times the tail DFA, at K = 2 and 3, sim 0 and K. That is 3913 runs,
about 16 minutes in one process at nice 12, a little over the 10 I meant
to spend. It found the same single pass and no other. The failures were
1711 unbounded growth, 1199 a cycle outside the glider (the walk, after V'
passed), 472 call cycles without descent, 422 cycles in the visit cell
graph, 94 visits leaving a non-tail and 14 timeouts.

The smallest certificate uses `runs_dfa2(0, 1, 1)`, at K = 2, sim 0, with 42
keys and 12 KB. Its seven classes are the blank word, or the symbol of the
run nearest the head, the parity of its length, and whether it is the only
run. Parity is the point. The same family capped (m = 1) or mod 3, and the
blank-or-not DFA at K = 3, 5, 7, all fail on a cycle in the visit cell
graph. The machine shows why [hand]. On the right side, `B` writes and
goes deeper in `C` whatever it reads (`B0 1RC`, `B1 0RC`), and `C` goes
deeper in `B` on a 1 (`C1 0RB`) and turns up in `D` on a 0 (`C0 1LD`). So a
visit alternates `C` and `B` cell by cell, and only every other cell is
read. Which cells those are, and so where it turns and what `D` finds on
the way up (`D0 0LA`, `D1` halts), is a matter of parity.

This is plain Extent with a generated DFA, as §1 says a two-segment
certificate would be, so the batch is `Utmost/Extent.lean`'s checker on
emitted modules:

- `decidability/docket4x2/segcert.py` holds the search, `--emit` and
  `--proved`. Its pass list is `decidability/data/4x2-seg-pass.tsv` and its
  proved list `decidability/data/4x2-seg-proved.tsv` (one machine).
- The root is `lean/ExtentSegBatch.lean`, with a `lean_lib` in
  `lean/lakefile.toml`. The modules go under `lean/Generated/ExtentSeg/`
  (gitignored).
- `lockf -k ... lake build ExtentSegBatch` took 0.9 s for the part, 1.4 s
  wall, with a peak resident set of 573 MB.
- `#print axioms Generated.ExtentSeg.Part0.t1_decided` gives
  `[propext, Quot.sound]`.

The run classes may be worth adding to the candidate lists of the other
Extent generators, since the plain tail DFA and the K-prefix cannot see a
parity.
