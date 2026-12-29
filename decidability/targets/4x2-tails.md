# (4, 2): T and AT sides whose tails are not a small regular language (2026-12-28)

One of about ten lanes started together. The slice: category c of
`../data/4x2-toprun-open.tsv` (17 sides; no regular tail language found up to
14 Nerode states, `4x2-toprun.md` section 10), and the category-a sides if
the method reaches them. Checked against `../data/4x2-holes-left.tsv`
(2026-12-28): 16 of the 17 c sides are still holes
(`---0LB_1LC0LD_1LA0RD_1RD1RC` is taken), and of category a
`---0LB_1LC0LC_1LA0RD_1RD1RC` R and `0LA0LB_1LA0RC_1RD---_1RB0RB` R.

Scratch: the session scratchpad `tailc/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Log

### 1. First look: exact tails, growth, DFA2 [ran]

`exact.py` (scratch): the least set of words of up to L cells that holds the
blank word and is closed under visits and suffixes, by exhaustive closure
rather than tailcert's breadth-first sample of N tails. Visits on tails
almost never shrink a word (0 shrinking visits on 11 of the 16 sides, at
most 16 on the others), so the counts for lengths well below L are exact,
and L = 16 and L = 22 agree on them. Counts of tails by length (1 to 22):

- dense, all or nearly all words: `0LA0RB_1RA0LC_1LD---_1LB0LD` L (every
  word, 2^(L-1) at L, so DFA2 is the tail language and only the measure
  fails), `1LB---_0LC1LC_1RD0LA_0RC0RD` L (20,050 of 32,768 at 16).
- exponential, a smaller base: `---0LB_0LC1LB_1LA0RD_1RD1RC` R (1.6^L),
  `1LA0LB_1LC0RD_0LA---_0RB1RD` R, `0LB---_1LC0RD_1LB0LA_1LC1RB` R and
  `0LB---_1LC0RD_1RD0LD_1LA0RB` R (1.5^L), `1LA0LB_0LC---_0RD0RA_1RC0RC` L
  and `---1LB_1LC1RD_1LD0LB_1LA0RB` R (1.35 to 1.4^L),
  `1LB---_1LC0RC_0RD0LA_0RB1RB` R and `---0LB_1RC0LD_1RB0RC_0LC1LA` L
  (powers of 2 in steps: 16 16 16 16 32 32 32 48 64 ...).
- polynomial: `0LB---_1LC0LB_1RD0LA_0RC0RD` L and
  `1LB---_1RC0RB_1LD1RA_0LC0LD` R, identical counts 1 1 2 4 5 7 11 15 18
  24 27 32 40 49 ... 190 at 22 (about quadratic).
- sparse, bounded or slowly growing: `0LB---_1LC0RD_0LD1LA_0RB1RB` R (2 to
  12 a length), `1LA1LB_0LC---_1LA0RD_0RC1RC` R (1 to 9),
  `---0LB_0LC1LC_1RD0LA_1RC0RC` L (9 to 18), `0LA0LB_1LA0RC_1RD---_1RB0RD`
  R (6 to 28).

Extent with DFA2 (every word a tail), K = sim = 5, 7, 9: every side fails
with "a sub-visit after unbounded growth" (one at K = 5 with a cycle in the
visit cell graph). `growth.py`: on 600 sampled tails, the growth of the word
below between a cell's first sub-visit and a later one is at most 1 to 5 on
9 sides, up to 9 to 23 on 4 (`0LB---_1LC0RD_0LD1LA_0RB1RB` R, the spreading
side, up to 14; `1LB---_1LC0RC_0RD0LA_0RB1RB` R up to 23), and 6 sides have
visits on tails that do not end in 200,000 steps (nested repeats,
translated cyclers). On `0LB---_1LC0LB_1RD0LA_0RC0RD` L the growth of a
whole visit is at most 3 on tails and up to 12 on all words of 14 cells,
while every visit on every word of up to 14 cells ends: there the tails
matter only through the growth they bound.

### 2. Exhaustive tails find a 42-class language where the sample found none [ran]

`tailcert.tail_dfa` reads Nerode rows off a breadth-first sample of 4,000
and 8,000 tails, trusted up to the length where the two agree (L = 5 to
14 on these sides). `exact.py` closes instead: every tail of up to L
cells, by visits and suffixes, until nothing new (L = 34 on
`0LB---_1LC0LB_1RD0LA_0RC0RD` L: 903 tails of 34 cells, seconds). On those
tails `tailcert.nerode` at L = 32 gives no DFA for d up to 10 and the same
**42-class** DFA for every d from 11 to 15, whose language has exactly the
exact counts at every length up to 34. With it, **Extent passes at K = 5,
sim 3** (cost 12,916; also K = 7 and 9). So on this side the tail language
is regular and only bigger than the sample could show: the top window that
the deep part constrains is 11 cells long.

`c/closure.c` (scratch) is the same closure in C (words as 64-bit masks,
up to 60 cells; agrees with the Python closure on five sides at L = 18
and 21). `pipe2.py`: exact tails to L, `nerode` at L - 2 for d = 1, 2, ...,
a DFA kept only if its language has the exact counts at every length up to
L - 2, then Extent and ExtentLex at tailcert's configurations.

- `1LB---_1RC0RB_1LD1RA_0LC0LD` R (the twin, identical tail counts): the
  same 42-class DFA at d = 11 to 15.
- `---0LB_0LC1LC_1RD0LA_1RC0RC` L (sparse, 7 to 18 tails a length up to
  50): **a 42-class DFA at d = 12, Extent passes at K = 5, sim 3** (cost
  34,239).
- `1LA1LB_0LC---_1LA0RD_0RC1RC` R and `0LB---_1LC0RD_0LD1LA_0RB1RB` R
  (sparse, exact to L = 60): Nerode rows give 120 to 150 classes whose
  counts drift from the exact ones past length 40, and do not settle as d
  grows; on the first, the tails are `11 (0111)^a T` with a top `T` whose
  length is bounded by about `a + 4` (`1^10` on top needs `a >= 6`): a
  budget, not a regular language.

### Collatz watch and the prior-art note (coordinator, 2026-12-28) [ran]

Main relayed two things from `universality/prior-art-2026.md`: Yokoyama's
reversible (4, 2) in Lean (potentials from finite automata on the two
half-tapes; none of our 171 left is reversible), and Ligocki's Collatz
machine `1RB1LD_1RC1RB_1LC1LA_0RC0RD` (no halt; `D(3k+1) -> D(5k+6)`,
`D(3k+2) -> D(5k+7)`). Distance from it, as the fewest of the 8
transitions that differ under any state renaming fixing A and either
mirror: 6 or 7 for 17 of the 18 sides of this slice, 4 for
`1LB---_1RC0RB_1LD1RA_0LC0LD` R, which Extent decides (section 2). Nothing
here is near it, and the visit functions seen so far are counters and
spreading transductions, not round maps.

### 3. The first batch, `ExtentTailCBatch` [lean, kernel]

`docket4x2/tailccert.py` is the generator: `closure` (the exhaustive tails,
Python), `tail_dfas` (Nerode rows at L - 2, a DFA kept when its language
has the closure's count at every length), `--search` over tailcert's
configurations, `--emit` into `Generated/ExtentTailC/`, `--proved`. The
certificates are plain Extent certificates, so nothing new in Lean and no
chunk invalidated. Rows: `data/4x2-tailc-pass.tsv`; theorems:
`data/4x2-tailc-proved.tsv`.

| side | group | classes | L, d | K, sim |
|---|---|---|---|---|
| `0LB---_1LC0LB_1RD0LA_0RC0RD` L | AT | 42 | 34, 11 | 5, 3 |
| `1LB---_1RC0RB_1LD1RA_0LC0LD` R | AT | 42 | 34, 11 | 5, 3 |
| `---0LB_0LC1LC_1RD0LA_1RC0RC` L | AT | 42 | 50, 12 | 5, 3 |

`lake build ExtentTailCBatch` under the shared lock: 3 parts (0.4 to 0.75
MB), 54 s wall, 117 CPU-s, peak resident 10.3 GB, the slowest part 53 s.
`#print axioms` on `Generated.ExtentTailC.Part<p>.t<i>_decided`, all three:
`[propext, Quot.sound]`.

Main's hole list moved meanwhile (138 left, the bouncers lane's
`SweepBatch`): `0LB---_1LC0LB_1RD0LA_0RC0RD` is among the 33 it closed, so
two of the three are new. The rank sweep (`bsweep.py`, all 210 holes on
jobe, patterns `-`, `A:.*1[0]1.*`, two-cell windows) has already been tried
on every side of this slice; not rerun here.

### 4. Where the exhaustive tails give no DFA, or one Extent cannot close [ran]

`nfast.py` (scratch): Nerode rows by walking the extensions on top that
stay in the set (the row is closed under dropping top cells), 80 times
faster than enumerating all `2^(d+1)` of them, so d up to L - 8 is cheap.

- No DFA with the exact counts at any d: `---0LB_1RC0LD_1RB0RC_0LC1LA` L
  (L = 44, d to 34), `---1LB_1LC1RD_1LD0LB_1LA0RB` R (L = 46),
  `1LA0LB_0LC---_0RD0RA_1RC0RC` L (L = 40, group T),
  `1LA0LB_1LC0RD_0LA---_0RB1RD` R, `0LB---_1LC0RD_1RD0LD_1LA0RB` R
  (L = 28, 30, d to 20). On the first, the tails are a deep part `D`
  from a sparse set, then any 5 cells on top: `D` is `1111` followed by
  tokens like `011` and `1111` in orders that are not free (at 11 cells
  `1111 011 1111` but not `1111 1111 011`), 1 to 119 of them a length
  up to 35, like the representations a counter passes through.
- A DFA with the exact counts, and Extent's table not closed ("a visit on
  a tail leaves a word that is not one"): `0LA0LB_1LA0RC_1RD---_1RB0RD` R
  (47 classes, d = 19, L = 44) and `1LB---_1LC0RC_0RD0LA_0RB1RB` R (group
  T, 21 classes, d = 15, L = 28), at K = 3, 5 and 7 (K = 9 times out at
  60 s). The second DFA is closed for real: 900 visits from 300 random
  words of its language of 15 to 30 cells all leave words of it
  (`realclosed.py`). So it is the table that loses it: at K = 5 the key
  `C:0110|17` has outcomes in seven classes, most of them dead. A later
  sub-visit is evaluated on every word its abstract word describes, not
  only on those the earlier sub-visit leaves, and the cell written on top
  of such a word makes a non-tail. More K did not help (K = 7, sim 5:
  still not closed, 97 s).

### 5. Category a: the last side wants a measure that only must not rise [ran, hand]

`---0LB_1LC0LC_1LA0RD_1RD1RC` R: the exhaustive tails at L = 20 (266,079
words) give the same 5-class DFA at d = 2 as tailcert's sample, so the
classes were never its problem. Extent, ExtentEsc and ExtentLex (weights
1s, 0s, ext; K = 3 to 7, sim = K) all fail with "a call cycle without net
descent" or the weight rising on a cycle. `chain.py` (scratch) lists, for
visits from D on words whose top is `0 0 1` (top first), the nested
sub-visits from D on words of the same shape: chains of 1 to 6, one cell
deeper each, the word below mostly a cell shorter each time and now and
then the same length (growth 1 before the call), the case the table cannot
tell apart from the pushing word `001 (10111)^k`, where the chain never
ends.

`rep.py` (scratch): Extent's V' with every call edge asked only not to
raise the measure (`pot f + G * B <= pot k + B` in place of `<`, the exact
case likewise). With the 5-class DFA this **passes at K = 3, sim 3** (and
K = 5, 7). It would be sound with a decider that also stops at a nested
repeat (a sub-visit from `(q, W)` opened inside an open visit from
`(q, W)`, `W` the whole word below), by this argument [hand]:

- an infinite visit has an infinite chain of nested open sub-visits (each
  cell's process is finite, `procOK`), each on a tail key that V' covers;
- along it (stratum, `ext W * B + pot`) never rises, so it is constant from
  some point on, and then `ext W` is bounded: finitely many `(q, W)`, so
  two in the chain are equal, a nested repeat;
- a nested repeat never comes back and never halts (the inner visit is the
  outer one again, started later and finishing first).

In Lean the induction would carry the chain since the last strict descent
and fall on (stratum, measure, the pairs `(q, W)` of bounded extent not yet
in the chain). What it costs: `decideByStop` takes a stop test on one
configuration, and a nested repeat is a property of the run's history (the
words below the open visits when they opened), so the decider needs a test
on run prefixes and every `cell_gen`-style lemma a third outcome. Not built.
[open]

The non-strict V' over every open hole (main's `4x2-holes-left.tsv`, 136
machines, both sides; `repsweep.py`, tailcert's DFA and extcert's
candidates, K = 3, 5, 25 s a side) [ran]: two sides pass,
`---0LB_1LC0LC_1LA0RD_1RD1RC` R (5 classes, K = 3) and
`1LB---_0LC0LA_1LA0RD_1RC0RC` R (group A, 9 classes, K = 3). On both,
exactly one call edge holds with equality on a cycle (`tight.py`): a
self-loop after growth 1, on `D:(0,0,1)|1` and on `D:(0,1,0)|5`. Every
non-ending visit on the exhaustive tails of the first side (L = 16,
`pushers.py`) is shown by a nested repeat, on the blank word (an escape)
or on a pushed word `001`, `00110111`, ..., the family `001 (10111)^k`
(top first). The pushed words are an infinite family, so a finite list of
exempt words (ExtentEsc's mechanism at word level) does not cover them,
and the key holds returning words too, so it is not empty either. So the
decider wanted is one whose stop test sees the run so far: stop at step n
if a visit from `(q, W)` opens at depth d' and an open visit from the same
`(q, W)` opened at an earlier step at depth d < d' with the head below d
since. In Lean that is `decideByStop` with a stop test on run prefixes (a
simulation from the start configuration), the shifted-run lemma for the
repeat, and Extent's induction on (stratum, measure, the pairs `(q, W)`
of that extent not yet open above). Two machines would come of it; I did
not build it. [open]

### 6. The exhaustive pipeline on the other T and AT sides [ran]

`sweep.py` on jobe (37 category-d sides, the two a sides, five c sides;
exhaustive tails up to 600,000 words, every Nerode DFA with exact counts,
Extent at K = 3 to 7 with and without weights): no pass. On the d sides
the tail languages are small: all words (3 classes, 13 sides), a
golden-mean-like language with Fibonacci counts (4 classes, 13 sides), a
5-class one (6 sides), so the classes were never what blocks category d.
They fail with "a sub-visit after unbounded growth" (35 of 37): the table
cannot bound how much a first sub-visit grows the word before the second,
whatever the classes. Finer classes will not help there; what would is a
bound on growth carried by the classes (growcert's idea) or a measure
that pays for growth with something the visit spends.
