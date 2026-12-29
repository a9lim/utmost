# (4, 2): an induction on word length that carries its own growth bound (2026-12-28)

One of about ten parallel lanes. The slice: the 17 T/AT sides of category d
(`4x2-catd.md` §4) whose real growth before a later sub-visit is at most 2 on
12 cells, where Extent's table pumps the growth bound around a cycle of keys
(catd §3). The route: an induction on the word's length whose hypothesis
holds the growth bound, so the growth of a first sub-visit comes from the
hypothesis on real words rather than a stored per-key cap.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

(nothing yet)

## Log

### 1. Real growth on longer words: it creeps on most of the 17 [ran]

catd §4 measured on tails of 8, 10 and 12 cells. Measured further (scratch
`ind/surv.py`, `ind/surv2.py`, all tails of each length by the side's tail
DFA, every left-entered state, 200,000 steps a visit, about 30 s a side),
with `g` the most a whole visit grows its word, `gl` the most a first
sub-visit grows it before a later sub-visit, and `gn` the same restricted to
later sub-visits that make a sub-visit of their own (not ones that read their
top cell and come back at once):

| side | g | gl | gn |
|---|---|---|---|
| `---1LB_1RC0LB_0RB0LD_1LA0LD` L | 1 to 11, 2 at 12, 3 at 17, 4 at 21 | 2 at 15, 3 at 20, 4 at 24 | 2 from 16 to 26 |
| `---0LB_1RC0LD_1RB0RB_0LA1LB` L | 3 at 16, 4 at 24 | 3 at 20 | 3 at 20 |
| `---1LB_1LA0LC_1RD0LC_0RC0LA` L | 4 at 18 | 4 at 22 | 4 at 25 |
| `---1LB_0RC1RD_1RB0LC_1LA0LD` R | 3 at 17 | 3 at 19 | 3 at 21 |
| `---1LB_0RC1RD_1RB1RC_1LA0LD` R | 4 at 20 | 4 at 22 | 4 at 22 |
| `---1LB_1RC0LD_0RB1RC_1LA0LB` L | 6 at 21 | 4 at 20 | 4 at 20 |
| `---1LB_1LA1RC_1RD0LC_0RC0LA` L | 8 at 25 | 7 at 21 | 7 at 23 |
| `0LA1LB_1RC0LA_1RB0RD_0RB---` L | 4 at 13 | 4 at 15 | 4 at 15 |
| `1LA0RB_1LC1RA_0LD---_0RA0LC` R | 3 at 12 | 3 at 14 | 2 to 14 |
| `---1LB_1RC0LB_0RB0LD_1LA1LD` L | 4 at 21 | 2 to 26 | 2 to 26 |
| `---0LB_0LC1LC_1RD0LA_1RC0RD` L | 3 at 22 | 2 to 24 (period 3 in n) | 2 |
| `0LA0LB_1RB0RC_0RD---_1LA1RA` R | 2 to 23 | 2 to 23 | 2 |
| `---0LB_1LB0LC_1LA0RD_1RD1RC` R | 2 to 17 | 2 to 17 | 2 |
| `---1LB_1RC1LD_1RD0RB_0LA0LB` L | 2 at 15 to 16 | 2 at 16 | 2 |
| `1LA0RB_1LC1RA_0LD---_0LA0LC` R | 2 to 14 | 2 to 14 | 2 |
| `1LA0RB_1LC1RA_0LD---_1LA0LC` R | 2 to 13 | 2 to 13 | 2 |
| `1LA0LB_0LC---_0RA1RD_1LD0RC` R | 2 to 13 | 2 to 13 | 2 |

(Sides measured only to 13 to 17 cells are the ones with many unresolved
visits, translated cyclers going deeper, which slow the sweep.)

So the premise "real growth at most 2" holds at 12 cells and not beyond on
at least 8 sides: `gl` reaches 3 to 7 by 14 to 24 cells, and on the first
eight of the table even `gn` climbs. Whole-visit growth `g` climbs on 11 of
the 17, `---1LB_1RC0LB_0RB0LD_1LA0LD` L (catd §3's side) among them, where it
goes 1, 2, 3, 4 at 11, 12, 17, 21 cells. A hypothesis "every visit on a tail
of length at most n grows it by at most g" with a constant g is false on
those 11. Where `gl` itself climbs, a later sub-visit runs on a word longer
than its parent's by `gl - 1`, without bound, so no measure of the shape
`ext * B + pot(key)` exists however the growth is bounded: those sides need
a measure on content, not length (catd §2 saw the same on
`1LA0LB_0LC---_0RA1RD_0RD0RC` R).

`---1LB_1RC0LB_0RB0LD_1LA0LD` L by hand [hand, ran]: its visits are
arithmetic in a numeration. Reading a tail (no `00`) as a binary number with
the near end least significant, the tails are the numbers whose binary has no
`00`, and `B` is the successor in that set (1, 2, 3, 5, 6, 7, 10, 11, 13, 14,
15, 21, ...), coming back `C` or `B` along a Sturmian pattern; growth is the
carry past the far end, so `B` grows by at most 1. `A` and `D` are sums of
`B`'s: `A(1v) = K(B(v))`, `D(0v) = K(A(v))`, `D(1v) = flip D(v)` with
`K(B-state, 0w) = (B, 01w)` at once and `K(C-state, 1w) = flip^2 D(w)`, so
`D` is a loop of `D` on the tail of what `A` left; `A` adds 2 in rank except
on some words, where it adds more (rank 14 to 28, 25 to 46, 61 to 125;
`ind/rank.py`). The growth that climbs is that of `A` when it comes back in
`B`, after which the later sub-visit `B(0w)` comes back at once, so on this
side the climbing `gl` is harmless for termination and `gn` stays 2.

### 2. Which sides have an extent measure on their real calls at all [ran]

Before asking how to *prove* a growth bound, whether any measure of
Extent's shape fits the real visits: `ind/realcyc.py` builds the real key
graph, keys `(state, full key at precision K)` with the side's tail DFA, an
edge from a visit's key to each of its sub-visits' keys weighted `1 - g`
(`g` the most the word below grew before that sub-visit, over every tail up
to N cells), edges onto exact keys of extent at most `sim = K` dropped as
simulated. A potential with `ext * B + pot` falling on every edge exists
(for B large) iff every cycle has weight at least 1; Extent's strict check
needs that, the repeat lane's `ExtentRep` (calls asked only for `<=`, with a
stop at a nested repeat) needs only no cycle of negative weight. Strata are
the graph's components, so edges between components cost nothing. Marks
per K = 3, 5, 7: `.` a measure exists, `0` only zero-weight cycles (enough
for ExtentRep), `x` a negative cycle (`ind/realcyc17.out`):

| side | real key graph |
|---|---|
| `0LA0LB_1RB0RC_0RD---_1LA1RA` R | `...` to N = 22 |
| `---0LB_0LC1LC_1RD0LA_1RC0RD` L | `...` to N = 24 |
| `---1LB_1RC1LD_1RD0RB_0LA0LB` L | `...` to N = 14 |
| `---1LB_0RC1RD_1RB1RC_1LA0LD` R | `...` to N = 20, `00.` at 22 |
| `---0LB_1LB0LC_1LA0RD_1RD1RC` R | `...` to 14, `00.` at 16 |
| `---1LB_1RC0LB_0RB0LD_1LA1LD` L | `xx0` to N = 26 |
| `1LA0RB_1LC1RA_0LD---_0LA0LC` R | `xx0` to N = 14 |
| `1LA0LB_0LC---_0RA1RD_1LD0RC` R | `000` at N = 12 |
| `1LA0RB_1LC1RA_0LD---_0RA0LC` R | `x00` at N = 12 |
| `1LA0RB_1LC1RA_0LD---_1LA0LC` R | `xx.` at N = 12 |
| `---1LB_1RC0LB_0RB0LD_1LA0LD` L | `...` to 14, `000` at 18 to 20, `xxx` from 22 |
| `---1LB_0RC1RD_1RB0LC_1LA0LD` R | `000` 14 to 20, `xxx` at 22 |
| `---1LB_1RC0LD_0RB1RC_1LA0LB` L | `xxx` from 14 |
| `0LA1LB_1RC0LA_1RB0RD_0RB---` L | `xxx` at 14 |
| `---0LB_1RC0LD_1RB0RB_0LA1LB` L | `xxx` from 16 |
| `---1LB_1LA0LC_1RD0LC_0RC0LA` L | `xxx` from 16 |
| `---1LB_1LA1RC_1RD0LC_0RC0LA` L | `xxx` from 18 |

The last seven have a negative cycle at every K up to 7 once N is large
enough, and the cycles carry the growth that climbs in §1 (on
`---1LB_1RC0LB_0RB0LD_1LA0LD` L: `D:010|1 -g2-> D:101|2 -g0-> D:010|1` at
N = 18, the same with g3 at 22 and g4 at 26, where the later `D` is on 23
cells after `A` grew 21 by 3, and that `D` halts at the far end). At K = 9
to 13 some of the `x` turn `0` or `.` (M1 `0` at K = 11, 13 and N = 24), but
with K that close to N most keys are exact and the test is weak; since the
growth on those cycles climbs with N, the reading I'd give is that no finite
K holds on them, not that a larger one does. Those seven need a measure on
content, not extent.

On the rest, the obstacle is only that the certificate cannot know the real
growth, which is what this lane was for.

### 3. The induction's step is the table's step, and the real table is not closed [hand, ran]

**The argument.** Take the hypothesis in its most general per-key form,
H(n): every visit from `q` on a tail of length below `n` with full key `k`
halts, escapes, or comes back with an outcome `(r, a', g)` from a finite
list `O(q, k)`, its word grown by at most `g`. The step at length `n` reads
the cell process of the top cell. Its first sub-visit is on the tail, of
length `n - 1`, so H(n) gives it. A later sub-visit after the word below
grew by `g1 >= 1` is on a word of `n - 1 + g1 >= n` cells, outside H(n), so
the step needs a bound there too: either a per-key list good at every length
(a table), or an unfolding of that sub-visit's own cell process down to words
of fewer than `n` cells, where H(n) applies again. Either way the parent's
growth comes out as `g1 + g2 + ...` with each `g_i` read off a per-key list,
and the step closes only if that sum is in the parent's list. That is
`keyOK`. Unfolding reads the same cell processes the table's closure does,
one key at a time, so it adds nothing. So the lists of any such H must be a
table closed under `keyOK`, and the least closed table is extcert's
fixpoint, which hits the cap on all 17 (catd §3, §6). An induction on length
with a growth hypothesis per key (a constant g is the case of one list
entry for everything) proves nothing about growth that Extent's table does
not. What the brief hoped would be different, "the hypothesis is stated
about real words", holds for the first sub-visit, but the second sub-visit
is the one the hypothesis cannot reach, and its bound is again a
worst case over a class.

Hypotheses on short *sequences* of visits ("any two consecutive visits on a
tail of length below `n` grow it by at most g in all") do not close either:
the sub-visits of a sequence of `s` visits on `x :: u` are a sequence of up
to `s * F` visits on `u` (F the most sub-visits a cell process makes), so the
step needs ever longer sequences, and a bound for sequences of every length
from the blank word would make the closure of the blank word under visits
finite, which the infinite tail languages (catd §1) rule out.

**The check.** `ind/realclosed.py` replaces extcert's table by the *real*
outcomes of every key, `(r, full key of the word left, real growth)` over
every tail up to N cells, and reads each key's cell process through it once.
If the real per-key bounds were inductive, nothing would come out above the
real growth. On `0LA0LB_1RB0RC_0RD---_1LA1RA` R, where §2 says a measure
exists on the real calls and every key's real growth is at most 2:

- K = 3, N = 13: `B:|1`, `B:1|1`, `B:10|1` come out at 4 (3 of 53 keys).
- K = 5, N = 14: 10 of 221 keys at 4 (`B` and `D` keys).
- K = 7, N = 15: 16 of 899 keys at 4.

The same on every one of the 6 sides whose whole-visit growth stays
bounded in §1 (K = 3, N = 12 to 14): `---1LB_1RC1LD_1RD0RB_0LA0LB` L (6 of 44
keys at 2 against a real 1), `---0LB_1LB0LC_1LA0RD_1RD1RC` R (9 of 47, `C:11|1`
at 2 against 1), `1LA0RB_1LC1RA_0LD---_0LA0LC` R and
`1LA0RB_1LC1RA_0LD---_1LA0LC` R (4 keys each, `B:111|1` at 4 against 2),
`1LA0LB_0LC---_0RA1RD_1LD0RC` R (4 of 42, `D:10|1` at 1 against 0), and on
`---0LB_0LC1LC_1RD0LA_1RC0RD` L (K = 3, 5: `B:|1`, `B:1|1`, `B:11|4`, ... at
4 against a real 2). So the pumping is not a long cycle that a
finer key might break: one step of the cell process, with the true per-key
bounds, already adds two growths that never happen together.

On `0LA0LB_1RB0RC_0RD---_1LA1RA` R the pair is `B` on `10...`: it visits `C`
on `0...`, then (the cell holding 0, state `B`) `B` on what `C` left. Over
all tails of up to 12 cells (`ind/pairs2.py`): `C` grows 0 and `B` grows 0,
1 or 2; `C` grows 1 or 2 and `B` grows 0; never both. `C` grows 2 when its
chain reaches the far end in `C` (`C` on the blank word leaves `01`);
whether the later `B` reaches the far end depends on where in the middle
`C`'s chain stopped and what it wrote there, which is the position the
toprun lane named in its §5. Far-end windows (`ind/fartry.py`: the tail DFA
times the last j cells, j = 2 to 5, K = 3 and 5) fail on this side exactly
as Extent does, as toprun §5 found for j up to 4 on 16 other sides.

**`0LA0LB_1RB0RC_0RD---_1LA1RA` R by hand** [hand, ran]: mirrored
(`0RA0RB_1LB0LC_0LD---_1RA1LA`), `A` is one step (`A(xu) = (A or B, 0u)`),
and with `c0`, `c1` the continuations at a cell holding 0 or 1 (`c0(A, w) =
(A, 0w)`, `c0(B, w) = c1(B(w))`, `c1(A, w) = (B, 0w)`, `c1(B, w) =
c0(C(w))`): `B(0u) = c1(B(u))`, `B(1u) = c0(C(u))`, `C(0u) = c0(D(u))`,
`C(1u)` halts, `D(0u) = (A, 1u)`, `D(10u) = (B, 00u)`, `D(11u) =
c0(c0(D(u)))`; on the blank word `B` escapes, `C` leaves `01`, `D` leaves
`1`. Read as binary with the near end least significant, `D` coming back `A`
is the successor and `C` adds 2 on most words; `B(1u)` adds 3. So this side
is a counter whose visits add small constants with carries; growth is a carry
off the far end, and a cell's alternation `c0`/`c1` between `B` and `C`
visits continues until one comes back `A`, which is why one cell can see two
carries' worth of visits but only one carry reaches the end.

Nothing Collatz-like on either hand-worked side: both are counters (§1's
`B` is the successor in the no-`00` numeration).

### 4. Answers, and where the lane stops [open]

1. **The statement.** No hypothesis of the asked shape goes through on any
   of the 17. A constant g is false on the 11 where whole-visit growth
   climbs (§1); on the other 6 it is true as far as measured, and so is a
   per-key bound, but neither is inductive: the true per-key bounds read
   through one cell process add two growths that never coincide (§3), and
   an induction on length gets no further than the table does, since its
   later sub-visits are on words longer than the parent's. What a
   hypothesis that closes would have to say is relational: after a first
   sub-visit that grew the word by `g1`, the next sub-visit grows it by at
   most `g - g1`. On `0LA0LB_1RB0RC_0RD---_1LA1RA` R the fact behind it is
   where the first sub-visit's chain stopped in the middle of the word.
2. **A finite check?** The per-key form is finite, and it is exactly
   `keyOK`. The relational form is finite only if the property "the next
   visit from q grows this word by at most h" is carried by finitely many
   classes of the words a growing visit leaves. The toprun lane's learner
   found the growth congruence not finite on its sides (§5 there); far-end
   windows fail here (§3). Keys for the second sub-visit that remember what
   the first left are the repeat lane's item 2, so I've left that to them.
3. **The Lean family.** Not built: the only form of the induction that is a
   finite per-class check is Extent's own table, so a module for it would
   pass exactly what `Extent` passes. No batch, and nothing to run over the
   holes.

For the repeat lane and anyone after: §2's real key graph is a cheap filter
(seconds a side) for whether a more precise table could ever close a side.
Seven of the 17 fail it at every K up to 7, so a table remembering the first
sub-visit's output would still need a new measure there. Of the ten that pass,
`0LA0LB_1RB0RC_0RD---_1LA1RA` R and `---0LB_0LC1LC_1RD0LA_1RC0RD` L are the
cleanest (a strict measure at K = 3 to 22 and 24 cells, real growth at most
2). The second also has the smallest crossing sequences of the 34 (`ind/cs.py`, counting halts,
escapes and unresolved visits too: 3 up to 12 cells, 4 from 13 to 22, so
perhaps bounded), the one side where catd §2's route by crossing behaviours
might still be open.

Probe sources: `decidability/docket4x2/ind/` (`vis.py` a fast visit
simulator, `surv.py`/`surv2.py` §1, `realcyc*.py` §2, `realclosed.py` §3,
`fartry.py`, `pairs2.py`, `rank.py`, `sem.py`, `cs.py`; outputs
`surv17.out`, `surv17b.out`, `realcyc17.out`). They read the tail DFAs from
`../catd/dfas.tsv`.
