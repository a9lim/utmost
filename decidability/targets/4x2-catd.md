# (4, 2): category d, the T sides (2026-12-28)

One of about ten parallel lanes. The slice: the sides of category d in
`../data/4x2-toprun-open.tsv` (a tail DFA exists, Extent and ExtentLex fail
with it; `4x2-toprun.md` section 10) whose machines are still holes in
`../data/4x2-holes-left.tsv`: 37 of the 41 (8 of group T, 29 of group AT;
for an AT machine the walks lane works the A side, so either closes it).
`4x2-counters.md` sections 1 and 2 found them not counters (visit times
linear) and the failure one of growth precision in the table.

Scratch: the session scratchpad, `catd/` (`sides37.tsv`: machine, side,
group, tail-DFA classes, the toprun verdict).

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

(nothing yet)

## Log

### 1. The tail languages, exhaustively: the small DFAs were already right [ran]

The tails lane's exhaustive closure (`tailc/c/closure.c`, copied to
`catd/tc/`: the least set of words of up to L cells holding the blank word,
closed under visits and suffixes) on the 37 sides at L = 18
(`catd/tc/counts18.txt`). Counts of tails by length:

- **every word** (2^(n-1) at n): 13 sides, among them all 8 of group T but
  `---0LB_1RC1RD_0RC1RB_1LA0LD` L. There DFA2 is the tail language and the
  3-class DFA of `4x2-toprun-open.tsv` is DFA2 with an unused dead class.
- **no `00`** (Fibonacci counts): 14 sides (and `---1LB_0LC0LB_1LA0RD_1RC1RD`
  R, shifted by one), the 4-class DFA exactly.
- **no `000`** (tribonacci): 3 sides, the 5-class DFA exactly.
- `a(n) = a(n-1) + a(n-3)`: 3 sides, the 5-class DFA.
- `1LB---_1LC0LA_1LB0RD_0RB1RC` R (1 1 2 4 8 16 24 40 64 104 ..., 7 classes)
  and `---0LB_1RC1RD_0RC1RB_1LA0LD` L (1 1 2 3 4 6 8 11 15 21 30 43 ..., 14
  classes).
- sparse: `0LB---_0LC1LA_1RD0LA_0RC0RD` L (1 to 6 tails a length up to 40)
  and `1LA0LB_0LC0RD_1LA---_0RB1RD` R (slow growth, 468 at 40). On both the
  tails pipeline (`pipe3.py`, Nerode rows at L - 2 for d up to 30 and 26)
  finds no DFA with the exact counts: no small regular language here.

So the BFS sample (`taildfa.py`, L = 5 to 13 where two samples agree) had
found the real languages after all, at least where they are small; on the
dense sides the sample looked sparse only because breadth first reaches few
long tails (205 of 512 at 10 cells on `1LA0LB_0LC---_0RA1RD_0RD0RC` R,
where every word is a tail). The classes are not what is missing on any of
the 35 non-sparse sides.

(Main relayed meanwhile that the tails lane's §6 ran the same exhaustive
pipeline over the 37 and found the same three small languages, and no
pass with Extent at K = 3 to 7. Agreed; nothing more to get from classes
that are the tail language.)

### 2. `1LA0LB_0LC---_0RA1RD_0RD0RC` R by hand: growth with no bound, so no extent measure [hand, ran]

Mirrored (visits go left): `A0 1RA, A1 0RB, B0 0RC, B1 halt, C0 0LA, C1 1LD,
D0 0LD, D1 0LC`; every word is a tail. Visit functions: `A(0x) = (A, 1x)`,
`A(1x) = (B, 0x)`; `C(0x)` asks `A(x)` and comes back `A` with `1 1 x'` or
`C` with `0 0 x'`; `C(1x)` asks `D(x)`, and asks again while `D` comes back
in `C`; `D` runs down a block of 0s to the first 1, writes 0 and asks `C`
below it. `C(1x)` makes at most two sub-visits: the second only when
`x = 1 1 y` and `C(1y)` came back `B`, and it is `D(0 0 y'')` with `0 y''`
what `C(1y)` left. Extent fails at every K and every cap (8 and 16 too) on
exactly that edge: `C:111|1 -> D:001|1` (`catd/why.py`).

The growth there is real and has no bound: `C(1 (1111000)^k 1111001)` grows
by `6 + 2k` (`catd/fam.py`); each `000` block is spread into `011` digits.
After the second sub-visit's chain runs down `0 0 y''` and the 1s on top of
`y''`, it asks `C` on a word as long as the parent's or longer
(`C(111111)` asks `C(110111)`), so ext falls on no cycle through the edge
and no potential over K-cell keys pays for it: on this side no extent
certificate exists, whatever the classes, K or cap. What falls is the
content: `111111` to `110111` (fewer 1s on top, the word read from the top
smaller). The longest crossing sequence of a visit grows with the word
(`catd/cs.py`: 1, 1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7 for 1 to 14 cells,
the worst `C(1110^k1)`), so a description of each visit by its responses
to a bounded number of crossings, which would need no measure at all
(Hennie's bounded crossing sequences), does not exist here. On §3's side
the same holds (8 at 15 cells), and the number of such behaviours with 2
or 3 crossings is still rising at 13 cells (`catd/beh.py`: 49, 57, 63, 68
and 108, 145, 187, 234 at 10 to 13 cells; with 1 crossing, 10).

### 3. `---1LB_1RC0LB_0RB0LD_1LA0LD` L: small real growth, and the table pumps it [ran]

Tails: no `00`. Real growth of a whole visit is at most 2 on every tail up
to 14 cells, and before a later sub-visit at most 1. Extent fails at K = 3,
5, 7 with the tail DFA, and with a 6-class product of it and "alternating
from the far end" (the words `B` leaves when it grows, `(01)^k`): the
table's growth on `D:|l`, `A:|l` and every key below K is the cap, at cap
4 and at cap 12 (`catd/realtab.py`: real 1 or 2 on the same keys, table 4
or 12). The pumping cycle (`catd/deriv.py`) is `D(0x)` asking `A(x)` and
then `B` or `D` on what it left, and `A(1y)` asking `B(y)` and then `B` or
`D`: the table adds the second sub-visit's growth to the first's, and the
key of the second covers every word of its class, not the ones the first
leaves. In reality both do grow on some words (`catd/pairs.py`: `D` on
`010101110111`, the first grows 1 and so does the second), so the bound
is not "one growth per cell process" either; nor is it set by the far end
(windows of 4 that a growing visit leaves can grow again, `catd/farend.py`).

A weight does fall on the real edges: with `x` on top of `y` weighing `10`
1, `01` 2, `11` 2 (and `1$`, `00` anything), every later sub-visit on a
tail up to 13 cells is on a word no heavier than its parent's, 625 of 634
strictly (`catd/wedge.py`). So (weight, ext) is a measure for the real
calls. ExtentLex with that weight still fails at K = 3, 5, 7 ("the weight
may rise on a cycle", `catd/lexwhy.py`): the table's bound on the weight
change of `A:10|1` is none, pumped by the same cycle. Real weight changes
of whole visits are 1 to 3 on 14 cells and creep up with the length
(`catd/wvis.py`).

So on this side the obstacle is exactly the one the tails lane names: the
table composes the effects of a cell's sub-visits by adding them, and on
these machines a key that is visited twice in one cell process, both times
with the effect positive, sits on a cycle of the key graph. Any quantity a
visit on the blank word raises (ext, or a weight, since a cell written on
the blank word weighs something unless it weighs nothing) is pumped.

### 4. All 34 sides with a DFA: real growth is small, and visits are not linear [ran]

`catd/survey.py`: for every tail word of n cells (the tail DFA of
`catd/dfas.tsv`, the toprun lane's) and every left-entered state, one visit
of up to 50,000 steps. Entries are `g/gl/cs/un`: the most a whole visit
grows the word, the most a first sub-visit grows it before a later one
(what Extent caps), the longest crossing sequence of the visit (head
crossings of one boundary downward), and the visits unresolved at 50,000
steps. Sorted by `gl` at 12 cells. The two sparse sides
(`0LB---_0LC1LA_1RD0LA_0RC0RD` L, `1LA0LB_0LC0RD_1LA---_0RB1RD` R) have no DFA
and are not here, nor is `---0LB_1RC0LD_1RB0RB_0LA1LB`'s duplicate row.

| side | group | n = 8 | 10 | 12 |
|---|---|---|---|---|
| `---1LB_1RC1LD_1RD0RB_0LA0LB` L | AT | 1/1/4/14 | 1/1/7/30 | 1/1/7/73 |
| `---1LB_1RC0LB_0RB0LD_1LA0LD` L | AT | 1/1/3/0 | 1/1/4/0 | 2/1/5/0 |
| `---0LB_1LB0LC_1LA0RD_1RD1RC` R | AT | 1/1/4/5 | 2/1/5/14 | 2/1/6/39 |
| `---0LB_1RC0LD_1RB0RB_0LA1LB` L | AT | 2/1/5/0 | 2/2/9/0 | 2/2/11/0 |
| `---1LB_1LA0LC_1RD0LC_0RC0LA` L | AT | 2/2/8/0 | 2/2/10/0 | 2/2/11/0 |
| `---1LB_1RC0LB_0RB0LD_1LA1LD` L | AT | 2/2/8/0 | 2/2/10/0 | 2/2/11/0 |
| `0LA1LB_1RC0LA_1RB0RD_0RB---` L | AT | 2/0/4/9 | 2/2/4/26 | 2/2/8/85 |
| `---0LB_0LC1LC_1RD0LA_1RC0RD` L | AT | 2/0/2/2 | 2/1/2/5 | 2/2/2/10 |
| `---1LB_0RC1RD_1RB0LC_1LA0LD` R | T | 1/1/4/0 | 2/1/6/0 | 2/2/7/0 |
| `---1LB_0RC1RD_1RB1RC_1LA0LD` R | T | 2/2/4/0 | 2/2/5/0 | 2/2/6/0 |
| `0LA0LB_1RB0RC_0RD---_1LA1RA` R | T | 2/2/5/0 | 2/2/5/0 | 2/2/7/0 |
| `1LA0RB_1LC1RA_0LD---_0LA0LC` R | AT | 2/2/5/15 | 2/2/6/47 | 2/2/9/153 |
| `---1LB_1RC0LD_0RB1RC_1LA0LB` L | AT | 2/1/4/0 | 2/2/4/4 | 2/2/7/6 |
| `1LA0RB_1LC1RA_0LD---_1LA0LC` R | AT | 2/1/5/18 | 2/2/6/63 | 2/2/7/232 |
| `1LA0LB_0LC---_0RA1RD_1LD0RC` R | T | 2/2/4/32 | 2/2/6/112 | 2/2/7/396 |
| `1LA0RB_1LC1RA_0LD---_0RA0LC` R | AT | 1/1/4/20 | 2/1/8/70 | 3/2/13/250 |
| `---1LB_1LA1RC_1RD0LC_0RC0LA` L | AT | 1/1/8/0 | 1/1/10/0 | 4/2/23/0 |
| `---0LB_1RC1RD_0RC1RB_1LA0LD` L | T | 3/2/8/0 | 3/3/10/0 | 3/3/11/0 |
| `---1LB_0LA1RC_1RD0LC_0RC1LA` L | AT | 1/1/6/0 | 2/2/10/0 | 3/3/18/0 |
| `1LA0LB_1RC0LA_0RD1RA_1RB---` L | AT | 2/2/8/0 | 2/2/9/0 | 3/3/9/0 |
| `---1LB_1LA1LC_1RD0LC_0RC0LA` L | AT | 3/3/10/0 | 3/3/12/0 | 5/3/15/0 |
| `1LB---_1LC0RD_0LB1LA_1RB0RB` R | AT | 3/0/3/10 | 3/3/3/27 | 6/3/7/68 |
| `---0LB_1RC0LD_0RB1RB_1LB0LA` L | AT | 7/0/5/0 | 7/1/7/0 | 7/3/7/0 |
| `---1LB_1LC0RD_1LA0LC_1RD1RB` R | AT | 2/2/4/0 | 4/2/6/0 | 4/4/7/0 |
| `---1LB_0LC0LB_1LA0RD_1RC1RD` R | AT | 4/4/4/0 | 6/4/8/0 | 6/4/8/0 |
| `0LB---_0RC0LD_1RB0LA_1LB0LC` L | AT | 4/3/6/0 | 5/4/7/0 | 6/4/11/0 |
| `1LA0LB_0LC---_1LA0RD_0RD1RC` R | AT | 4/2/4/0 | 4/2/4/0 | 6/4/7/0 |
| `1LB---_0RC0LD_1RB0LA_0LC0RC` L | T | 4/2/5/7 | 6/4/5/16 | 6/4/7/42 |
| `0LA0LB_1RB0RC_0RD---_1LA0RB` R | T | 8/2/5/0 | 8/4/5/0 | 10/4/8/0 |
| `1LA0LB_0LC---_0RA1RD_0RD0RC` R | T | 6/6/5/0 | 6/6/6/0 | 6/6/7/0 |
| `---1LB_1RC0LD_0RB0LD_1LA0LB` L | AT | 7/3/8/2 | 7/6/14/3 | 7/7/14/9 |
| `0LB---_1LC1RD_1LA0RD_1RB0RC` R | AT | 7/5/7/0 | 8/8/9/0 | 8/8/9/0 |
| `---1LB_1LC0RD_0LC1LA_0RB1RD` R | AT | 6/4/4/0 | 8/4/8/0 | 10/8/16/0 |
| `0LA1LB_1LA0RC_0RD1RC_0RB---` R | AT | 15/12/16/0 | 18/15/32/0 | 21/18/64/0 |

Reading it:
- On 17 of the 34, `gl` is at most 2 on 12 cells (on 3, at most 1), so the
  real growth Extent needs to bound is tiny. The table caps it anyway (§3): on every
  one, the failing edge is a later sub-visit whose key the table gives
  growth equal to the cap, whatever the cap.
- The crossing sequences grow from 8 to 12 cells on all but one
  (`---0LB_0LC1LC_1RD0LA_1RC0RD` L, 2 throughout). On
  `0LA1LB_1LA0RC_0RD1RC_0RB---` R they double every two cells (16, 32, 64),
  `C(1^n)` leaves `1^n 0^(3n/2+2) 1`, and `gl` is 1.5n, so that side is out
  of any capped-growth family by its shape. Growing crossing sequences rule
  out describing each visit by its responses to a fixed number of
  crossings, the measure-free route of §2 (`catd/beh.py`), on all but the
  one side.
- The unresolved visits are not new: run to 2,000,000 steps
  (`catd/unres.py`), each of the 16 checked (4 on each of 4 sides) is a translated cycler going deeper
  at speed 1/3 to 1/8 (`C(100000011)` on `1LA0LB_0LC---_0RA1RD_1LD0RC` R
  is at depth 333,335 after 10^6 steps), which Extent's cycler window
  already treats as an escape.
- Collatz watch: nothing. The visits are carries, spreading (`000` to
  `011`), and bounces; no residue-class map, and nothing that halts or not
  by a residue.

### 5. Three measures that pay for growth, tried on real visits [ran, dead]

1. **ExtentEsc with the tail DFA and a wide cycler window** (`catd/escsweep.py`,
   window 20 and 8, K = 3, 5, 7, sim K, weights none/zeros/ones with and
   without `vw`): the first four sides fail exactly as Extent does, at the
   growth edge (3) or with "a visit on a tail leaves a word" outside R (1,
   `---0LB_1RC1RD_0RC1RB_1LA0LD` L, whose counts 1 1 2 3 4 6 8 11 the DFA
   matches only up to 18 cells). Stopped there: the exemption is for keys
   that never come back, and these keys do come back.
2. **A weight on real later edges** (`catd/wedge.py`): on
   `---1LB_1RC0LB_0RB0LD_1LA0LD` L a weight that no later sub-visit raises
   exists (§3), but ExtentLex cannot prove it, the table's bound on a
   visit's weight change being pumped by the same cycle. On
   `1LA0LB_0LC---_0RA1RD_0RD0RC` R no pattern weight (0 to 2 on each of
   `1$`, `00`, `10`, `01`, `11`) is never raised by a later sub-visit
   except the constant one, `1$` alone.
3. **A budget** (`catd/lpc.py`), the shape that would make (2) provable:
   a weight `mu` (a cell `x` on top of the next j cells), a budget `c[q, r]`
   of either sign bounding `mu(out) - mu(in)` of every visit `q -> r`,
   inductive at every top cell (the change of the top cell plus the
   sub-visits' budgets at most the visit's), and `mu + h[q]` falling from
   a visit to each sub-visit with the later ones bounded through the
   budgets. Negative budgets are what would let a cycle of keys stop
   pumping. On real visits of up to 11 cells it is infeasible for j = 1
   to 3 on both `---1LB_1RC0LB_0RB0LD_1LA0LD` L and
   `---1LB_0RC1RD_1RB0LC_1LA0LD` R. With the budget keyed by the input's top
   two cells it is feasible on the first side up to 11 cells and infeasible
   from 13 on; at 14 cells it is infeasible for key lengths 2 to 4 and
   j = 1, 2, 4. The weight change of a whole visit `q -> r` with given
   top cells is not bounded: it creeps up with the length (`catd/wvis.py`:
   `D -> B` and `D -> C` reach 3 at 12 cells under the §3 weight).

So no additive potential on windows, with finite-state budgets, pays for the
growth here; what bounds the real growth (at most 2 before a later sub-visit,
on most of these sides) is a correlation between the first sub-visit's
effect and the second's that no per-key bound holds.

### 6. Where the lane stops [open]

No closures; no batch. All 37 are still holes in main's
`4x2-holes-left.tsv` (134). The findings, which agree with tails.md §6 and
sharpen it:

- The tail DFAs are exact (§1), so the classes are not what is missing.
- On `1LA0LB_0LC---_0RA1RD_0RD0RC` R (§2, by hand) and
  `0LA1LB_1LA0RC_0RD1RC_0RB---` R (1.5n), real growth before a later
  sub-visit is unbounded, and the sides whose `gl` still climbs at 12 cells
  in §4 may join them. So no family of Extent's shape (a measure
  of extent plus a potential over K-cell keys) exists for them, whatever
  the classes, K or cap. Their visits fall in content (fewer 1s on top), not
  in length.
- On the 17 with real `gl` at most 2, the table pumps growth along a cycle
  of keys where a cell makes two sub-visits that can both grow. A family that
  takes them needs a relational fact: after a first sub-visit that grew,
  what the second can do. Per-key bounds (caps, budgets of either sign,
  additive weights) do not carry it (§5). What might: keys for the second
  sub-visit that remember the first's growth exactly (the image of a
  growing visit, which looked regular and sparse on side 2, `catd/img.py`,
  though a Nerode learner on those images came out inconsistent), or an
  induction on the word's length whose hypothesis includes the growth
  bound itself.
- Crossing sequences grow on 33 of the 34, so a bounded crossing-sequence
  description is out there.

Probe sources are in `decidability/docket4x2/catd/` (repointed from the
scratchpad; `dfas.tsv` is the toprun lane's tail DFAs, `sides.tsv` the 37
with their verdicts, `survey.out` the §4 table's data).
