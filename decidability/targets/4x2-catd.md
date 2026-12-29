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
smaller). The visits are also not linear: the longest crossing sequence of
a visit grows with the word (`catd/cs.py`, 7 at 12 cells, on
`C(1110^k1)`), about quadratic time, so the visit behaviours seen from
above (responses to sequences of queries) are not finite either
(`catd/beh.py`), and a bounded-crossing (Hennie-style) automaton does not
exist here.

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
