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
