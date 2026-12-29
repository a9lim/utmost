# (4, 2): how far the H5 counter parse goes (2026-12-28)

The counters2 lane. The frontier lane closed H5 `---0LB_1LC1RB_0LD1RD_1LA0RB` with an
ordinary rank whose side automata parse the tape into a binary counter's digits
(`4x2-frontier.md` §5, `../docket4x2/h5counter.py`). This lane takes the method to H6
`---1LB_1LA0LC_1LA0RD_1RC1RD`, its sibling `---1LB_1LB0LC_1LA0RD_1RC1RD`, and then the
exempt-rankable holes whose frontier visits grow like a counter's
(`../data/4x2-aside-exempt.tsv`, `../data/4x2-nt-exempt.tsv`).

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean], [open], [dead].
Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/counters2/`.

## Collatz watch

(none met yet)

## Log

### 1. H6 is a lossy counter: the macro rule, exactly [ran, hand]

Scratch `h6macro.py` (macro step on run lists, checked against the simulator on 20,000
random words with `00`s, 0 mismatches), `h6lib.py`, `h6V.py`.

H6 `---1LB_1LA0LC_1LA0RD_1RC1RD`. At a D-visit (D on the blank right of the support) the
tape is runs of 1s `c_1 . c_2 . ... . c_m` with single 0s between them (a `00` is an empty
run). Cell rules: the left pass (A, B, C going left) reads `01 -> 11`, `011 -> 101` and
stops at `111 -> 010`, turning right; A on a 0 halts. The right pass (D, C) moves every
isolated 0 one cell right, and at the blank pair `00` beyond the end writes `11` (the D-
then C-visit) and turns left. In runs, with the carry `k` (1-runs merged so far) going
left from the end (`k = 0` at the frontier, the last run staying 1):

- a run of 1: merges into the run on its left, `k += 1`;
- a run of 2: becomes `2k + 2`, `k = 0`, the carry goes on;
- a run `c >= 3`: becomes `c - 3, 1, 2k + 2` and the right pass runs back to the frontier;
- an empty run, or the left end: halt.

So a run `c = 3j + r` takes `j` turns; then it is spent: `r = 2` leaves a 2 that passes
the carry, `r = 1` a 1 that merges, `r = 0` an empty run that halts (a wall). One D-visit
is one turn. From one run, `V([c, 1]) = 2^floor(c/3)` D-visits: the clean counter is a
binary counter of `floor(c/3)` bits. But a carry over `k` set bits (1-runs) re-encodes
them as a run of `2k + 2`, which has `floor((2k+2)/3)` turns, not `k`, and a wall when
`k = 2 mod 3`: the counter loses capacity as it climbs, and on most tapes the top is never
reached. With `R` any right part, `V([c] + R) = alpha_R 2^floor(c/3) + beta_R` from small
`j` on (alpha in `{0, 1, 2, 4, 8, ...}`; `alpha = 0` for `R = [4], [5], [10], [11]`, so
a lone 5 below the top already caps it).

The right-frontier visit count `V(q, w)` (all four states, head just right of `w`) has
Hankel rank 15 at every split of 16 cells (3/13 .. 13/3: 4, 6, 8, 11, 13, 15, 15, 14,
12, 10, 8): rational, of dimension 15 (H5's, same measure: 16). [ran]

(Scope, from main: H2 `---1LB_0LC0LB_1LA0RD_1RC1RD` has its own lane, `4x2-h2.md`. H2 shares
H6's C and D rows, so the right pass above, every isolated 0 moved one cell right and `11`
written at the end, is H2's too; the left passes differ: H6's B writes 1 on a 0 (`B0 1LA`)
and its tokens are `01`, `011`, `111`, while H2's B erases the 1s it crosses (`B1 0LB`) and
turns on the first 0 (`B0 0LC`). So the run rules above do not carry over to H2 as they are.)

