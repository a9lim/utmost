# The family `1LA0LB_?LC0RD_?LA---_0RB1RD` (A/AT, hE group)

Lane notes, 2026-12-29 (the "nested" lane of the night; the earlier `4x2-nested.md` content on M1/M2
was a different lane's and lives in main's history under the same name only if merged first; this file
is this lane's). Three holes:

- `1LA0LB_1LC0RD_1LA---_0RB1RD` (A, code 3,757,654,125), "the A member";
- `1LA0LB_0LC0RD_1LA---_0RB1RD` (AT, code 3,746,295,269), "AT1";
- `1LA0LB_1LC0RD_0LA---_0RB1RD` (AT, code 3,757,614,821), "AT2".

Each ranks with the right frontier `ABCD:.*[0]` exempt (`4x2-aside-exempt.tsv`), over the closed set
`A:[0].*`. Scripts in `decidability/docket4x2/nested2/` (`tm.py` simulator, `macro.py` the run rule).
First look in `4x2-bincounter.md` §6.

## 1. The A member: one D visit as a rule on runs [hand, ran]

A: 0 → 1LA, 1 → 0LB. B: 0 → 1LC, 1 → 0RD. C: 0 → 1LA, 1 halts. D: 0 → 0RB, 1 → 1RD.

From `D` on the right blank of a word `w` (blanks beyond): `D 0RB`, `B 1LC`, `C 1LA` write `1 1` and
put `A` on the last cell of `w`. Then:

- **The walk left (A).** On 0, `A` writes 1 and goes on. On a 1 at `c`: it writes 0 and `B` reads
  `c-1`. If that is 1, `B` writes 0 and turns right (**turn**: `1 1 → 0 0`). If it is 0, `B` writes 1
  and `C` reads `c-2`: a 1 halts (`1 0 1`), a 0 becomes 1 and `A` goes on at `c-3`
  (`0 0 1 → 1 1 0`). Running off the left end is the closed set (a `0 0 1` token on blanks included).
  So `A` parses the word right to left into tokens `a = 0` and `b = 001` until a `1 1`.
- **The sweep right (D).** `D` skips 1s; on a 0 it steps to `B`, which on a 1 writes 0 and goes on in
  `D` (`0 1 → 0 0`); on `0 0` it would turn, but what the walk left behind has no `0 0`, so the sweep
  reaches the right blank: the next visit is in `D` (with a `B` visit one step after each `D` visit).
- **Together:** `w = v 1 1 y` (`y` the tokens) becomes `v 0 0 0 g(y) 1` with `g(a) = 1`,
  `g(b) = 1 0 0`.

On runs: write the word as `(gap, run)` pairs. Let `i` be the rightmost run of length ≥ 2. Every gap
right of it must be ≥ 2 (a gap of 1 is `1 0 1`, a halt); with no run ≥ 2 the walk leaves the tape
(closed) unless some gap is 1 (halt). Then `r_i → r_i − 2`, and the gaps `s_i, …, s_{n−1}` right of it
become **runs** `s_i − 1, …, s_{n−1} − 1, 1`, with gaps `3, 2, …, 2`. If `r_i = 2` the run vanishes
and the gap before it absorbs the 3. So gaps turn into runs: the "transposition".

`macro.py`: the rule against the machine on 20,000 random run lists (19,056 next visits, 409 halts,
535 closed): no mismatch [ran].

The neutral pattern is `(2, 1)` (`0 0 1`): `(001)^k` passes through a visit unchanged but for one more
`001` at the end, which is the "unary log" of §6 of the bincounter notes. From `C` on `1^n` the
number of `D` visits is `(4^⌊n/2⌋ − 1)/3` (n ≤ 14) [ran]: each 2 cells of a run quadruple the count.
