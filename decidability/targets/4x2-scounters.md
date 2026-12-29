# (4, 2): the S-counters M1, M3 to M7, by hand (2026-12-29)

One of about seven parallel lanes. The slice: six of the seven T-side counters
of `4x2-content.md` §1, all group AT with the counter on the left (deeper is
`L`; tails with no `00`, M4 with no `000`):

| # | machine | exempt rank (`4x2-aside-exempt.tsv`) |
|---|---|---|
| M1 | `---1LB_1RC0LB_0RB0LD_1LA0LD` | left frontier exempt: rank |
| M3 | `---1LB_1RC0LD_0RB1RC_1LA0LB` | none (335 / 33 / 33 left) |
| M4 | `0LA1LB_1RC0LA_1RB0RD_0RB---` | left frontier exempt: rank |
| M5 | `---0LB_1RC0LD_1RB0RB_0LA1LB` | left frontier exempt: rank |
| M6 | `---1LB_1LA0LC_1RD0LC_0RC0LA` | left frontier exempt: rank |
| M7 | `---1LB_1LA1RC_1RD0LC_0RC0LA` | left frontier exempt: rank |

M2 is the m2chain lane's (`4x2-tcounters.md`). Probes in
`../docket4x2/scounters/`.

Marks: [ran] measured, [hand] by inspection or argument, [lean] in Lean,
[open], [dead].

## Collatz watch

Nothing Collatz-like so far.

## Log

### 1. The lex lemma holds on all six, by the table [hand, ran]

`lexprobe.py SPEC L N dn` simulates a left visit cell by cell and snapshots
the tail at every turn from moving deeper to moving near-ward (a `dn` turn),
then compares consecutive snapshots at their nearest differing cell. On every
word to 12 cells, every visit state, all six machines: every such change is
`1 -> 0` (M1 A 2,994, D 3,867; M3 A 1,018, B 987, D 1,628; M4 A 14,970,
B 7,652; M5 A 69, B 174, D 390; M6 A 3,602, B 2,619; M7 A 2,549, B 3,120;
the remaining visit state of each is the successor and has no round). With
snapshots at the other turn (`nd`), M1, M4 and M5 are still all `1 -> 0`,
while M3, M6 and M7 mix.

**Why [hand].** Between two consecutive `dn` turns the head sweeps near-ward
to some cell `p`, turns there (an `nd` turn) and sweeps deeper to the next
`dn` turn. Nothing nearer than `p` is touched and `p` is touched once, so the
round's nearest change is the write of the `nd`-turning transition at `p`.
An `nd` turn is a deep-moving (`L`) transition of a state entered by a
near-ward (`R`) move. On the six they are:

- M1: `B1 -> 0LB`, `C1 -> 0LD` (R-entered: `B`, `C`);
- M3: `B1 -> 0LD` (`C` never turns: `C0 -> 0RB`, `C1 -> 1RC`);
- M4: `B1 -> 0LA` (`C`, `D` only move right or halt);
- M5: `B1 -> 0LD` (`C` only moves right);
- M6: `C1 -> 0LC`, `D1 -> 0LA`;
- M7: `C1 -> 0LC`, `D1 -> 0LA`.

Every one rewrites a 1 as 0. So **the tail, read near end first with 1 above
0, falls strictly at every round**, and a visit whose tail stays within `G`
cells has fewer than `2^(G+1)` rounds of at most `2G + 2` steps each: it
ends (comes back or halts) unless its growth is unbounded. (On M2, mirrored,
the one `nd` turn writes 0 -> 1 and the order is the other one, which is
`4x2-tcounters.md` §3.)

This is a table fact, so it costs nothing in Lean beyond the visit's own
definition. It says no more than the cell-process argument the content and
nested lanes already had (each cell process makes boundedly many sub-visits,
so an infinite visit tree has unbounded depth, by König); either way a left
visit runs for ever iff its tail grows without bound, and the whole question
is the growth.

### 2. The whole machine is a run of left visits, each paid for by a 1 on the right [hand]

On all six the right side is a plain sweep. Its transitions (`R` moves, and
the left turns of the states they enter):

- M1: `B0 -> 1RC`, `C0 -> 0RB`; turns `B1 -> 0LB`, `C1 -> 0LD`.
- M3: `B0 -> 1RC`, `C0 -> 0RB`, `C1 -> 1RC`; turn `B1 -> 0LD`.
- M4: `B0 -> 1RC`, `C0 -> 1RB`, `C1 -> 0RD`, `D0 -> 0RB`; turn `B1 -> 0LA`, halt `D1`.
- M5: `B0 -> 1RC`, `C0 -> 1RB`, `C1 -> 0RB`; turn `B1 -> 0LD`.
- M6: `C0 -> 1RD`, `D0 -> 0RC`; turns `C1 -> 0LC`, `D1 -> 0LA`.
- M7: `C0 -> 1RD`, `D0 -> 0RC`; turns `C1 -> 0LC`, `D1 -> 0LA` (and `B1 -> 1RC`
  from a left-entered state, inside left visits).

So a head moving right only writes behind itself, turns left only on a 1 that
it rewrites as 0, and over blanks runs right for ever (the closed set's
sweeper). Every turn starts a left visit on everything left of the turning
cell `y`; when that visit comes back the head is on `y`, now 0, in a state
that moves right on 0 (checked on each table: every state a left visit
returns in moves right on 0). So the cells right of `y` are the original
right part, untouched, and **each left visit after the first consumes a 1 of
the original right part**. Any configuration is a left visit in its state on
(head cell, left part), so from every configuration the run is: at most
(number of 1s right of the head) + 1 left visits, each separated by a right
sweep, then the right blank (escape), or a halt (`A0`, or M4's `D1` on the
right), or a left visit that never ends. **The machine is decided by
"simulate until it halts or a sweeping state stands on the right blank" (plus
M4's left escape, `A` on the left blank) as soon as every left visit ends.**
For the exempt rank the same fact is `hE`: with the left frontier exempt,
only left visits can come back to it, and each does so finitely often iff it
ends.

### 3. Growth, and three of the six have left visits that never end [ran]

`growth.c SPEC N0 N1 [lang]`: every word of n cells (last cell 1), every
visit state, the most cells past the word the head reaches (fuel 2M steps,
"esc" = 500 cells past the word). All words, then no-`00` (M4 no-`000`):

| | n = 8 | 12 | 16 | 20 | 22 | no-00, n = 24 to 30 |
|---|---|---|---|---|---|---|
| M1 | 4 | 6 | 6 | 7 | | |
| M3 | 3 | 3 | 6 | 6 | | |
| M4 | 2 | 2 | 4 | 4 | 4 (6 at 23) | 6 (to 27, no-000) |
| M5 | 4 | 4 | 4 | 4 | 6 | 6 |
| M6 | 3 | 5 | 7 | 9 | | |
| M7 | 3 | 4 | 6 | 10 | | |

No machine's growth is bounded by a constant; all climb slowly.

**M3, M6 and M7 have left visits that run for ever**, as translated cyclers
going deeper (`esc.py SPEC Q N`): M3 `A` on `1101010111` (near cell first)
is a cycler of 25 steps a cell with the far window `0110001100000`
repeating; M6 `A` on `1011101010111101`, 79 steps a cell; M7 `B` on
`01011110101011`, 133 steps a cell. They are in the no-`00` language
(M3 has 2 at n = 10, 50 to 75 per state at n = 20; M6 13 and 12 at n = 20;
M7 14 and 37). So on those three, "every left visit ends" is false, the
machine has non-halting runs that grow to the left, and a proof needs a
description of the cyclers (or a closed set holding them) besides
termination of the rest. The evtc closed sets of `4x2-aside-exempt.tsv` rank
M6 and M7 with the left frontier exempt, so their `hE` would have to include
"every left frontier configuration halts or reaches one of these cyclers'
closed-set classes". M1, M4 (whose only non-returning visits are `A` running
over the far blank, `A0 -> 0LA`) and M5 had none to 20-22 cells.

So the order to try is M5, M1, M4 (visits that end), then M3/M6/M7.

### 4. M5's left visits are one recursion on `D` [hand, ran]

M5 `---0LB_1RC0LD_1RB0RB_0LA1LB`. Left visits enter in `A` (`D0`), `B`
(`A1`, `D1`) and `D` (`B1`), and come back in `B` or `C` (`B0 -> 1RC`,
`C0 -> 1RB`, `C1 -> 0RB`). From the cell process (words near cell first,
`~` swaps `B` and `C`):

    B(0w) = (C, 1w)              B(1w) = (~r, 1u)  with (r, u) = D(w)
    A(0w) = halt                 A(1w) = (~r, 1u)  with (r, u) = B(w)
    D(0w) = (~r, 1u)  with (r, u) = A(w)
    D(1w) = (B, 0u) if B(w) = (C, u);  (~r2, 1u2) if B(w) = (B, u), (r2, u2) = D(u)

and unfolded, `D` alone:

    D(00w) = halt     D(010w) = (C, 111w)     D(011w) = (~r, 111u), (r, u) = D(w)
    D(10w) = (B, 01w)
    D(11w) = (B, 01u) if D(w) = (B, u);  (~r2, 1u2), (r2, u2) = D(1u), if D(w) = (C, u)
    D() = halt (A on the blank)

`m5v.py` is this recursion; it equals the machine on every word to 13 cells
in `A`, `B`, `D` (49,149 visits, 0 mismatches). With `a = 1`, `b = 01` (a
no-`00` word is a word over `a`, `b`): `D(a^(2m+1) b w) = (B, b^(m+1) a w)`
(the S-successor), `D(a^(2m+1)) = (B, b^(m+1))` (growth 1), `D(bbw) = (C,
aaaa w)`, `D(b) = (C, aaa)` (growth 1), `D(baw) = ~(aaa . D w)`,
`D(a^(2m)) = halt`, and the one nested case `D(aa w)`.

**The chain [hand].** Every `C` output starts with 1, so `D(11 x)` with
`D(x) = (C, 1 x')` goes on as `D(11 x')` one cell deeper: a chain
`D(11 x_0), D(11 x_1), ...`, `x_{j+1}` the tail of `D(x_j)`, which ends at
the first `D(x_J) = (B, u)` with `D(11 x_0) = 1^J 0 1 u` (type `B` iff `J`
even). Growth `g_j = |D x_j| - |x_j|` is never negative and adds along the
chain, `|x_{j+1}| = |x_j| + g_j - 1`, and the only growth is the two far-end
base cases. So, as on M2, strong induction on length goes through iff every
partial sum of `g_j - 1` along a chain is at most 1.

**It isn't [ran].** `m5chain.py N [no00]`, every chain inside every `D` call
on every word to N cells: to 16 cells `g` is 0, 1, 2, after a 2 comes a 0,
worst partial sum +1; at 21 cells (all words) a 3 then a 0, partial sum +2
(`x_0 = 110100100111101101`); no-`00` words to 27 cells: `g` up to 4, a 4
then a 0, partial sum +3 (`x_0 = 1101110110111110111101101`). Chains are
short (at most 7 steps), but an inner call can be longer than the chain's
own call, so length induction fails and M2's pair condition has no analogue
here. Most stripped growth of a whole `D` visit on no-`00` words (`m5ratio.py`):
1 to 7 cells, 2 at 8 to 15, 3 at 16 to 23, 4 at 24 to 26, so about
`n/8 + 1`; the largest `value(D w)/value(w)` climbs 3.5, 5.5 (12), 7.8 (16),
22.2 (24).

**Linear measures on call edges: dead [ran].** `m5lp.py N K no00`: length
plus k-gram counts (padded with blanks) falling by 1 on every `D` call
edge. Feasible at 12 cells for K = 4 to 6, infeasible at 16 and 20 for K = 4
and 5 (and at 12 for K = 3), the same as M2's `lpcall2.py`.

**Far-end potentials: dead on M5 too [ran].** `farpot.py M5 K 3 no00`:
with `mu(w) = |w| + P(far K cells)`, every case of M5's `D` puts cells
only in front of a sub-call's output or rewrites at most 3 near cells, so
`mu(D w) <= mu(w)` would propagate from the words of at most `K + 3` cells by
induction on `mu`, and every call edge would drop `mu` (the chain step by
`mu(a x_1) + 1 <= mu(x_0) + 1 = mu(aa x_0) - 1`). That would be a finite
check. But the far-end relation has a positive cycle for every K from 1 to
10, e.g. at K = 4 the far end goes `1111 -> 0101` (`D(1111111) = 01010101`,
growth 1), `0101 -> 1101` (`D(1110101)`), `1101 -> 1111` (`D(1101101) =
01111111`, growth 1): the near part pays, and a far window can't see it. The
same as M1 (`4x2-nested.md` §5).

**Calls past the original end see short words, but not boundedly short
[ran].** `m5grown2.py N0 N1 K`: over every no-`00` word of n cells, a `D` call
that starts at or past the word's last cell has as argument one of
`(), 1, 11, 01, 101, 111` up to n = 20 (the far end is then at most 2 past the
original end), 8 distinct and 4 past at n = 21, 22. The calls per depth over
one visit rise about linearly to the far end and fall off past it
(`m5prof.py`: 1, 1, 2, 3, 3, 3, 4, 4, 6, 5, 7, ..., 10, 6, 7, 3, 5, 2, 1, 2 on
the 24-cell growth-4 word).

### 5. The never-ending visits of M3, M6, M7 are gliders [ran]

`cyc.py SPEC N` runs every visit on every no-`00` word to N cells and, past
300 cells, matches a 40-cell window behind the head each time the head first
reaches a new cell; `glider.py SPEC Q WORD` prints a period. To 20 cells:

- M3: one glider, 2 cells per 50 steps, front state `B`, about 10 cells wide
  (a `11` some 9 cells behind the front), **all 0s behind it**; 508 starts
  (from `D`, `A`, `B`).
- M6: a family, 2 cells per 158, 170, 182 steps (each 12 more, an inner block
  one cell longer), front state `C`, leaving `(10)*` behind; 57 starts.
- M7: a family, 1 cell per 133, 145, 157 steps, front state `C`, leaving 0s
  behind; 106 starts.

So on these three a left visit either comes back, halts, or (as far as
measured) becomes a glider moving into the blank, which never returns. A
proof for them needs termination of the rest and a closed set holding the
gliders: for M3 one pattern, for M6 and M7 a family indexed by the inner
block's length, which a regular closed set can hold if the block is a plain
run (not checked).

**M5 is harder than M1 and M2 on this count [ran].** On M1 the nested lane
found every inner `E` call of a loop at least 3 cells shorter than the loop's
first argument (exhaustive to 22 cells, `4x2-nested.md` §6), and on M2 the
pair condition holds to 16 cells and on random words to 120: on both,
strong induction on length goes through on the data, and what is missing is
a proof of a chain inequality. On M5 the inequality itself is false from 21
cells (all words) or 27 (no-`00`). `m5ord.py N` tries a dozen orders on every
`D` call edge to 18 cells: length fails 134 edges (ties at growth 1);
`(#11-runs, len)` 81; `(len, -value)` 102; ones, zeros, runs, run halves and
mixtures fail more. Random no-`00` words of 40 to 400 cells
(`rndvis.c`, 300,000 visits at 50, 75, 90 percent 1s): every visit halts or
comes back, growth at most 4, slowest 4,202 steps.

**What a never-ending M5 visit would look like [hand].** By the lex lemma the
cells freeze one by one, so there is an infinite path of nested calls
`P_1, P_2, ...` none of which returns, at depths going to infinity. A
never-returning `D(011w)` freezes its three cells as `000`; a never-returning
`D(11x)` whose chain step `j` never returns freezes `0^j 1 0`. So the frozen
tape past `P_1` is a word over `000, 10, 010, 0010, ...`. And infinitely
often the step is fresh (`j >= 1`, its argument the tail of a `C` output of
a call that ended), since a path of unchanged suffixes of one finite word
ends on a short word, on which `D` ends (all words to 22 cells). Each
`P_i`'s argument is longer than 22 cells, so the chain prefixes below the
path have to keep producing growth at least `j + 2` per step. I didn't turn
this into a contradiction.

### 6. M4: one recursion on `A`, and a glider too [hand, ran]

M4 `0LA1LB_1RC0LA_1RB0RD_0RB---`, left visits in `A` and `B`, returns in `B`,
`C`, `D` (`D` only from `C1 -> 0RD`). A 0 cell receiving a return `r` does
`psi(B) = (C, 1)`, `psi(C) = (B, 1)`, `psi(D) = (B, 0)`. Then (`m4v.py`, equal
to the machine on every word to 13 cells, 32,766 visits):

    A(0w) = psi A(w)      A() = escape (A0 -> 0LA over the far blank)
    A(10w) = (D, 01w)     A(1) = (D, 01)
    A(11w) = (D, 01u) if A(w) = (B, u);  psi A(1u) if A(w) = (C, u);  psi psi A(u) if A(w) = (D, u)
    B(0w) = (C, 1w)       B(1w) = psi A(w)

`A` never halts (`B` never returns `D`), so M4's left visits come back or run
on. **They run on not only over the blank**: `A` on `11001` is a glider, 1
cell per 11 steps, 0s behind (the content lane's "`A:10011` translated
cycler"); `growth.c`'s "esc" counts for M4 mix the two. Two nested cases, the
second at the same depth (`A(u)` on the output of `A(w)`). On the first, the
child `1u` is as long as the parent `11w` on 505,575 of 515,000 edges over
no-`000` words to 16 cells (inner growth 1 is the rule), so length is no
measure here at all.

So of the six only M1 and M5 had no never-ending left visit in any probe;
M3, M4, M6 and M7 have gliders.

### 7. M5's `D` on S-ranks, and random long words on all six [ran]

`m5zeck.py R0 R1` prints `D` as a map on S-ranks (rank of the argument among
no-`00` words, near end least significant), with each rank in Zeckendorf
digits. Over every rank to 30,000, write the rank's Zeckendorf form as
`... 1 0^g 1 0^k`:

- `k = 0`: always `B`, rank `+1` (the S-successor).
- `k = 1`: always `C`, `+4`.
- `k >= 5`: always `B +19` (k odd) or `C +12` (k even).
- `k = 2, 3, 4` with `g >= 4` (or 5 for `k = 4`): one outcome per parity of
  `g` (`k = 2`: `B +49` / `B +52`; `k = 3`: `C +82` / `B +53`; `k = 4`:
  `C +229` / `C +216`).
- `k = 2, 3, 4` with `g <= 3` (or 4): halts, or large irregular jumps. These are
  the nested calls, and all the difficulty is here.

So `D` is a constant shift of rank except on a thin set of rank patterns.
That is a clean statement to aim an exact semantics at, but I didn't find a
measure that falls through the irregular cases.

`rndvis.c SPEC n0 n1 samples lang seed bias`: random no-`00` words of 40 to
400 cells, 75 percent 1s, each left-entry state.

| machine | visits | halt | return | non-ending | most growth | slowest (steps) |
|---|---|---|---|---|---|---|
| M1 | 90,000 | 19,973 | 70,027 | 0 | 8 | 8,997 |
| M3 | 90,000 | 7,811 | 82,160 | 29 | 7 | 6,736 |
| M4 | 60,000 | 0 | 35,279 | 24,721 | 4 | 5,344 |
| M6 | 90,000 | 9,449 | 80,478 | 73 | 14 | 63,352 |
| M7 | 90,000 | 8,757 | 81,195 | 48 | 11 | 32,024 |

M4's non-ending count is mostly escapes; M3, M6 and M7's are gliders. M1 and
M5 again show none.
