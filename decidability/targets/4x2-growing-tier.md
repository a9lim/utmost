# (4, 2): three growing-tier holes with sampled linear visit measures (2026-12-29)

The growing-tier lane. Targets, numbered by `../data/4x2-narrow-exempt.tsv`'s rank, each with the
single linear level `../docket4x2/term/vmeasure.py` fitted on 600 sampled runs
(`../docket4x2/term/vsurvey.tsv`, `4x2-termination.md` §5):

| rank | machine | exemption | strip | fitted measure |
|---|---|---|---|---|
| #22 | `1LA0LB_0LC---_1LA0RD_0RD1RC` | `C:.*01[0]` | `(0100)*` | `-6 pre0 - 2 pre100 + 2 (pre011 + pre001 + pre0001 + pre0000) + pre0100 + len` |
| #39 | `1LB---_0LC0LB_0RD1RA_1RC1RD` | `B:[0]010.*` | `(001)*` | `-5 pre0001 + 4 pre1 + 4 pre011 + 2 len - pre0000` |
| #24 | `1LB---_0RC0LD_1RB0LA_0LC0RC` | `C:[0]001000.*` | `(00010)*` | twelve terms, fractional |

Output: modules under `lean/Decidability/M4N2/Growing/`, root `lean/GrowingBatch.lean`, rows in
`../data/4x2-growing-proved.tsv`. Scripts in `../docket4x2/growing/tier/`; evtc's closed sets
(seed 1) are there as `<machine>.closed`.

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing Collatz-like: #39 is a token rewrite with an inert prefix; #24 and #22 have measures that fall on every exhaustive visit checked (length) or a lexicographic descent (#22 clean visits).

## 1. The fits checked exhaustively [ran]

`../docket4x2/growing/tier/vcheck.py RANK N` runs every exempt configuration whose free word has at
most `N` cells (the visit word as vmeasure.py builds it: read from the visited frontier, trailing
blanks dropped, the longest `u^k` stripped, prefixes padded with blanks) and lists the consecutive
visit pairs where the measure does not fall.

| rank | N | runs | visit pairs | longest chain | pairs that don't fall |
|---|---|---|---|---|---|
| #22 | 10 | 2,047 | 1,374 | 6 | 0 |
| #22 | 16 | 131,071 | 92,391 | 8 | **49**, first at a 12-cell word |
| #39 | 16 | 131,071 | 155,531 | 15 | 0 |
| #24 | 10 | 2,047 | 1,429 | 5 | 0 |
| #24 | 16 | 131,071 | 99,322 | 7 | **66**, first at a 13-cell word |

So two of the three sampled fits fail on unsampled visits, both first at 12-13 free cells (the
samples had 8/16/32 random cells; the failures are words with long blank runs, which random words
rarely have):

- #22: `0100000000101101 -> 01010001010101`, measure 8 -> 8, from the free word `101101000001`
  (tape order); the worst at 16 cells rise by 3 (`01000000001011011` 9 -> 12).
- #24: `00010000110000010001 -> 0001000001000010001`, 5.6 -> 5.7, from `0110000010001`;
  `0001000000000000000101 -> 000100001000100010001001`, 6.1 -> 6.1.

#39's fit holds on every visit pair to 16 cells. Its chains reach 15 visits there.

## 2. #39 `1LB---_0LC0LB_0RD1RA_1RC1RD`: the visit map in closed form, and a measure [hand, ran]

`A`: 0 → 1LB, 1 halts. `B`: 0 → 0LC, 1 → 0LB. `C`: 0 → 0RD, 1 → 1RA. `D`: 0 → 1RC, 1 → 1RD.
Closed set (evtc): `C:.*[0]`, `D:.*[0]`, the right end written `1 0 1 0 ...` for ever. A visit
is `B:[0]010 W`: `B` on a blank with blanks to its left and `0 1 0 W` to its right.

**The pass.** From the visit `B` steps left and `C` comes back, so the pass starts with `C` on
the blank `h-1` left of the head. Going right, `C` on a 0 hands to `D`, which passes 1s and
writes a 1 on the first 0, handing back to `C` on the next cell. So the pass reads the tape from
`h-1` in tokens `t = 0 1^a 0` (the first is `h-1, h` = `0 0`, the second the fixed `0 1 0`), each
written `0 1^(a+1)`. It stops where `C` lands on a 1, the *pivot*: `C1 1RA`, then `A` on the next
cell `x` halts on a 1 and on a 0 writes 1 and turns as `B`. If the parse runs off the end of the
word, `C` or `D` is on the blank end: closed.

**The sweep.** `B` erases 1s going left. At a 0 whose left neighbour is a 1 (`B0 0LC`, `C1 1RA`,
`A0 1LB`, `B1 0LB`) the 0 becomes 1, the neighbour 0, and `B` goes on left of the neighbour. So
each written token `0 1^(a+1)` comes back as `1 0^(a+1)`, the pivot as 0, `x` as 1. The last swap
is at the fixed `0 1 0`, and `B` stops on `h-1`: the next visit, one cell left.

**The map.** With `W = t_1 .. t_n 1 x R` (tokens `t_i = 0 1^(a_i) 0`, `n >= 0`):

    x = 1: halt;   x = 0: W' = 0 psi(W),   psi(W) = (1 0^(a_1+1)) .. (1 0^(a_n+1)) 0 1 R,

and closed if the parse runs off the end (`[1]` alone gives `psi = [0, 1]`: `x` is the blank past
the end). `tier/phi39.py` and `tier/mu39.py` match it against simulation on every word to 12
cells. The tail `R` is never read; in absolute cells the pivot moves one cell right and `R` stays.

**The clean prefix.** `psi(0 1 0 W) = 1 0 0 psi(W)`, so `Phi(0 1 0 W) = 0 1 0 Phi(W)`: leading
`0 1 0`s are inert (this is the sampled fit's strip `(001)*`, read from the head cell). Write
`strip` for dropping them and `Z = strip(W)`.

**The measure.** `mu(W) = 2 |Z| + b(Z)`, lengths of lists with trailing blanks kept (as Lean's
tape keeps them), `b` by the first cells of `Z`: `1..` 5, `0 0 1..` 0, `0 0 0..` (and `[]`, `[0]`,
`[0, 0]`) 4, `0 1 1..` 3, `[0, 1]` 1. Why it falls, by the first token of `Z` (`Z` doesn't start
with `0 1 0`, so `a_1 != 1`); `e` = 1 when `x` is the blank past the end of the list, else 0,
and `|psi W| = |W| + e`:

- `Z = 1 0 R` (no token): `Z' = 0 0 1 R`, one longer (two for `Z = [1]`), `b` 5 → 0.
- `Z = 0 0 0 ..` (`a_1 = 0`, a second token): `Z' = 1 0^(a_2+1) ..`, `|Z'| = |Z| - 2 + e`,
  `b` 4 → 5: `2e + 5 < 4 + 4`.
- `Z = 0 0 1 x R` (`a_1 = 0`, pivot next): `Z' = strip(0 1 R)`: `0 1 1 ..` two shorter (`b` 0 → 3),
  `strip(R1)` for `R = 0 R1` five shorter, `[0, 1]` for `R` empty.
- `Z = 0 1^a 0 ..`, `a >= 2`: `Z' = 0^a psi(..)`, `|Z'| = |Z| - 2 + e`, `b` 3 → 0 or 4.

`tier/mu39.py 20`: no rise over all 1,037,630 visits from lists of up to 20 cells. This is not
the sampled fit (which reads `pre1`, `pre011`, `pre0001`, `pre0000` on rstripped words) but the
same shape: twice the length of the unclean part, plus a bonus for its first token. The sampled
fit held too, to 16 cells (§1).

**In Lean** [lean]: `lean/Decidability/M4N2/Growing/G39.lean`, in `GrowingBatch` (root
`lean/GrowingBatch.lean`, `../data/4x2-growing-proved.tsv`). The emitted 12-level exempt rank
over evtc's set, then `ps` (ψ read from `C` or from `D` inside a token), `pass` (the pass and the
sweep by induction on the word, with `erase` for a token's 1s), `visit`, `strip`/`bon`/`mu`,
`mu_drop` (the case split above, the inert `0 1 0` case by induction on length), and the exempt
classes (left class 0 blank, right class 2 the half-tapes `0 1 0 ...`). `lake build GrowingBatch`
17 jobs, 1.4 s wall; `decided` on `[propext, Quot.sound]`; `code_eq : machine.code = 4107856675`
by `decide +kernel`, the hole's code in `4x2-holes.tsv`. **#39 closed.**

## 3. Do the sampled fits exist at all on every word? An exhaustive LP [ran]

The weights vsurvey prints are the 12 largest, at 3 significant figures, so §1's failures on
#24 (rises of 0.1) could be truncation. `tier/lpcheck.py RANK N` asks the question exactly: one
LP over every distinct stripped visit pair from every exempt word of up to `N` cells, in
vmeasure's own family (len, ones, bigrams, trigrams at weight >= 0, one-hots of the first 1-4
cells free), with the fit's strip.

| rank | strip | N = 12 | 14 | 15 | 16 |
|---|---|---|---|---|---|
| #22 | `(0100)*` | level found | level found | **none** (17,192 pairs) | none (34,415) |
| #24 | `(00010)*` | found | found | found | **none** (38,249) |
| #39 | `(001)*` | | | | found: `2 len + 4 pre1 + 4 pre011 + 4 pre0000 - 5 pre000` |

So for #22 and #24 no single level of that family falls on every visit, from 15 and 16 cells
on; the 600 sampled runs (8, 16 and 32 random cells) missed the words that break it, which have
long blank runs. The levels the LP finds at 12 and 14 cells differ from each other and from the
sampled fit, a sign of a family fitting a finite set rather than a measure. For the tooling: a
sampled one-level fit was right on one of three here; an exhaustive check to ~16 cells (seconds
to a minute each) separates them. term2's §9 (on main) adds the reason for #22: no measure
additive over gap values falls even on its clean visits, so a measure has to see positions.

## 4. #24 `1LB---_0RC0LD_1RB0LA_0LC0RC`: how a visit works, and a length that falls [read, ran]

`A`: 0 → 1LB, 1 halts. `B`: 0 → 0RC, 1 → 0LD. `C`: 0 → 1RB, 1 → 0LA. `D`: 0 → 0LC, 1 → 0RC.
Closed set (evtc): `C:.*[0]`, `B:.*[0]`, `B:[0]1.*`, `C:0[1].*`, `A:[0]0.*`. A visit is
`C:[0]001000 W`, `C` on a blank with blanks to its left. Every run from it to 16 cells ends in
the closed set; none halts.

- *The clean prefix.* A visit word read from the head is `(00010)^k R`, and the next visit's
  `(k' - k, R')` does not depend on `k` (`tier/kdep24.py 10 5`: all 1,984 `R` of up to 10 cells,
  `k` = 1 or 2 to 5). In absolute cells the head moves two left and the blocks one further on.
- *The right pass* (`C0 1RB`, `B0 0RC`, and `B1 0LD`, `D1 0RC`, `C0 1RB` as a carry) reads from
  `C` in tokens `0 1^k 0`, each written `0^k 1 0`: a run of 1s collapses onto its last cell, a
  pair `0 0` becomes `1 0`. A clean block `0 0 0 1 0` is the tokens `0 0`, `0 1 0` and comes out
  `1 0 0 1 0`, `C` at the next block. The pass turns where `C` lands on a 1 (`C1 0LA`).
- *The left phase* reads right to left in the cycle `C A B D` on `1 0 1 0` and writes
  `0 1 0 0`: `0 1 0 1` (left to right) becomes `0 0 1 0`, which is where the `00010` blocks come
  from. Off the cycle: `A` on a 1 halts, `B` on a 0 shifts the phase by one cell (`B0 0RC`,
  `C1 0LA`, `A0 1LB`), and `C` on a 0 or `D` on a 1 turns right into a new pass in mid-phase.
- *So a visit is many zigzags*, each pushing the far 1s right (from `(00010)^2 10000101` the
  visit takes 96 steps and seven turns, and the next visit word is `(00010)^3 0001`). The visit
  map is a nested recursion, not a prefix rewrite; I have no closed form for it.

**A length that falls** (`tier/grow24.py`, `tier/grow24b.py`, `k = 2`): over every `R` of up to
17 cells, the stripped length `|R'|` (trailing blanks dropped) is smaller than `|R|` at every one
of 22,255 visits that is followed by another visit, by 3 in most (`0 0 1 Y -> strip(Y)`) and 8
in the next commonest. The 526 visits where it grows (by 1 or 2) all reach
`R' = 0 0000 1 0000 1 ...` with `k' = k` (or `001 -> 0001`), and every one of those then enters
the closed set with no further visit. So `hE` for #24 would follow from (i) the visit map's
length bound and (ii) that the shifted-block words `0 (00001)^j ...` settle, both open. A
measure needs no prefix terms at all once those words are set aside, which is why one linear
level in vmeasure's family nearly fits.

## 5. #22 `1LA0LB_0LC---_1LA0RD_0RD1RC` [read]

Not taken further here. The sampled fit fails from 12 cells (§1) and no level of its family
exists from 15 (§3). term2's §9 of `4x2-termination.md` (on main) has the clean visit map in
gaps, `[o1..oj, 1, a, r] -> [I(o1)..I(oj), a+3, r]`, `I(2k+1) = [3, 1^(k-1)]`, and the proof
that no measure additive over gap values falls on it. One positional observation that may help
whoever takes it: on a clean visit the far part is fixed in absolute cells and the first cell
that changes, counted from the far end, is the 1 that closes the gap of 1, which becomes 0. So
the tape read from the far end falls lexicographically at every clean visit; what is missing is
well-foundedness (the frontier moves one cell right a visit, so the order is on words of growing
length), and the non-clean visits, whose zigzag at an even gap has no closed form yet.

## Where the lane stands

- **#39 closed** in Lean (`GrowingBatch`, `Growing/G39.lean`): closed-form visit map (`ψ`, one
  pass and one sweep), inert prefix `0 1 0`, measure `2 |Z| + bonus(first token)`. The sampled
  fit held to 16 cells; the proof uses a hand measure of the same shape.
- **#24 open**: the fit fails at 13 cells and no level of its family exists from 16; the
  stripped length falls at every visit that isn't followed by settling (to 17 cells), but the
  visit is a nested zigzag with no closed form yet (§4).
- **#22 open**: as §5.
- Nothing Collatz-like in any of the three.

## 6. #24 lane (2026-12-29, second look): the C-walk, a step potential, and what is left

Scripts in `../docket4x2/growing/t24/`.

### 6.1 The machine as a walk of `C` over the set of 1s [hand, ran]

Every run of #24 is a walk of the state `C` alone: between two consecutive `C` configurations
the other states do a fixed small job. With `S` the set of cells holding 1 and `C` at `x`:

- **`C` on a 0, `x + 1` blank** (`C0 1RB`, `B0 0RC`): `x` becomes 1, `C` goes to `x + 2`.
- **`C` on a 0, `x + 1` a 1** (`C0 1RB`, `B1 0LD`, `D1 0RC`): `x + 1` becomes 0, `C` goes to
  `x + 1` (on a 0 again).
- **`C` on a 1** (`C1 0LA`, then `A0 1LB` and `B` carrying that 1 left over 0s by
  `B0 0RC`, `C1 0LA`, `A0 1LB`): `x` becomes 0; `y`, the nearest 1 left of `x`, moves to
  `y + 1` (it halts if `y = x - 1`: `A1`); then if `y - 1` is a 1 it becomes 0 and `C` goes to
  `y` (on a 0; `B1 0LD`, `D1 0RC`), else `C` goes to `y - 2` (`D0 0LC`).

The run leaves for the closed set exactly when `C` on a 0 has nothing but blanks from `x` on
(the right runner, `C:.*[0]`) or `C` on a 1 has no 1 to its left (the carry runs left for
ever, `B:[0]1.*`, `C:0[1].*`, `A:[0]0.*`). `t24/cwalk.py` is this walk; `t24/cmp.py` checks it
against the machine on all 16,383 exempt starts with a free word of up to 13 cells (same next
visit, same position, same halts and closed ends).

The right pass of §4 is the first two rules (`0 1^k 0 -> 0^k 1 0`); the left phase is the third
applied repeatedly: it deletes a 1, moves the next 1 left of it one cell right, and goes on two
cells further left only if the gap there is exactly one blank.

### 6.2 A potential that falls at every step, and the low-cell descent [hand, ran]

`#24` satisfies the right version of the low-cell condition (`few8/lowcell.py`: `- right`):
the states entered by a right move are `B` and `C`, their 0-transitions move right and their
1-transitions turn left writing 0. So any stretch that starts and ends left of its highest cell
`hi` erased a 1 at `hi` and read nothing right of it, and visit chains fall lexicographically in
the tape read from the right end.

As for #12 (few8/lowcell lanes), a positional potential falls at every step, here with weights
growing to the right: `Psi = sum_{p in S} 2^p + kappa(q) 2^pos`, `kappa = (A 4/5, B -9/10,
C -1/2, D 0)`. A step at `pos` changes `Psi` by `2^pos ((w - s) + kappa(q') 2^d - kappa(q))`,
and the seven brackets are `A0 -1/4, B0 -1/10, B1 -1/10, C0 -3/10, C1 -1/10, D0 -1/4, D1 -2`
(exact, in rationals). Before the run enters the closed set the head stays at or left of
`b + 1` (`b` the rightmost 1 at the start, which never grows: a move right past `b + 1` is
`B:.*[0]` or `C:.*[0]`), so `Psi >= -(9/10) 2^(b+1)` and `sum_t 2^(pos_t) <= 10 (Psi_0 +
(9/10) 2^(b+1))`. So **every run of #24 halts, enters the closed set, or drifts left**
(`pos_t -> -infinity`, each cell visited finitely often). This holds on every configuration,
with no invariant.

For a chain of visits (visit at `h_v`, blocks up to `s_v = h_v + 5 k_v`), the stretch from each
visit passes every block and reaches `s_v`, so the chain is finite as soon as `s_v` is bounded
below; and `s_(v+1) - s_v = 5 d - 2` with `d = k_(v+1) - k_v`. Everything therefore comes down
to the visits with `d = 0` (§4's 526 "growing" visits, where `|R|` grows by 2): the chain is
finite if every visit with `d = 0` is followed by settling. Data to 15 cells (`t24/d0.py`,
`t24/chains.py`): 119 first visits with `d = 0` (of 5,632 that lead to a visit), every one with
`R` starting `01` (or `R = 001`), every `R'` starting `00000 1 0000 1` (or `0001`), and every
such `R'` settles with no further visit; `d = 0` later in a chain (88 times) only after
`001 Y -> Y` hands such a `Y` on. `00000 1 0000 1 Y` settles for all 2,047 `Y` to 10 cells
(`t24/sb.py`).

### 6.3 Excursions: the visit as returns from the right [hand, ran]

Call an **excursion** `SW(x)` the walk from `C` on a 0 at `x` with `x - 1` blank, until `C`
first lands left of `x`. It never writes left of `x`, it reads left of `x` only at its return,
and it ends (by §6.2's potential, the head staying in `[x - 2, b + 1]`) in a halt, the closed
set, or one of three returns, all decided by the last step `C1` at some `x' >= x` (`y` the
nearest 1 left of `x'`):

- **b**: `y = x`, so `x` moves to `x + 1` and `C` goes to `x - 2`. The tape from `x` reads
  `0 1 0`.
- **a**: `y = x + 1` with `x` blank, so `C` goes to `x - 1` (a 0); it writes `x - 1` and starts
  `SW(x + 1)` on `0 1 0 ...` (the moved 1 is eaten first). The tape from `x` reads `0 0 1 0`.
- **c**: `y < x` (the carry crosses into the left context), and `x .. x'` are blank.

`t24/sw.py` tabulates it: up to 12 cells, the return type and the rewritten cells depend only on
the prefix `Q` read (91 distinct `Q`), so `SW` is a prefix rewrite (`Q X -> out(Q) X`), with
`b`-outputs starting `0 1 0`, `a`-outputs `0 0 1 0`, `c`-outputs `0 0 0` or `0 0 1`. Its first
token gives a recursion with a context (the cells just left of the inner start):
`SW(0 0 W) = ` write, then `SW` two cells on with context `0 1`, whose `b` becomes the outer `c`
and whose `c` becomes the outer `b`; `SW(0 1 W) = ` eat, then `SW` one cell on with context `0`,
whose `b` becomes the outer `a`. An inner `a` pushes `0 1` onto the context. So the contexts are
a stack (`0 1^j` after `j` returns `a`), and I found no finite closed form for `SW` itself.

**The visit is `SW(s)`** from the first pass's arrival at the end of the blocks, with the blocks
as context. Its return **b** lands `C` on the last block's top 1 at `s - 2` in phase, and the
cascade through every block gives the next visit with `d >= 1` (`s - 2 .. s + 2` become
`0 0 0 1 0`). Returns **a** and **c** change the last block (`1 0 0 1 1 | 0` and
`1 1 0 0 1 | 0`, then `SW(s + 1)`), and a later return can delete its top 1 at `s - 2`
(from `1 0 0 1 1 | 0` a return `c` does: `y = s - 1`, `y - 1 = s - 2`). That is the only way
to `d = 0`: the next visit then comes from a cascade with `y = s - 5`, and `R'` starts with the
blanks up to that step's `x'` (in the data, `00000 1 0000 1`). In the visit chains the wall
cells left of `s` take only 35 distinct states up to 14 free cells (`t24/wallaut2.py`).

### 6.4 Excursion outputs are sparse [hand for the prefixes, ran for the rest]

The return prefixes in §6.3 are forced, so `SW` as a black box (type, prefix, everything
right of the prefix unknown) is a sound abstraction:

- **b** (`y = x`): `x' >= x + 2`, since `y = x' - 1` halts, and `[x + 1, x' - 1]` was blank,
  so `x .. x + 2` reads `0 1 0`.
- **a** (`y = x + 1`, `x` blank): `x' >= x + 3` for the same reason, so `0 0 1 0`.
- **c** (`y < x`): `[x, x']` is blank after the step, and the three ways `C` can stand on a 1
  at `x' = x`, `x + 1` or `>= x + 2` all leave `x .. x + 2` blank, so `0 0 0`.

Up to 16 cells every output on `[x, hi]` is **sparse**: `0^e 1 (0^{>=3} 1)* 0^f`, with `e = 1`
for `b`, `e = 2` for `a`, `e >= 3` for `c`, and `f` in `{1, 2, 3}` (`t24/swshape.py`). So the
visit map writes sparse prefixes (§6.2's `P'` has gaps of 3 or more for this reason). On a lone
1, `0^j 1`: `j` odd passes it (the token `0 1 0`, and the next gap counts one less); `j = 2 mod 4`
returns `b` with `0 1 (0001)^{(j-2)/4} 0`; `j = 0 mod 4` returns `c` with
`0 0 0 1 (0001)^{(j-4)/4} 0`. No residue of `Q`'s value (bases 2, -2, -1; moduli up to 9)
separates the return types (`swnum.py`), and `SW` re-run on its own output has no fixed type
(`swre.py`).

### 6.5 The d = 0 visits [ran; the last step by hand]

On 100,000 random words up to 41 cells (`k = 3`, `t24/d0wall2.py`), every `d = 0` visit has
the same wall sequence: `SW(s)` returns **a** (last block `1 0 0 1 | 0`, then `s ..` reads
`0 0 1 0`), the wall writes `s - 1`, and `SW(s + 1)` returns **c**, whose carry takes
`y = s - 1` to `s` and deletes `s - 2` (`C` to `s - 1`). (The only other `d = 0` in the samples
is `R = 001 -> 0001`, an artifact of stripping blocks from a string: the new last block is
`0001` with nothing after it, so it is really `d = 1`.) If the `c`-output `O_c` has `e = 3`,
then `C` writes `s` and `s + 2`, lands on `O_c`'s first 1 at `s + 4`, and the cascade from
`y = s - 5` gives

    R' = 0 0 0 0 0 1 0 . O_c[4:] . X        (X unread)

In all 4,811 sampled `d = 0` visits `R' = P X` with `P = 000001 (0^{>=3} 1)* 0^f` sparse
(`d0rand2.py`). The `00000 1 0000 1` of §6.2 is only the short-word case: on longer words the
second gap varies (`0100000110100000010110000001 -> 000001000000100001000110000001`, gap 6).
So §6.2's (I) as written is false past about 15 cells. The sparse form replaces it.

### 6.6 After a d = 0 visit [ran]

Across 45,000 random chains (words to 100 cells, densities 0.3, 0.5 and 0.7, `chainrand.py`), a
chain has at most one `d = 0` visit, and no visit ever follows it. Over 5,269 `d = 0` visits on
words to 63 cells (`d0next.py`), the next stretch always ends in the right runner, and its head
never goes below `t - 5` (`t = s - 2`, the new block end). That is the claim hE needs:

**(I')** After a `d = 0` visit, the next stretch stays at or right of `t - 5`.

With (I'), the next visit (at `h - 4`) can't be reached, so by §6.2's potential the stretch
settles. Visits with `d >= 1` lower `|R|` by at least 3 (`s` rises and `b` never does), so a
chain has finitely many visits before its `d = 0` visit and none after.

Sparseness of `P` alone doesn't give (I'): `000001 0^9 1 00 . 11` has a visit with `d = 1`
(`sb2.py`; for `P = 000001 (0^{>=3}1)* 0^f` with random `X`, 8% visit). A proof has to use
where `O_c` came from: `SW(s + 1)`'s `c`-output on the `a`-output of `SW(s)`. The next
stretch's first excursion is `SW(s + 5)` on `O_c[4:] X`, so there are three nested excursions
on overlapping cells. The black-box abstraction of §6.4 is too coarse for this, and so is the
sparse prefix. What's missing is a theory of `SW` on `sparse . X` inputs (gap residues mod 4
and the left phase through `(10)*` chains), and that is where #24 stands.

## 7. #24, third look (2026-12-29): what (I') should say, and the shape of `P`

Scripts in `../docket4x2/growing/t24/` (`walk7.py` is the C-walk with a step function that
returns the next cell or the reason it stopped).

### 7.1 (I') as stated is false; its conclusion survives [ran]

The next stretch after a `d = 0` visit can go below `t - 5`. From `k = 3` and
`R = 010100000010101111100000001110001010100011` the `d = 0` visit has
`R' = 00000100001000101111100000001110001010100011`, and the stretch from it reaches `t - 9`
(two blocks down into the wall) before ending in the right runner, with no visit
(`lowdip.py`). On 300,000 random chains (words to 44 cells, `R` starting `01`) the lowest
cells after a `d = 0` visit were `t`, `t - 4`, `t - 5` and once `t - 9`, and never a visit. So
the claim hE needs is the weaker **(I'')**: *no visit follows a `d = 0` visit*. A proof that
watches the lowest cell won't work; it has to show the wall never cascades.

### 7.2 The read part of `R'` [ran]

Write a `d = 0` visit's word as `R' = 0^5 1 0 · P · X`, with `P` the cells the previous stretch
read (up to its highest cell) and `X` unread. On 6,893 sampled `d = 0` visits:

- `P` is sparse, `0^{g0} 1 (0^{g_i} 1)* 0^f` with `g_i >= 3` and `f` in `{1, 2, 3}`.
- `g0` is 3 (6,802 times) or 5 (91). When it is 5 the next gap is 4 (all but one) or 6.

Every visit from `0^5 1 0 · P · X` with `P` in that shape and `g0 = 3` settles with no further
visit, for every `X` up to 9 cells and `P` with up to two inner gaps up to 12 (`safex.py`), and on
200,000 random samples (`safetest.py`). With `g0 = 5` the only failures are `P = 000001 0^f`
(`f` = 2, 3) and `P = 000001 0001 0`, shapes the data never produce.

### 7.3 Closed: the visits never halt, and a closed set over four right states says so [ran, kernel-checked]

#24 is decided in `GrowingBatch` by `lean/Decidability/M4N2/Growing/G24.lean`, an ordinary
rank with nothing exempt (axioms `propext`, `Quot.sound`; `code_eq` 4,113,728,942; the module
builds in 4 s). (I'') and the shape of `P` are not needed after all.

**The idea.** hE asks that every visit halt or enter the closed set, and the stretches after a
visit had never been seen to halt (7.1, and 6.6's samples end in the right runner). So the
cheaper claim is that visits never halt, if a regular set can carry it. `utmost closed --start
CFG --search 10`, from the configuration two steps after a `d = 0` visit
(`C:10[0]1000010000000100010000100111`, `k = 1`, tape as 6.5 leaves it), finds the greatest
closed set over a right automaton of 4 states (left derived, 28 states, 364 of 896 classes
marked) that holds it. Its right automaton reads the nearest cells right of the head (read
from the far end): `1…`, `01…`, `11…` or `001…`, and the rest (blank, `0+11…`, `000+1…`).
Its left automaton, minimized against the marking, has 23 classes, one of them dead; class 0
(blank left, any number of 0s) is marked for every head state but `A` on a 1, at every right
state. So the set holds **every configuration whose left half-tape is blank** (and isn't `A`
on a 1), whatever the right, which takes in every visit `C:[0]001000.*`. Sampled from such
starts, `C` reading a 1 always has a 0 to its left, and `D` reading a 0 (about to step left
into `C`) never has `11` to its left; the 23 classes are the exact form of that.

**The rank.** Over the union of evtc's set and this one, `utmost rank --sweep` finds an
ordinary rank of twelve levels (dimensions `[1,2,1,2,1,2,1,2,1,2,2,3]`) in 0.6 s. The search
needed a new flag, `--closed-search CONFIG:K` (`src/rank_cmd.rs`), which adds the closed set
`utmost closed --start CONFIG --search K` finds to the given one; the command line is in the
module's docstring. Shorter starts (`C:[0]001000`, `C:10[0]10000100001`) find a 3 × 7 set that
doesn't help: the search returns the smallest automaton that holds the start, and a short
start is held by one too coarse to contain the visits. A visit run a few steps does: all six
starts `tier/pstarts.py` drew from `C:[0]001000.*` (0 to 8 steps after a visit) gave a
closed set and a rank, of 10, 12 or 16 levels.

**The same move on the other holes [ran, negative].** Over the 63 holes of
`4x2-holes-left.tsv`, six random mid-run starts each (configurations 30 to 600 steps into a run
from a random tape) gave no rank, #24's included. From the exempt patterns of the
`*-exempt.tsv` files (46 of the 63 have one; five starts a pattern from `pstarts.py`, search
bound 8, evtc's set, 10 s a try, 7 minutes on 8 cores), only #24 ranked: 124 tries found no
closed set over at most 8 states holding the start, 25 found one but no rank. So among the
holes left, #24 is the one where a small closed set holds the visits; for the rest, at this
effort, hE still needs its own argument (a failed search at 8 states shows no more than that).

**What the earlier sections are still for.** The step potential (6.2), the excursion
calculus (6.3, 6.4) and the `d = 0` mechanism (6.5) explain why the visits chain; 7.1 and 7.2
are true statements about those chains, but the closure goes around them. A hand proof that a
blank-left configuration never halts would be the human-scale version of the 23 classes; it
isn't written.
