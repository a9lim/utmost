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

Nothing yet.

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
