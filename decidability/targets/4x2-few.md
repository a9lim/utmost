# (4, 2): the "few visits" tier by hand (few lane, 2026-12-29)

The narrow survey (`4x2-narrow.md`, `../data/4x2-narrow-exempt.tsv`) ranked the 66 `hE` holes by
how small their exemption's frontier map looks. This lane takes #1, #4, #5, #9, #11 and #12 of
that list (the easy lane holds #2, #3, #6; m4 held #10) and tries to prove `hE` by hand in Lean:
an emitted exempt rank plus a hand proof that every exempt configuration halts or enters the
closed set, as in `Seas/S1.lean`, `Seas/S4.lean` and `Bouncers/B5.lean`.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean], [open], [dead].
Scratch tools are in `../docket4x2/few/`.

## Collatz watch

None seen so far.

## Log

Tools (all `../docket4x2/few/`, seconds each): `visits.py` and `longest.py` (visit chains),
`fv.py` (chains of an exemption with evtc's closed set checked at visits, `--rand N` for random
words), `turns.py` (the tape at each head turn), `ones.py`, and per machine `pass12.py`,
`gaps12.py`, `chain12.py` (#12's pass map on gap lists), `m9inv.py`, `m9reg.py` (#9's invariants).

## #12 `0LB---_1LC0RD_1LB0LA_1LC1RB`, exempt `B:.*01[0]`

`A`: 0 → 0LB, 1 halts. `B`: 0 → 1LC, 1 → 0RD. `C`: 0 → 1LB, 1 → 0LA. `D`: 0 → 1LC, 1 → 1RB.
The base rank: 11 levels, 0.12 s over evtc's 26 patterns. `B:.*101[0]` does not rank (28
transitions left), with or without `--refine` [ran].

**The left walk [hand].** From `B` reading leftwards, `00 → 11` (back to `B`), `010 → 100`
(back to `B`), `1` turns (`B1 → 0RD`), `011` halts; off the end of the tape `B`/`C` write 1s
forever (`B:[0].*`, `C:[0].*`, closed). The exempt configuration starts with the token
`010` (blank, then the fixed `1 0`). In gaps (the left word nearest first as
`1 0^g1 1 0^g2 1 …`) the walk passes every even gap and turns at the first odd one; an even gap
followed by a 0-gap halts. Left behind, in tape order from the turn cell `x`:
`0 · 1^(2m_k) · (0 0 1^(2m_j - 1))_{j=k-1..1} · 0 0 1`, with `D` at `x + 1`, where
`g_j = 2m_j` (j < k) and `g_k = 2m_k + 1`.

**The D-walk [hand].** `D1 → 1RB`, `B1 → 0RD`: pairs `11 → 10`. At a group `0 0 1^(2m-1)` it
zigzags (`D0 → 1LC`, `C0 → 1LB`, `B1 → 0RD`, …): the group's first two cells become `1 0`
and `y1 y0` before it `0 0`; the odd run of 1s then sends a new left walk back from its end.

**The pass map in gaps [ran]** (`gaps12.py`, exact over all lists tried):

- `(1, 0, c, R) → (1, c+2, R)`
- `(1, 2j, c, R) → (1, 2, 1^(j-1), c+1, R)`; `(1, 2, …)` is the glider `B:.*100101[0]`
  (closed): each pass moves it one cell right and lengthens the gap behind it.
- `(3, b, R) → (1, b+3, R)`; `(2j+1, b, R) → (1, 3, 1^(j-2), b+1, R)` for `j ≥ 2`.
- `(1, odd, …)` and an even first gap mostly halt or escape, but with more gaps they return
  (`(2, 2, 1, 2) → (1, 3, 2)`, `(1, 5, 1, 4, 1) → (1, 1, 2, 1, 2)`, `(6, 3, 1, 1) → (1, 2, 2, 1, 2)`).
- Every return so far starts `(1, …)`: the head moves one cell right a visit.

**Chains [ran].** Over all gap lists up to 5 gaps of at most 7 and every 18-cell word: at most
three passes, e.g. `(5, 2, 1, 1) → (1, 3, 3, 1, 1) → (1, 1, 2, 1, 2) → (1, 2, 1, 2)` (glider).
On 1,500 random lists of 4 to 10 gaps, again at most three, always through the same shape:
`v1 = (1, x, …)`, `v2 = (1, 1, 2, 1, 2, …)` or `(1, c+2, …)`, then the glider
(`(7, 9, 3, 7) → (1, 3, 1, 10, 3, 7) → (1, 1, 2, 1, 2, 2, 1, 2, 6, 1, 1) → (1, 2, 1, 2, 5, …)`).
So the visit chain looks bounded by three [ran], and `hE` would be three pass lemmas with no
measure, but the first pass reads arbitrarily deep (the even-gap prefixes and the D-walk's
zigzags, 120 rule families), and no additive potential over gaps exists (`lpgap.py 12`:
the LP is infeasible), so the sides cannot simply count one either.

## #9 `---1LB_1LC0RD_0LC1LA_0RB1RD`, exempt `B:.*0[0]`

`A`: 0 halts, 1 → 1LB. `B`: 0 → 1LC, 1 → 0RD. `C`: 0 → 0LC, 1 → 1LA. `D`: 0 → 0RB, 1 → 1RD.
The rank over the TSV's closed set `C:[0].*` is tiny: 4 levels, 48 classes, 0.01 s [ran].

**Reading [hand].** Only `B` writes. The `C`-walk goes left over 0s; at a 1 `A` reads the next
cell (0 halts) and `B` the one after: `0 → 1` and `C` goes on (tape `0 1 1 → 1 1 1`), `1 → 0`
and `D` turns right (`1 1 1 → 0 1 1`). So the left material, as tokens `011` = 0 and `111` = 1
with the low digit nearest the head, is a binary number that each `C`-walk decrements. The
`D`-walk goes right over 1s; at `0 z`, `z = 1 → 0` and `D` goes on (a carry), `z = 0 → 1` and
`C` goes back left: a binary counter in alternate cells to the right. A visit is that counter
overflowing onto the blank end, so visits grow like the log of the left number (up to 5 at
16 cells). Gaps between tokens make nested bounded counters.

**Invariants [ran]** (`m9inv.py`, every word up to 15 cells): from an exempt start at `P0`,
every `C`-turn happens left of `P0`; cells at or right of `P0` never hold two adjacent 1s
(1s sit at even offsets only); the tape as a word from the left end, read with the turned cell
counted as already 0, falls lexicographically at every `C`-turn. With the turns left of `P0`
the cells `[lo, P0)` form a number that falls at every turn segment, which bounds the turns,
so this is a measure; proving the invariants by hand is the work [open].

## #4 `1LB---_1LC0LA_1LB0RD_0RB1RC`, exempt `C:.*0101[0]`

`A`: 0 → 1LB, 1 halts. `B`: 0 → 1LC, 1 → 0LA. `C`: 0 → 1LB, 1 → 0RD. `D`: 0 → 0RB, 1 → 1RC.
Left walk from `B`: `00 → 11`, `10 → 01` (reading order), `01` turns (`C1 → 0RD`), `11` halts.
**Chains [ran]:** visits grow with the word (5 on random 40-cell words): a canonical prefix
`1 0 1 0^3 1 0^5 1 (0 1 0 1 0^3 1 0^5 1)*` grows by about half a period a visit and eats the
tail from its near end, the far end untouched until reached. The same shape as S4 (a cluster
that rewrites the junk beyond it): the measure would be the length of the unread tail [open].

## #1 `---0LB_1RC1LC_0RD0LD_1LA1RD`, exempt `B:[0]011.*`

**Chains [ran]:** after the first visit the prefix runs through a fixed sequence
(`0 1^2 0 1^2 0 1 0 1 0 1`, then `0 1^2 0 1^2 0 1^2 0 1 0 1 0 1`, `0 1^3 0 1 0 1 0 1^3 0 1 0 1`,
…) while the tail stays put; up to 5 visits on random 30- to 40-cell words. A counter at the
front that absorbs the tail [open].

## #5 `1LA0LB_1RC0LA_0RD1RA_1RB---`, exempt `B:[0].*`

`A`: 0 → 1LA, 1 → 0LB. `B`: 0 → 1RC, 1 → 0LA. `C`: 0 → 0RD, 1 → 1RA. `D`: 0 → 1RB, 1 halts.

**Reading [hand].** The *B-phase*: `B` at `q` on a blank reads the next two cells: `00 → 101`
and `B` at `q + 3`; `01` halts; `10 → 001` with eraser `A` at `q - 1`; `11 → 000` with eraser
`B` at `q - 1`; `B` on a 1 erases it and sends `A` left. The *eraser* going left: `A` turns 0s
into 1s, at a 1 erases it and becomes `B`; `B` erases a 1 and becomes `A`, and on a 0 starts a
new B-phase. So over a gap the B-phase strides in threes, leaving the trail `(1 0 1)*`.

**The pass map in gaps [ran]** (`pass5.py`, `gaps5.py`; right word nearest first as
`0^g1 1 0^g2 1 …`; every return is one cell further left):

- `g1 ≡ 1 (mod 3)` halts at once.
- `(0, 0, g, R) → (g+3, R)`; `(0, ≥1, …)` is the cycler `A:[0].*`.
- `(3, 2j, g, R) → (2j+1, g+4, R)`; `(3k, 2j, g, R) → (1, 2^(k-2), 2j+2, g+4, R)` for `k ≥ 2`;
  `(3, odd, …)` closes; `(6, 1, g, g', R) → (g+6, g'+4, R)`, `(3k, 1, g, g', R) →
  (1, 2^(k-3), g+7, g'+4, R)` for `k ≥ 3`; `(3k, 3, …)` escapes right, `(3k, 5, …)` halts.
- `(3k+2, 1, g, g', R) → (g+2, g'+4, R)` for `k = 0`, `(1, 2^(k-1), g+3, g'+4, R)` for `k ≥ 1`;
  other `(3k+2, g2, …)` halt. The `3k` and `3k+2` rows are read off tables with `g = 5`,
  `g' = 7` (`gaps5.py`); other parities of `g`, `g'` give other cases (`(2, 1, 0) ` closes).

So a return whose first gap is 1 (mod 3) halts next, and the others come from the few cases
with a short first gap, each of which removes one or two 1s. **A potential [ran]:** at every
visit `c → c'` either `c'` starts with a gap `≡ 1 (mod 3)` (and halts at once) or `c'` has fewer
1s than `c`: true on 4,654 of 4,656 visits (`pot5b.py`, `pot5c.py`: every word of 13 cells and
4,000 random words of 50). The two exceptions convert a long gap into a run of 2-gaps
(`(6, 3, 18, 10, 1, 7) → (5, 6, 2, 2, 2, 2, 12, 5, 7)`); an LP over the same visits
(`lpgap.py 5`) finds an additive potential, but with untidy weights. Visits are therefore few
but not bounded, and the clean measure is still [open].

## #11 `---0LB_1RC0LD_1RB0RC_0LC1LA`, exempt `C:[0]000100.*`

`C`/`B` stride right, `D`/`A`/`B` erase going left (keep, erase, erase). Visits grow with the
word (5 at 60 cells), a gap counter after the `0^3 1` prefix. evtc's closed set has 7
patterns [ran]. Not read further.

## Side searches (run-length sides, nothing exempt) [ran]

Main's `runsides.py` (copied to the scratchpad, pointed at this worktree's `utmost`) over three
grids: `0=3.2,1=0.1`, `0=0.1,1=3.2`, `0=3.2,1=3.2`, `0=1.1,1=3.2`, `0=4.2,1=1.1`, `0=2.2,1=2.2`
on each side at 20 s; `0=4.2,1=3.2`, `0=2.1,1=3.1`, `0=3.1,1=2.1`, `0=5.2,1=1.1`,
`0=1.1,1=5.2`, `0=4.2,1=4.2` at 40 s; and period-3 specs (`0=3.3,1=1.1`, `0=3.6,1=1.1`,
`0=2.3,1=2.1`, `0=3.3,1=3.2`, `0=1.1,1=3.3`, `0=3.6,1=2.2`, `0=2.1,1=3.6`) on #5, #9 and #11,
whose passes stride in threes. Then reading-led tries: #5 with right sides that parse 0-runs
exactly to 4-6 and then mod 3 or 6 (what its potential reads), #11 likewise, and #12 with
`runsk.py` (this directory: sides that remember the last k runs, k = 2, 3), and #9 with sides
that parse its 3-cell tokens. 653 tries in all (`../docket4x2/few/sides-tries.tsv`, one row
each); **none ranks**. This build of `utmost` takes `--closed @FILE` and every row carries
the tool's own reason, so none of them is main's stale-build false negative. Nearest misses: #5 and #11 at 18 transitions left, #9 at 23, #12 at 72,
#1 and #4 above 100 (many of theirs ran out of time). On #5 the count hardly moves with the
left side, and finer sides (k = 2) leave more, not fewer.

## few3 lane (2026-12-29): #9 by a potential, then #5

Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/few3/` (`sim9.py`, `inv9.py`).

### #9: a potential that falls at every step [hand, ran]

Measure positions from the left end `lo` of the tape (cell `i` weighs `2^-(i-lo+1)`) and put
`Psi = sum_i f(i) 2^-i - kappa(state) 2^-p`, `p` the head, with
`kappa = (A 3/4, B 1/2, C 1, D -1/2)`. Every one of the seven non-halting transitions lowers
`Psi` by at least `2^-p / 4` (A1 `-1/4`, B0 `-1/2`, B1 `-1/4`, C0 `-1`, C1 `-1/2`, D0 `-3/4`,
D1 `-1/4`, in units of `2^-p`), on every configuration, no invariant needed: seven linear
inequalities in the four `kappa`s, a small box of solutions. So a run that never settles has
`sum_t 2^-p_t < infinity`: its head drifts to the right for good. `hE` is then the statement that
from a frontier start the head keeps coming back left of the start `P0`.

**Why it comes back [hand, ran].** With `P0 = 0` (B on the blank, `f(-1) = 0`), after the first
step these hold at every step of every run (`inv9.py`, every word to 13 cells, 16,383 runs):

- J: odd cells `>= 1` are 0; D never reads 0 on an even cell `>= 0`, B is never on an odd cell
  `>= 1`, A never on an even cell `>= 0`.
- Dpar: when D reads 0, the zeros between it and the nearest 1 to its left are even in number
  (D reads only at "block starts"); Bpar: B came from A (two 1s right of it) or from D (Dpar one
  cell back); A has a 1 right of it.
- Kc: `f(-1) = 1` implies `f(0) = 1`. Par: while `f(-1) = 0`, the parity `pi` of the zeros left
  of cell `-1` never changes, `pi` odd forces `f(0) = 1`, and `f(-1) = 1` forces `pi` odd.

Each is preserved by each transition by a two-line argument (the parity of the last 1 left of
`-1` moves only by D's sets and carries, at block starts). With J, an excursion into cells `>= 0`
is one D-walk right (D on odd cells, B carries or sets on even ones; the frontier visit is just a
set past the end) and one C-walk back, which halts on a 1 or returns to cell `-1`. So: an integer
potential `Phi = 4 sum_{lo<=i<=-1} f(i) 2^(-1-i) - kappa'(state) 2^(-1-p)` (`kappa' = 3,2,4,-2`)
for the head at `p <= -1` falls at every step there, and over every excursion by at least 5;
it is bounded below while the head stays at `>= lo - 2`, and below that the run settles at once.
That is the whole of `hE`; no visit count, no lex argument on macro steps. Lean next.

### #9 closed in Lean [lean]

`lean/Decidability/M4N2/Few/F9.lean` (682 lines), batch `FewBatch`, row in
`decidability/data/4x2-few-proved.tsv`. `lake build FewBatch`: F9 in 0.7 s, 535 MB peak;
`decided` on `[propext, Quot.sound]`; `code_eq` by `decide +kernel`. The certificate is
`utmost rank ... --exempt 'B:.*0[0]' --closed 'C:[0].*' --lean machine` unchanged (four levels).

How the Lean proof is laid out, for reuse on the others:

- The counter right of the start is a predicate (`JF`: odd cells blank), not a function, so
  the excursions (`inc`, `exc_one`) are existential in the new counter and never need the
  tape shape beyond "odd cells blank, cell 0 = 1 after `exc_one`".
- Left of the start a configuration is `St` = state, `L` (left of head), head `h`, `M` (head's
  right up to cell -1, nearest first), `R` (counter). `W = M.reverse ++ h :: L`; every step
  rewrites `W` at one place, so `val_mid` (`val (A ++ b :: B)`) gives each step's change of
  the potential linearly and `omega` closes it.
- The potential is an `Int`; the bound below is `-4 * 2^|W|` and `|W|` never changes before
  the run settles (walking off the left end settles within two steps), so no tape-length
  invariant is needed. `settles_of_inv` is a plain induction on a `Nat` bound.
- The parities are on `lead` (place of the first 1, an `Option Nat`); `k_transfer` moves the
  cell-0 invariant across a step that changes one cell.
- `fun h => absurd h (by simp <;> decide)` disposes of the wrong-state fields of `Inv`
  (`by decide` alone refuses, since the type mentions the structure's free fields).

### Step potentials on the other five [ran]

Scratch `potw.py`, `potwv.py`, `potobs.py`, `potobs2.py` (few3 scratchpad): an LP for
`Phi = sum_i phi(f(i..i+w-1)) lam^i + kap(q, f(p-c..p+c)) lam^p` falling by `eps lam^p` at every
step, windows `w <= 4`, `c <= 2`, a grid of `lam` both ways.

- Over all windows (no invariant) potentials exist for every one of the six: #12 at
  `lam` 0.25, 0.5, 2, 4; #4 at 0.25, 0.5; #1 at 1.5, 2, 4; #5 at 0.25, 0.5; #11 at 1.5 to 4;
  #9 both ways. Existence alone proves nothing: what #9 used is that the potential is heavy
  toward the side whose far end is fixed (so it is bounded below) **and** that the head comes
  back to a fixed cell after every excursion (so it cannot drift off to the light side).
- **#5 [dead, for this route].** Heavy toward the blank left (`lam < 1`), the frontier moves left
  a cell a visit, so nothing bounds the potential below; asking for a positive floor at visits
  (`kap(B, frontier) >= 1`, `phi >= 0`) is infeasible for every window, even restricted to the
  windows that occur in runs from the exempt set (20,023 of them at `w = 4, c = 2`). It has to
  be: a floor at visits bounds the number of visits by a constant, and #5's visits are not
  bounded. Heavy toward the word (`lam > 1`, where the far end is fixed) is infeasible too, on
  observed windows. So #5 needs its pass map proved, with a measure over visits.
- Why each return of #5 is exactly one cell further left [hand]: the first step writes a 1 at
  the frontier `p`; only `A1`/`B1` can erase it, and both move to `p - 1`, where every cell to the
  left is still blank, so the run is there either exempt again (`B`) or in the closed cycler
  (`A`). Until then the head stays at or right of `p`.

### #5: the visit word falls read from its far end [ran], not yet a measure [open]

Scratch `rlex5.py`, `long5.py`. Read the word at a visit as a binary number with its **far
(right) end most significant**, in absolute cells (the far end never moves). At every one of
9,012 consecutive visit pairs (every word to 14 cells, 3,000 random words to 50) the highest
cell that differs went **1 → 0**, so the number falls at every visit, both exceptions to the
count of 1s included (`(6, 3, 18, 10, 1, 7) → (5, 6, 2, 2, 2, 2, 12, 5, 7)`: the 1 at 41 goes,
the far ones stay). The highest difference sits 2, 5, 7 or 8+ cells right of the current
frontier and never left of the first frontier + 2.

This is not well founded by itself: the word gains a cell on the left at every visit, and
read from the right `1 > 01 > 001 > …` descends forever (a highest 1 that steps left with the
frontier, a left-moving glider). What would close it is either that the highest difference
never falls left of the first frontier (then the cells from the first frontier rightwards fall
in a finite order), or a count that falls alongside. Both need the pass itself: the right
phase strides `00 → 101` and ends at `B` on a 1 (absorbs it, restarts one cell on), `01`
(halt), `10` (`→ 001`, eraser `A`, and with `0001` ahead the glider `B 0001 → 1 B 0001`, a cell
per 9 steps), or `11` (`→ 000`, eraser `B`); the eraser `B` turns each trail triple `101`
into `010` and stays `B`, the eraser `A` stops on the triple's 0 and restarts the right phase.
A count potential with windows (λ = 1, `phi >= 0`, non-increasing at every step, falling at
the frontier step; `potcount.py`) is infeasible up to `w = 4, c = 2`, observed windows only.

### A lead for #11 [ran]

The #9 route needs a potential heavy toward a fixed far end and passes that keep coming back
to a fixed cell. #11 (`C:[0]000100.*`, frontier on the blank left) has step potentials heavy
to the right (`lam` 1.5 to 4, above), and on 400 random words (10 to 40 cells; scratch
`reach.py`) **every pass after the first reaches at least 9 cells right of the first
frontier**, back into the original word, while the frontier walks left (1 or 2 cells a visit in
the traces, `tr11.py`). If the far right end stays put until the run settles and that return is
proved, #11 closes the way #9 did: each pass costs at least `eps · lam^9`. Unproved [open]; the
same probe on #1 ran out of time (its runs are long), and #5 fails it by the LP above.

## few5 lane (2026-12-29): #11, #5, then #1, #12, #4

Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/few5/` (`sim11.py`, `pmap11.py` the
pass map on gap lists, `rules11c.py` its rule table, C enumerators `sim11.c`, `hc11.c`,
`climb11c.c`).

### #11: a step potential with one cell weight [hand]

`A`: 0 halts, 1 → 0LB. `B`: 0 → 1RC, 1 → 0LD. `C`: 0 → 1RB, 1 → 0RC. `D`: 0 → 0LC, 1 → 1LA.
evtc's closed set is `C:.*[0]`, `B:.*[0]` (striding right over blanks) and a left-moving cycler
`D:1[1]0.*`, `B:11[1].*`, `C:1[0]1.*`, `A:[1]10.*`, `B:[0]01.*`; the rank with `C:[0]000100.*`
exempt has 11 levels (0.06 s).

`Phi = 8 sum_i f(i) 2^i + kap(q) 2^p` with `kap = (A -12, B -10, C -11, D -5)` falls at every
moving step by at least `2^p / 2` (A1 −1, B0 −4, B1 −1/2, C0 −1, C1 −19, D0 −1/2, D1 −1, in units
of `2^p`), from any tape: the LP's window-1 solution at `lam = 2`, made integral by hand. For a
fixed cell `P`, the truncation `Psi_P = 8 sum_{i>=P} f(i) 2^(i-P) + (kap(q) 2^(p-P) if p >= P,
else G)` with any `G` in `(-10, -5]` is an integer that never rises (steps left of `P` leave it
alone, steps out of `[P, oo)` cost `8(w-x) + G - kap(q) <= 0`, steps in cost `kap(q') - G < 0`)
and falls at every step into `[P, oo)`. It is bounded below while the run is unsettled, since the
head enters the blank right end only in `B` or `C`, which is the closed set. So `hE` follows from
**every pass between two visits reaching a fixed cell `P`** — no invariant is needed for the
monotone part.

### #11: what the passes do [hand, ran]

The gadgets (all from the table):

- *Right phase:* `C`/`B` going right complement every cell; the state is `C` after an even number
  of 0s read, and the phase turns at the first 1 read in `B`, i.e. at the end of the first odd gap
  (`B` erases that 1, `D` steps back onto the last cell of the gap, now 1).
- *Left phase:* `D`, `A`, `B` going left over 1s keep, erase, erase. Over a run of `k` ones the
  outcome is fixed by `k mod 3`: `D` on the bounding 0 (bounce: `C` one cell further left), `A` on
  it (halt), `B` on it (writes 1, `C` turns right). With `k` odd (a complemented odd gap),
  `k ≡ 1 (6)` halts, `k ≡ 3 (6)` bounces, `k ≡ 5 (6)` turns.
- *Glider:* `C` on a 1 followed by `0 0 0 1` erases, refills, turns and bounces back one cell
  left in 9 steps, eating a run of 1s; at the first 0 it becomes a *launch*: `C` on 0 followed
  by `0 0 0 1 0 0`, the exempt shape with any left context. The visit is a launch on blank left.

In gap lists (`V(g1, g2, ...)`: the visit's `0000 1` then `0^g1 1 0^g2 1 ...`, `g1 >= 2`;
`pmap11.py`) the pass map rewrites a prefix and adds one to the next gap. Exact rule families
(`rules11c.py`, every list of three gaps up to 17):

- `(3, c, R) → (c+5, R)`, frontier −1; `(6m+5, c, R) → (2, 3, 2^(2m), c+1, R)`, −2;
  `(6m+3, c, R) → (6, 2^(2m-1), c+1, R)` for `m >= 1`, −1; `g1 ≡ 1 (6)` halts.
- `(6n+4, 6m+5, c, R) → (6, 2^(2n), 3, 2^(2m), c+1, R)`, −1;
  `(6n+6, 6m+5, c, R) → (2, 3, 2^(2n+1), 3, 2^(2m), c+1, R)`, −2.
- Longer prefixes (`(2, 3, 0, c) → (c+9)`, `(2, 3, 6, c) → (10, 2, c+1)`, `(4, 3, 4, c) →
  (10, 2, c+1)`, `(10, 2, 3, 0, 0, c) → (10, 2, 2, 2, c+1)`, ...) come from sub-launches: a
  bounce at an odd gap `≡ 3 (6)` sends a glider back through the even gap before it, which
  launches again one gap further left, and so on to the frontier.

**Visits are bounded [ran].** Every word to 22 free cells: at most 5 returns; hill-climbing at
30, 60, 120 and 200 cells: at most 6. The chains run through one shape sequence,
`(5, ...)` → `(2, 3, ...)` → `(10, 2|3|4|5, ...)` → `(10, 2, 2, 2, ...)` or `(6, 2, 2, 3, ...)` →
`(6, 2, 2, 3, 2, 3, ...)` → `(2, 3, 2, 3, 2, 3, ...)`, and the last halts (its bounce gap
`2 + 1 + 2 = 5` turns, and the final left phase over the frontier's ten 1s ends on `A`). So the
"counter" here has a bounded capacity and the visits are a bounded chain, not a counter that
grows with the word. Every returning pass after the first reaches at least 9 cells right of
the first frontier (exhaustive to 22 free cells, confirming few3's random probe), and the highest
changed cell of a returning pass is at least 10 cells right of its own frontier; it is not
monotone across passes (967 of 333,543 returning passes move it left, by up to 9).

**Count potentials are infeasible [ran]** (`cnt11.py`: `lam = 1`, non-increasing at every observed
step, falling at visits, windows to `w = 5, c = 2`), and no simple count (odd gaps, gaps by residue,
gap total, number of 1s) falls at every visit (`meas11.py`).

**Narrower exemptions don't rank [ran]:** the children `C:[0]0001000.*`, `C:[0]0001001.*` and three
grandchildren each leave 15 to 27 transitions.

### #11: dead ends for the reach claim [ran]

The reduction above needs every pass after the first to reach `f0 + 9`. Neither of the obvious
monotone quantities gives it: the first turn of a pass (the end of its first odd gap) is not
monotone across passes (`turn11.c`, 255,985 passes to 18 free cells, drops of up to 16) and
falls below `f0 + 9`; later passes need not reach the first pass's turn or its highest changed
cell (`reacht0.c`, `reachhc.c`, every word to 20 free cells: shortfalls of up to 10). A window
`[f0 - L, P)` with the right part replaced by an adversary that returns in any state lets the
visits drift left without bound (`window11.py`, `window11b.py`), so the claim needs what the
right part actually sends back. The visit-prefix graph (first three or four gaps, capped at 20,
visits after the first, 20,000 random chains) has no cycle (`graph11.py`), but the remaining
chain length is not a function of the first three gaps. The pass itself is a cascade of
launches leftwards through the complemented prefix (a bounce at an odd gap `≡ 3 (6)` sends a
glider through the even gap before it, which launches again at the separator before that, and
so on to the frontier), so a proof has to formalize the cascade. Not attempted in Lean.

### #4: one 1 fewer on the even cells at every visit [ran, hand]

`1LB---_1LC0LA_1LB0RD_0RB1RC`. `A`: 0 → 1LB, 1 halts. `B`: 0 → 1LC, 1 → 0LA. `C`: 0 → 1LB,
1 → 0RD. `D`: 0 → 0RB, 1 → 1RC. Exempt `C:.*0101[0]` (11 levels over evtc's 34 patterns,
0.8 s). Read the left word from the frontier `p` in pairs `(r_j, l_j)` = cells
`(p-1-2j, p-2-2j)`; the exempt shape is `(1,0),(1,0),...`.

- *Walk:* `B` reads a pair `r` first, then `l`: `(0,0) → (1,1)`, `(1,0) → (0,1)` and on to the
  next pair; `(1,1)` halts; `(0,1)` turns: `D` on the `r` cell (now 1), the `l` cell erased.
  So the walk passes every pair with `l = 0` and stops at the first `l = 1`. Off the end of the
  word it is the closed `B:[0].*`/`C:[0].*`.
- *Zigzag:* back to the right over the converted pairs `(¬r, 1)`, in two modes: `P'` (`D` on
  an `r` cell, left `0 1 …`) and `Q` (`B` on an `r` cell, left `0 0 1 …`, the 1 a pending `l`).
  Per pair `c = ¬r`: `P'(1) → P'` in 2 steps, `P'(0) → Q` in 8, `Q(1) → Q` in 14, `Q(0) → P'`
  in 8, each consuming the next pair and clearing the `l` behind it. At the frontier `P'(0)`
  ends in the visit at `p + 2` (15 steps) and `Q(0)` in the closed `C:.*100101[0]` at `p + 3`
  (16 steps): the visit comes back exactly when the `r` bits between the turn and the `0101`
  have odd parity.
- *Result:* the new visit's pairs up to the turn all have `l = 0`, and the pairs beyond the turn
  are untouched. So the number of 1s on the even cells (`l` cells) falls by one at every visit,
  which bounds the visits. Checked by simulation on every word to 18 cells (88,885 passes,
  `s4b.c`) and the pass map in pairs on 20,000 random words to 34 cells (`pass4.py`); the four
  mode transitions and the two ends are checked on tapes with a symbolic tail (`zz4b.py`).

### #4 closed in Lean [lean]

`lean/Decidability/M4N2/Few/F4.lean`, 435 lines, in `FewBatch`; row in
`decidability/data/4x2-few-proved.tsv`. The certificate is the tool's output unchanged (evtc's
closed set, saved as `decidability/docket4x2/few/c4.txt`; `C:.*0101[0]` exempt; 11 levels). The
hand part follows the reading above: `run_start` and `run_pass` (the walk), `turn`, the four
zigzag steps and two ends, each a fixed number of steps on a tape with symbolic tails (`rfl`),
`zig` by induction on the converted pairs, `walk` by structural recursion on the word, and
`visits` by induction on `cO` (the 1s on the `l` cells past the first two pairs). The exempt
classes decode by `decide` over the left automaton's 16 states, four cells deep. `lake build
FewBatch` under the heavy-build lock: F4 in 9.2 s, 9.4 s wall for the batch, 2.4 GB peak;
`#print axioms` gives `[propext, Quot.sound]`; `code_eq` (4,119,140,237) by `decide +kernel`.
Scripts copied to `decidability/docket4x2/few/` (`pass4.py`, `zz4b.py`; the C enumerator `s4b.c` is in the few5 scratchpad, `*.c` being ignored here).

### The other four: what the #4 lens finds [ran]

Scratch `meas2.py`, `measlp.py`, `measlex.py`, `maxv.py` (few5 scratchpad; runs stop at evtc's
closed sets). At consecutive visits on random words to 26 cells, measured: 1s in all, 1s on
each residue class mod 2 and 3 (absolute, and relative to the frontier), adjacent `11` pairs,
runs of 1s; and the extent of each pass.

- **No residue count falls at every visit** on #1, #5, #11 or #12, the way the `l` cells do on
  #4 (192 of 192 there). The nonnegative-LP over these counts is infeasible for #1 and #11; for
  #12 and #5 it finds mixtures of absolute mod-2 and mod-3 classes, which look like fits to
  chains of at most three or four visits rather than a mechanism.
- **Adjacent `11`s never increase** from one visit to the next on #4, #5, #11 and #12 (all 534,
  638 and 430 pairs for #5, #11, #12), but they stay level on about half the pairs of #11 and a
  quarter of #12, and nothing simple falls on those.
- **Visits stay few as words grow** on #1 and #5 (random words of 20, 40 and 80 cells: at most
  4 returns each, the same at every length), so #1 is a bounded chain like #11 and #12. #1's
  first pass rewrites a short prefix into `0 1 1` / `0 1` units and the later visits run
  through near-canonical prefixes (`0011011011010101101100…`); #5's passes are a glider
  `1 B 0001` stepping right a cell per 9 steps.

## few7 lane (2026-12-29): #11, then #12

Scripts: `decidability/docket4x2/few7/`. For #11, `fsim.py` is a fast simulator with gap
lists at visits, `hcell.py` keeps the tape at each visit, `sweeps.py` and `signals.py` trace
sweeps and signals, and `nonmax.py`, `imgs.py`, `runs.py` look at records. For #12, `f12.py`
simulates, `rmono.py` checks the lemma, and `p12k.py` and `rightend*.py` look at passes.
`farruns.py` generates side automata for few2's `desc2`.

### #11 as a sweep machine [hand]

`A`: 0 halts, 1 → 0LB. `B`: 0 → 1RC, 1 → 0LD. `C`: 0 → 1RB, 1 → 0RC. `D`: 0 → 0LC, 1 → 1LA.
The run is an alternation of two sweeps, with no other behaviour:

- **R-sweep from `s`** (`C` at `s`): complements every cell from `s` to the first 1 that has an
  odd number of 0s between `s` and it (`C` after an even count, `B` after an odd one; `B` on a 1
  turns). That 1 is erased (its complement too), and `D` starts on the cell left of it, which is
  always a 1 (`B` is entered only by `C` reading a 0). Equivalently: the gaps from `s` are passed
  while even, and the sweep turns at the separator after the first odd gap.
- **L-sweep** (`D` on a 1): over the maximal 1-run ending there, `D`, `A`, `B` keep, erase,
  erase, so the run becomes `…001001` read from its right end, and at the bounding 0 `u` the run
  length `L` decides: `L ≡ 0 (3)`: `D` on `u`, next an R-sweep from `u − 1` (a *bounce*);
  `L ≡ 1`: `A` on `u`, halt; `L ≡ 2`: `B` on `u` writes 1, next an R-sweep from `u + 1`, which
  turns at once (cell `u + 1` is 0, `u + 2` is 1), so the next L-sweep covers `u + 1`, `u` and
  the 1-run left of `u` (a *B-turn*).
- A bounce onto a 1 is the glider (`1 0001 → 0001 0`, nine steps, an R-sweep of four cells and an
  L-sweep of three); a bounce onto a 0 followed by `0001` is a *launch*, an R-sweep that starts
  like the visit. A visit is a launch with blank left.

### #11: the pass as signals between separators [hand, ran]

Write a launch at `x` (`C` on a 0, then `000 1`) with a 1-run of length `a` left of `x` bounded by
a 0 at `y` (`a = 0`, `y = x - 1` for a visit), and its word as separators `S_0 = x + 4`, `S_1`,
… with gaps `g_1, g_2, …` (`Z_j` the gap left of `S_j`; `Z_0` is the four cells `x..x+3` plus the
`a`-run). The R-sweep complements to `S_k`, `g_k` the first odd gap, and from then on the run is
a **signal moving left one separator at a time**, of three kinds, with the cells right of it
in a fixed form:

- `B_j` (`B` writes 1 at `S_j`; right of `S_j`: `0 1 (001)^m X`): sweeps `S_j + 1`, `S_j`, `Z_j`,
  `L = g_j + 2`: `g_j ≡ 0 (6)` → `B_{j-1}`, `≡ 4` → `D_{j-1}`, `≡ 2` → halt.
- `D_j` (`D` on the 0 at `S_j`; right: `(001)^n X`): the glider eats `Z_j` → `Lch_{j-1}` with
  right `0001 0^{g_j} (001)^{n-1} X`.
- `Lch_j` (a launch at `S_j` with context `Z_j`): recursively a launch with `a = g_j`; it comes
  back at its own `S_0' = S_j + 4` as `D'` (glider eats `4 + g_j` → `Lch_{j-1}`), `B'`
  (`L = 6 + g_j`: `g_j ≡ 0` → `D_{j-1}`, `≡ 2` → `B_{j-1}`, `≡ 4` → halt), or `Lch'` (a launch at
  `S_j + 4` with context `4 + g_j`).
- The first signal, from the L-sweep over `Z_k`: `g_k ≡ 1 (6)` halt, `≡ 3` → `D_{k-1}`,
  `≡ 5` → `B_{k-1}`. `X` is always `0 (001)^{m_1} 0 (001)^{m_2} … 0 U`, `U` the cells right of
  `S_k` untouched.
- For `j = 0` the run is `Z_0` (`4 + a` cells) and the signal lands at `y`.

Checked against the TM on the traces of `signals.py` (sweeps and compressed gliders).

**When a visit returns.** At the visit (`a = 0`) the signal at `S_0` decides: `D_0` → visit at
`s − 1`; `B_0` → `L = 6` → `D` at `s − 1` → visit at `s − 2`; `Lch_0` → a *tower*: a launch at
`s + 4` with context 4, which comes back at `s + 8` and so on; level `ℓ` (launch at `s + 4ℓ`,
context `4ℓ`) returns `D` → visit at `s − 1` (first gap `≥ 5 + 4ℓ`, `6 + 4ℓ` mostly), `B` →
`L = 6 + 4ℓ`: `ℓ ≡ 0 (3)` visit at `s − 2` (word `(2^{(2+4ℓ)/3}, 3, …)`), `ℓ ≡ 1` halt,
`ℓ ≡ 2` the left cycler; `Lch` → level `ℓ + 1`. So every return is one or two cells left, and
the next word starts with a long even gap (`6, 10, 14, …`) or with 2s and a 3.

**`(2, 3, …)` in closed form.** `V(2, 3, g_3, R)`: `D_1`, glider over `Z_1`, launch at `S_0`
with context 4 and word `(3 + g_3, R)`: `g_3 ≡ 0 (6)` returns at `s − 1` (`(2,3,0,c,R) → (c+9,R)`,
`(2,3,6m,c,R) → (10, 2^{2m−1}, c+1, R)`), `g_3 ≡ 2, 4 (6)` halts, `g_3` odd goes on into `R`. In
particular `(2, 3, 2, …)`, the shape every long chain ends in, always halts.

### #11: windows at a fixed cell [ran]

With `f_0 = 0` the first frontier, the cells `[f_k, 9)` at visit `k ≥ 1` take only 14 values
over every word to 18 free cells and 16 over 20,000 random words of 60 (`windows.py`), and the
graph of their transitions is a DAG of depth 6 (`wgraph.py`); every pass after the first reaches
cell 9 (the first reaches 8). Each window is a long first gap (`0000 1 0^m` to the edge), `(6, …)`
or `(2, 3, …)`, and in each the R-sweep or the first sub-launch crosses cell 9, except
`(2, 3, 2, …)` at depth `≤ −4`, which halts.

**Why this is not yet a proof [dead, two ways].** The windows' successors depend on what comes
back from right of cell 9. (1) An adversary that may return the head at cell 8 in any state at
any time (`winmach.py`) drives the frontier left without bound, and by depth −20 it reaches
windows such as `(6, 2, 2, 3, 2, …)` that return without crossing 9. (2) A fresh random right
part at every pass (`wlemma.py`, `wclosure.py`) also lets the frontier drift (windows to −15 and
beyond), though every pass after the first still crossed 9 in that test. What keeps real chains
short is that the right part is used up: a model of the right part has to remember it.

### #11: a chain is finite if non-record passes don't come in threes [hand, ran]

Call the reach `t_k` of the pass from visit `k` (its rightmost cell, which is also its highest
changed cell: every R-sweep ends by erasing the 1 it turns on) a **record** if it exceeds every
earlier reach, and write `M_k` for the running maximum.

- **Records are finite in number [hand].** By few5's step potential (above), for a fixed cell
  `P` the integer `Ψ_P` never rises and falls at every step at a cell `≥ P`, and it is bounded
  below while the run is unsettled, so only finitely many passes reach `P`. Every record after
  the first reaches past `P = t_0`. So a chain has finitely many records, and an infinite chain
  has `t_k → −∞`.
- **So a bound on consecutive non-records finishes #11.** If at most `K` returning passes in a
  row stay at or below the running maximum, a chain with infinitely many returns has
  infinitely many records, a contradiction. In Lean this is a lexicographic measure:
  (`Ψ_{t_0}`, non-records left in the current streak).
- **`K = 2` in every run seen [ran].** `runs.py`: 200,000 random 24-cell words, longest streak
  2 (5 words, all of the family `0 1^{11} 0^5 …`); 20,000 of 40 cells and 6,000 of 80, at most 1
  (`nonmax.py`); exhaustively to 18 free cells, one streak of 2 (`011111111111000001`, reaches
  `8, 9, 24, 23, 19`).
- **A non-record pass is a cascade of `B`/`D` signals with no launch [ran, hand].** The visit
  windows `[f_k + 5, M_k]` (the gap list, then `|` and `M − (last 1)`) that lead to one, and the
  window after it, over all the runs above. Each is a clean rewrite of the prefix up to the first
  odd gap, with the rest kept:

  | before | after | next pass |
  |---|---|---|
  | `(6, 5 \| 1)` | `(2, 3, 2, 3 \| 2)`, at `f − 2` | halts |
  | `(10, 5 \| 1)` | `(6, 2, 2, 3 \| 2)` | ends or record |
  | `(6, 3, 2, x \| 1)`, `x = 2..5` | `(10, 2, x + 1 \| 1)` | ends |
  | `(6, 5, 2, x \| 1)`, `x = 2, 3` | `(2, 3, 2, 3, 3, x \| 1)` | halts |
  | `(10, 5, 2, x \| 1)`, `x = 2, 3` | `(6, 2, 2, 3, 3, x \| 1)` | ends |
  | `(6, 2, 2, 3, 2, x \| 1)`, `x = 2, 3` | `(2, 3, 2, 3, 2, 3, x + 1 \| 1)` | halts |
  | `(6, 11 \| 1)` | `(2, 3, 2, 3, 2, 2 \| 2)` | halts |
  | `(10, 11 \| 1)` | `(6, 2, 2, 3, 2, 2 \| 2)` | non-record, to `(2, 3, 2, 3, 2, 3, 3 \| 2)`, halts |

  The windows after a record all have tail `| 1` (the reach cell is 0, the cell left of it 1).
  Their first gap is `2, 6, 10, 14` or `18` (`imgs.py`; `(4j + 2, …)` and `(2, 3, …)`, as the
  tower predicts). Non-records come only from windows whose first odd gap closes a prefix
  `(4j + 2, odd)` or `(6, 2^i, 3, …)`. From `(2, 3, 2, …)` every pass halts (above). From `(10, 2, …)` and
  `(6, 2, 2, 3, …)` the next pass ended or was a record in every run seen, the one exception
  being `(6, 2, 2, 3, 2, 2 | 2)` [ran, not proved].
- **What is open [open].** A paper proof of the streak bound needs the set of windows a record
  can leave, which is a statement about the cascade over an arbitrary `U`. The table above is
  the target. No proof of it yet, and no Lean.

### #11 and #12: generic descent counts fail [ran, dead]

`desc2` (few2's (4, 2) port of the `ZigzagOne` search, in the few2 scratch) on #11 with
`C:[0]000100.*` marked, left windows of 4 and right windows of 6 or 8, last runs `r432`, or
prefix plus window `pw46`: every pair has a cycle through a marked class. On #12 the glider
`(1, 2, …)` is itself a cycle of exempt configurations outside the closed set (it reaches
`C:.*0101[0]11` 14 steps after each visit, and the next visit comes at 19), so a `Descent`
count needs the glider's orbit added to the closed set first. With the glider left unmarked
(marks `100`, `1011`, `10101`, `101000`, nearest first), windows `w6`/`w8` against `w4`, `w8`,
`r432`, `pw46`, and a right automaton keeping the first runs from the far end (`farruns.py`,
up to 4 runs mod 4 plus a 5-cell window) all have cycles. In each one the left window loses the
deep part of the word on the long left walk, and the walk comes back over a left part the
automaton has rebuilt differently.

### #12: where a pass can come back [hand, ran]

**Lemma (the rightmost 1) [hand].** Let `R` be the rightmost 1 on the tape. After the first
step of a pass, `R` never decreases. `C` and `A` are entered only moving left from a cell that
holds a 1 (`B0`, `D0 → 1LC`; `C1 → 0LA`), so neither stands on `R`. The only step that erases
`R` is `B` on `R`, and it is followed by `D0 → 1LC` on `R + 1`, then `C0 → 1LB` on `R`. That is
the one way the frontier grows, leaving `1 1` at the right end with `B` on `R − 1`. Hence:

- the next exempt configuration comes exactly when the head enters `R` in state `D`. `D` is
  entered only from `B1 → 0RD` at `R − 1`, and `D1 → 1RB` puts `B` on the blank `R + 1`, with
  `R = 1` and `R − 1 = 0`;
- `B` at `R − 1` cannot have come from the right (it would need a 1 right of `R`), so it came
  from `D1 → 1RB` at `R − 2`, and that `D` came from `B1 → 0RD` at `R − 3`. **Every exempt
  configuration reached after the first step has the word `(1, k, …)` with `k ≥ 1`**: the
  nearest cells are `1 0 1 0`. This is checked in `rmono.py`: 384,036 exempt hits on 20,000
  random words, every one `1 0 1 0`, and `R` never falls outside the one-step extension.
- In 4,851 returns over every word to 14 cells, the frontier moved exactly one cell right
  every time.

**The pass from `(1, k, …)` [hand for even `k`, ran for the rest].** The opening is `B` on `p`
(`0 → 1`), `C` on `p − 1` (`1 → 0`), `A` skips `p − 2`, `B` bounces on `p − 3`, `D` on `p − 2`
(`0 → 1`), `C` on `p − 3` (`0 → 1`), and `B` at `p − 4` facing the `k` zeros. The walk fills
them alternately in `B` and `C`.

- For even `k` it bounces on the far 1, sweeps back over `1^(k+2) 0 1`, and turns twice at the
  end. That gives `(1, 2, 1^(k/2 − 1), …)`, the glider, the rule `(1, 2j, c, R) → …` above.
- For odd `k`, `C` erases the far 1 and the walk goes on into the word. It leaves
  `0 0 1^(k+2) 0 1` at the right end, and later sweeps reach that only once the `0 0` is filled.

Over every `(1, k, …)` word to 16 cells (`p12k.py`):

| from | next exempt word, or outcome |
|---|---|
| `(1, 0, c, …)` | `(1, c + 2, …)`, but it never occurs after a first step, by the lemma |
| `(1, 1, …)` | `(1, 2, 1, …)`, halt, or leaves |
| `(1, 3, …)` | `(1, 1, 2, …)`, `(1, 2, 1, …)`, halt, or leaves |
| `(1, 2j, …)`, `j ≥ 2` | `(1, 2, 1, …)`, always |
| `(1, 2j + 1, …)`, `j ≥ 2` | `(1, 2, 1, …)`, halt, or leaves |

**The level measure has to see more than `k` [ran].** Two pieces are proved for every word:
"start → `(1, k ≥ 1, …)`" (the lemma) and "`(1, 2j, …)` → glider" (the even sweep). The table
above covers only 16 cells, and with long gaps the `(1, 1, …)` row grows.

- **The adversarial right-end check.** `rightend.py` keeps the right end `0 0 1^(k+2) 0 1`
  exactly and lets the head come back from the deep word in `D` or `B` at any time, which
  over-approximates every real run. For odd `k = 3..11` every next exempt word it allows is
  `(1, 2, …)` or `(1, 1, …)`, never `(1, k' ≥ 3, …)`.
- **For `k = 1` the check allows `(1, 1, …)` again, and real runs do it too.** 823 of 60,000
  random words `(1, 1, x, deep)` came back to `(1, 1, …)`, e.g. `(1, 1, 9, 1, 1, 0, …) →
  (1, 1, 2, 1, 2, 2, 2, 5)`. Even `(1, 1, 2, …) → (1, 1, 1, …)` happens (3 of about 2,100
  random cases).
- **Chains stay at three returns all the same.** 30,000 random words with gaps up to 13 gave
  at most 3. The `(1, 1, …)` words that chains actually reach (always `(1, 1, 2, …)`, from
  `(1, 3, …)`) carry structure from the pass before. As on #11, the measure needs the image of
  a pass, here only near the right end, and the right-end check with the cells written by the
  previous pass kept exact is the natural next probe [open].

**A clean rewrite for the macro and termination lanes [hand, ran].** #12, for `j ≥ 1` and
any left part `X`, in tape order with the blank right half-tape implied:

    B on the blank right of   X 1 0^(2j) 1 0 1
      -> after 15 + 4j steps, B on the blank right of   X 0 (1 0)^j 0 1 0 1

The head ends one cell right of where it started, and `X` is never read (the walk bounces on
the 1 right of it). `j = 1` is the glider (19 steps a cell). The run takes 6 opening steps, `2j`
filling the zeros, a bounce, `2j + 2` sweeping back, and 6 turning at the end. Simulation
checked `j = 1..8` with 50 random `X` each.

## few6 lane (2026-12-29): #5, then #1

Scripts in `../docket4x2/few6/` (`sim5.py`, `ts5.py` the two-stack model below, `cmp5.py` its
check against the machine; `p1.py`, `cls1.py`, `cyc1.py`, `map1.py`, `rk2.py` for #1; the
closed sets `c1.txt`, `c5.txt`). The C enumerators (`ch5.c`, `new5.c`, `dn5.c`, `x2_5.c`, `cs5.c`,
`fs5.c`) are in the lane scratchpad `/private/tmp/claude-501/s/108434598446/scratchpad/few6/`,
`*.c` being ignored here.

### #5: visits are not bounded, and the far-end descent alone is not a measure [ran, hand]

Exhaustive over every word of `n` cells ending in 1 (`ch5.c`): the most returns are 4 at
`n` = 12-20, 5 at 24-26, 6 at 28 (`1110011101000110101000100011`). So a bound on the visits
has to grow with the word. The far-end descent (the highest changed cell goes 1 → 0) is true
on all of those, but it is a descent over words that gain a cell on the left at every visit,
which `1 > 01 > 001 > …` shows is not well founded by itself (few3's caveat stands). The
highest changed cell is not monotone either: on `0011000011` it is cell 10 at the first visit
and cell 6 at the second.

### #5 as a two-stack system [hand, ran]

The machine in macro steps. *R* is `B` on a blank, moving right; *L* is `A` or `B` walking left.
Written as `R(t, w)` with `t` a stack of tokens left of the head (`S` = `1 0 1`, `M` = `1`,
bottom at the frontier) and `w` the cells from the head rightwards (head cell first, always 0
in `R`), and `L(s, t, r)` the walker in state `s` just right of `t`'s top with `r` to its right:

```
R(t, 0000w) -> R(tS, 0w)        stride: 000 -> 101, B three cells on (3 steps)
R(t, 0001w) -> R(tM, 000w)      merge: the 1 is eaten, B one cell on (5 steps)
R(t, 001w)  -> halt
R(t, 010w)  -> L(A, t, 001w)    turn: the 1 moves one cell right
R(t, 011w)  -> L(B, t, 000w)    turn: both 1s erased
L(B, tS, r) -> L(B, t, 010r)    B passes 101 as 010
L(B, tM, r) -> L(A, t, 0r)      a lone 1 erased, B -> A
L(A, tM, r) -> L(B, t, 0r)      a lone 1 erased, A -> B
L(A, tS, r) -> R(tM, 00r)       A stops in the middle of 101: B restarts there
L(B, -, r)  -> R(-, 0r)         the next visit, one cell further left
L(A, -, r)  -> closed (A:[0].*)
```

Every left walk complements the cells it passes, and every token on the stack is `S` or `M`
(strides push `S`, merges and stops push `M`). Checked against the machine on 3,000 random
words to 40 cells: the same visit words and the same outcome every time (`cmp5.py`). The
glider of few3's notes is the loop `R(tS, 010w) -> L(A, tS, 001w) -> R(tM, 00001w) ->
R(tMS, 01w)`: the top `S` becomes `M S` and one 0 of `w` is used; on a blank `w` it is the
closed `B:.*[0]0001`. The visit words are the configurations `R(-, 0r)`, so the whole run from
a visit, every later visit included, is one run of this system, and `hE` is its termination
from `R(-, 0r)`.

The same system as a string rewriting system, for the termination tooling (`4x2-termination.md`):
a configuration is the string `⊢ t X w ⊣` with `t ∈ {S, M}*`, the head symbol `X ∈ {R, A, B}`
and `w ∈ {0, 1}*` (the cells right of the walker, or from the head cell on for `R`), blanks
implicit before `⊣`:

```
R0000 -> SR0      R0001 -> MR000    R001 -> halt     R010 -> A001     R011 -> B000
SB -> B010        MB -> A0          MA -> B0         SA -> MR00
⊢B -> ⊢R0         (the visit)       ⊢A -> closed     x⊣ -> x0⊣ (padding)
```

`hE` is: from `⊢ R 0 w ⊣`, the visit rule `⊢B -> ⊢R0` is used finitely often (every other
infinite derivation is one of the closed cyclers, which the rank already handles), a relative
termination problem. A natural-number interpretation has to give the visit rule a strict
decrease while the word grows by a cell at its left end each time.

### #5: a potential that falls at every macro step [hand], and what is still missing [open]

Call the head's next particle (the next 1 right of the head) `x` and the one after it `y`.
Merge the turn `R010` with what always follows it into one *glider step*
`R(t'S, 010w) -> R(t'MS, 01w)` (a turn to `A` with an empty stack closes at once, and with a
nonempty stack the top is always `S`: `R` lands just before a 1 only straight after a stride).
Define the *virtual tape* `V` of a configuration: for a walker, the tape itself; for `R` at
`q`, the tape with cells `q .. x-1` set to 1 and `x` set to 0 when the gap to `x` is
`≡ 2 (mod 3)` (the merge to come eats `x`), and cells `q .. y-1` set to 1 and `y` set to 0 when
it is `≡ 0` (the glider will push `x` into `y`). Compare virtual tapes lexicographically from
the far (right) end, in absolute cells. Then **`V` falls at every macro step**:

- stride: the new `V` has a 0 at `q+1` where the old had a 1, the same above;
- merge at `q`: the old `V` has the particle `x' > q+3` (or `y'`) that the new `V` zeroes;
- glider step at `q`: equal down to `q`, then 0 against 1 at `q-1`;
- turn `R011 -> B000`: 0 against 1 at `q+1`;
- walker steps only turn 1s into 0s; a stop `SA -> MR00` and a visit `⊢B -> ⊢R0` zero the
  new head's promised particle, which the old tape still has, and change nothing above it.

Each check is local (a few cells around the head). Consequences, all [hand]:

1. **The far-end descent at visits, proved.** Between two visits the highest cell that
   changes, `c*`, held a 1 and ends 0, and nothing above it changes. Directly: no macro step
   ever turns a 0 into a 1 at `c*` (a stride, merge or glider that wrote there would be
   followed by an `R` step writing higher), so `c*`'s last change is a turn `R011` at
   `c* - 2`.
2. **The pass reads only cells `≤ c*`, and `c* ≥ x2`**, the second particle of the visit word:
   the first `R` either merges `x1` and goes on to `x2`, or turns at `x1` and pushes it into
   `x2`.
3. **What is missing is well-foundedness.** The descent is over words that gain a cell on the
   left at every visit, so on its own it allows an infinite chain in which `c*` drifts left for
   ever: cells freeze from the right, and from some visit on every pass is confined to cells
   the run wrote itself left of where it started (the run from a finite word, blank beyond,
   would then be infinite too). Ruling that out is the whole of the remaining `hE`. One route:
   at every visit at most one particle lies left of the first frontier; then `x2 ≥ p0`, so
   `c* ≥ p0` and the finite word on `[p0, F]` falls at every visit (at most `2^(F-p0+1)`
   visits). It holds at every visit of every word to 28 cells (`new5.c`; also `c* ≥ p0 + 2`
   throughout), but those chains are at most 6 visits long, so it is untested where it
   matters, and the structure below suggests it is an artifact of short chains.

**Visit words after the first [hand, ran].** The walk that reaches the frontier starts at a
turn and passes its whole stack `F` without stopping, so `F` top to bottom is in `(S | MM)*`
(from `B`, after `R011`) or `M (S | MM)*` (from `A`), and the next visit word is
`conv(F) · 000 · w''` or `conv(F) · 0 · 001 · w''` with `conv` taking `S` to `010` and `MM`
to `00`. So every visit word after the first is a word in `(010 | 00)*` up to the last turn,
then the rest of the tape: its particles there have even gaps, and its first gap is
`2a + 1` for `a` bottom `MM` units (`a ≡ 0 mod 3` halts at once). On every word to 24 cells
(`fs5.c`, a C version of the two-stack model) the stacks of live passes (the next pass
returns) are `M^(2a) S` (most), `M^2 S^j M^(2b) S` (`j ≤ 4`) and `M^2 S M^4 S`; an `S`-run of
length `≥ 2` gives gaps `(3, 2, 2, …)`, which die within two passes
(`(3,2,2,R) -> (3,6,R) -> (7,…)`, halt).

**Counts do not settle it [ran].** Over a pass the 1s change by `#S(F) − D`, `D` the particles
of the visit word destroyed, and passes followed by another returning pass can gain 1s (at
26 cells: 730 passes with change 0, 93 with +1, 11 with +2, 1 with +3; `dn5.c`). The second
particle's cell can move left (`x2_5.c`), and so can `c*` from one pass to the next
(`cs5.c`), both on live chains.

### #1: the rank needs only the canonical visits exempt [ran]

Visits after the first have, after their `011`, one of five prefixes (or `0101`, which the
closed set holds): `01101010`, `01101101`, `1010101`, `10110101`, `10110110` (exhaustive over
every `011w` of 21 cells, `q1b.c`). Exempting only those, the rank search succeeds:

```bash
utmost rank ---0LB_1RC1LC_0RD0LD_1LA1RD --sweep --closed @c1.txt \
  --exempt 'B:[0]011(01101010|01101101|1010101|10110101|10110110).*'      # 59 levels, 4.9 s
utmost rank ---0LB_1RC1LC_0RD0LD_1LA1RD --sweep --closed @c1.txt \
  --exempt 'B:[0]011(10101010|10101011|011010101|1011010101|011011010101|011011011010|011011011011|101101101010|101101101101).*'
                                                                          # 48 levels
```

(`c1.txt` is evtc's 43 patterns, in `../docket4x2/few6/`.) So the first pass from an arbitrary
word needs no hand argument: `hE` comes down to these classes. Each of the five is needed
(drop any one and no rank is found; narrowing `1010101` to `10101011` or `01101010` to
`0110101011` fails too). Narrowing #5's exemption the same way fails (`B:[0]0.*`,
`B:[0]00.*`, `B:[0](00|0100).*`: no rank), as it should with unbounded visits there.

**The class graph [ran, tails to 13 cells; `cls1.py`, `map1.py`, `cyc1.py`].**

- `10110101 t` and `10110110 t` enter the closed set without reading past the prefix.
- `01101101 t -> 1010101 11 t`: 74 steps, `t` untouched in absolute cells, the visit one cell
  further left.
- `1010101 u` halts or visits `10110101`, `10110110`, `01101010` or `01101101`;
  `01101010 u` halts or visits `10110101`, `01101101` or `10110110`. These two passes read
  arbitrarily far into the tail (on tails such as `(01)^k` the reach grows with `k`), so the
  class map is not a finite case analysis.

So the cycles to rule out are `1010101 -> 01101101 -> 1010101` and
`1010101 -> 01101010 -> 01101101 -> 1010101`. From every `1010101` start (tails to 14 cells)
the class sequence is one of `halt`; `10110101`, closed; `10110110`, closed; `01101010`,
halt; `01101101 1010101` then `halt`, `01101010 halt` or `10110110 closed`. The second
`1010101` never goes to `01101101` again, although `1010101 11 u` can for other `u`: the tail
the first `1010101` pass leaves, which `01101101` carries over unchanged, is what keeps it out.
Over all words (21 cells), visits after 4 passes start `011 01101010110110` or
`011 10110110101011`, and there are none after 5. What is left for `hE` is a description of
the tails the `1010101` and `01101010` passes leave [open].

## few8 lane (2026-12-29): what a pass leaves behind, #12 first

Scripts in `../docket4x2/few8/` (`gen.py`/`pmap.py` build tapes from gap lists nearest first;
`UTMOST=… ` points the rank scripts at a built `utmost`; `c12.txt` is evtc's closed set, seed 1).

**Where this lane ends.** #12 comes down to one claim about tapes with no two adjacent 1s
(the wall lemma below, checked exhaustively to 20 cells and on random tapes to 400, unproved).
Two general lemmas carry the rest, both by hand and both checked on 9,288 passes
(`lemmas.py`): every pass erases a 1 at its lowest cell and leaves everything left of it as it
was, and leaves no `11` between that cell and the new frontier. The first holds for 30 of the
69 holes left (`lowcell.py`), #11 among them. Nothing in Lean yet.

### #12: the left walk is a two-phase transducer on gaps [hand, ran]

Write the visit word nearest first as gaps `(g1, g2, …)`. The left walk (`B`, `C`, `A` moving
left) has two phases, by where `B` stands when it enters a gap:

- *α* (`B` on the gap's second zero: `A` consumed the first). `g = 1`: a bounce (`B` reads the
  separator, `D` refills the zero, `C` the separator), then *β* in the next gap. `g` odd `≥ 3`:
  a real turn at the separator after `(g−1)/2` pairs. `g` even: pairs, then `010 → 100`, *α* in
  the next gap, or a halt if that gap is 0.
- *β* (`B` on the gap's first zero, right neighbour 1). `g` even, `0` included: a real turn at
  the separator. `g` odd: *α* in the next gap, or a halt if it is 0.

The visit itself is *α* at `g1`; `(1, k, …)` is the bounce then *β* at `k`. What the walk
writes, in tape order: an *α*-even gap becomes `0 1^(g−1) 0` (with its left separator), an
*α* bounce `1 1`, a *β*-odd gap `0 1^g`; the turn gap `1^(g−1) 0` (*α*) or `1^g` (*β*). This is
few7's "passes even gaps, turns at the first odd one" with the bounce made explicit.

### #12: the cascade after a turn goes back out into unread cells [ran]

`casc.py`/`casc2.py` run the cascade from a turn over every realizable block list (gaps to 7,
two blocks deep). Only a turn at the first block returns straight to the frontier (`Ta g`:
`(3, b) → (1, b+3)`, `(2j+1, b) → (1, 3, 1^(j−2), b+1)`; `Tb g` after a bounce: the even
rewrite). With any passed block before the turn, the cascade leaves the region on the far side
of the turn separator in `B` or `C`, into cells never read, and a new left walk starts there.
So a pass is a run of leftward *rounds* (walk, turn, local cascade, exit one gap further), then
a rightward sweep back through everything written (it leaves isolated 1s: every touched region
at a later visit has no `11`), and at the frontier sometimes a long back-excursion (up to 32
cells on random words, `sweep.py`) before the visit.

### #12: the end of the chain [ran]

- **T0 = `(1, 1, 2, 1, 2, …)` enters the glider.** From `B` on the blank right of
  `X 1 0 0 1 0 1 0 0 1 0 1 0 1` the run reaches the glider visit `(1, 2, …)` in 75 steps and
  reads nothing of `X` (3,000 random `X`). With few7's even rewrite `(1, 2j, …)` → glider,
  these are the two fixed endings.
- **Third visits.** Every non-glider third visit seen (`v2.py`, 400,000 random words of up to
  12 gaps) is T0. But second-pass endings are not only T0 and the glider: `(7, 2, 2, 11, 0, …)
  → (1, 3, 1, 3, 2, 11, …) → (1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, …)`, which then leaves.
- **"Bad" words exist, so the bound needs the image.** `(1, 1, 5, odd, …)`, `(1, 1, 3, 0, 6, …)`,
  `(1, 1, 1, 8, 3, …)` return to a visit that is neither T0 nor the glider (`badr.py`: 65 of
  100,000 random `(1, 1, …)` words of up to 25 gaps); for `k ≥ 3` it is rarer (`(1, 3, 1, 3, 2,
  …)`, 1 of 200,000). None of these is a second visit in any run seen. So the visit bound is a
  statement about the image of a pass, as the brief said, and the near prefix of a visit word
  does not decide its level.
- **Window abstractions fail.** A leveled closure (`lev.py`: least set of (class, level)
  closed under Mitm's abstract steps, a step into a visit class costing a level, glider and
  left-blank walkers cut) fails for window sides of 4, 6, 8 cells; over the meta tape
  `?^∞ [read cells] _^∞` (`meta.py`, unread cells `?`, never-visited `_`) a 6-cell window fails
  and 10 cells blow past 5M abstract states.

### #12: the right end of a pass is a finite automaton [ran]

Split the tape at the cell `b` that `A` consumes on the way into the third gap (`b = p − 2` for
a first visit `(g ≥ 2, …)`, `b = p − k − 5` for `(1, k, …)`). Left of `b` is the word `L`
(`X 1 0^(c−1)`, head `B` at its right end, phase α at gap `c`), the same for a first visit
`(c, X)` and for every `(1, k, c, X)`. Right of `b` is a short block: `R = 001` for a first
visit, `R_k = 0 0 1^(k+2) 0 1` for odd `k`. The head enters `R` only by a right move (state `B`
or `D`) and leaves it by a left move; between those `R` is a finite system, so a pass is `L`
(a transducer from exit states to entry states) against an automaton on `R` (`rauto.py`):

- `R = 001`, four states: `001 →C 101`; `101 –B→ B 111`, `101 –D→ A 011`; `011 →C 111`;
  `111 –B→` the right-runner, `111 –D→` the visit `(1, z, …)`, `z` the zeros at `L`'s right end.
- `R_1`, twelve states; `R_3`, 21; `R_5`, 42; `R_7`, 85. Every visit they make is the glider
  `(1, 2, …)` or `(1, 1, …)`: `R_1` makes `(1, 2, …)`, `(1, 1, 2 + z, …)`, `(1, 1, 1, z, …)`.
- Every visit is one cell right of the one before (the near part a visit leaves has the
  length of `R`, plus one), and so is the even rewrite's.

So after the second visit every non-glider visit is `(1, 1, …)`, and the protocol with `L` is
at most a dozen entries a pass. What `L` answers is the hard part: the first answer can go 110
cells deep, the second 58 (`lproto.py`).

### #12: a narrower exemption, with refined sides [ran]

The narrow lane's floor was `B:.*01[0]` (every visit) because it had no `--refine`. With the
side automata refined by four visit patterns the rank needs only `(1, 1, ≥1, …)` and
`(1, 5, ≥1, …)` exempt:

```bash
python3 ../docket4x2/evtc.py 0LB---_1LC0RD_1LB0LA_1LC1RB > c12.txt
utmost rank 0LB---_1LC0RD_1LB0LA_1LC1RB --sweep --closed @c12.txt \
  --exempt 'B:.*(010101|0100000101)[0]' \
  --refine 'B:.*00101[0]' --refine 'B:.*110101[0]' --refine 'B:.*0010101[0]' --refine 'B:.*1010101[0]'
                                                     # 9 levels, 0.3 s
utmost rank … --exempt 'B:.*10(00)*101[0]' --refine 'B:.*00101[0]'   # every (1, odd), 10 levels
```

The four refines are minimal for that exemption (`minref.py`). `(1, 3, …)` and the first
visits `(g ≥ 2, …)` need no exemption. The search is not monotone: adding a further exempt
pattern (`B:.*11.*01[0]`) or a refine for it loses the rank. The greedy narrowing
(`greedy.py`) splits `(1, 1, …)` into every context and drops none, so it stays exempt whole.
This narrows `hE` without changing what it needs, since the argument below treats all visits
alike; it matters to a class-graph proof in the style of few6's #1.

### #12: every pass erases a 1 at its lowest cell, and leaves isolated 1s [hand, ran]

Two facts about the table: **every transition on 0 moves left** (`A0`, `B0`, `C0`, `D0`), and
`D` is entered only by a right move (`B1 → 0RD`). So every right move reads a 1, and the right
moves are `B1 → 0RD` and `D1 → 1RB`.

*Lowest cell.* Take any stretch of the run that starts and ends right of its lowest cell `lo`.
The head comes to `lo` by a left move, so in `A`, `B` or `C`, and has to leave to the right, so
it is in `B` reading 1: it writes 0. Coming back later it would read that 0 and move left of
`lo`. So `lo` is visited once, goes 1 → 0, and nothing left of `lo` is read. Between two visits
the leftmost changed cell is `lo` and it falls 1 → 0: the tape read from its left end falls
lexicographically at every visit (`lexd.py`, every pair of visits seen).

*Isolated 1s.* The head ends right of every cell in `[lo, p')`, so it leaves each of them for
the last time by a right move, in order. If it leaves `x` in `D` (writing 1) it is at `x + 1` in
`B` and never again at `x`; `B` there must read 1 (`B0` moves left), writes 0, and any later
arrival would read 0 and move left onto `x`. So a 1 left behind is followed by a 0, and the
region from `lo` to the new frontier has no `11` and starts with the 0 at `lo`.

### #12: what is left, the wall lemma on isolated-1 tapes [ran, open]

**Wall lemma.** Let `T` have no `11` and end in `0 1` (the visit shape). From
`B` on the blank right of `… 0 T`, the run either reaches the 0 left of `T` or enters the closed
set (or halts), possibly after further visits.

The wall lemma gives #12. Take a chain of visits that never settles, and let `lo_i` be the
lowest cell of pass `i`. After pass `i` the tape is `U 0 T_i` with `T_i` isolated-1 (above),
and the run reads nothing of `U` until it reaches the 0, so the wall lemma (read with `U`
arbitrary) sends some later pass `j` below it: `lo_j < lo_i`. Repeating gives a strictly
falling sequence of `lo`s. Every `lo` holds a 1 when it is reached, and the leftmost 1 never
moves left (nothing left of `lo` changes), so the sequence is bounded below. Contradiction.
With `U` blank the lemma says every visit whose whole word is isolated-1 settles, since past
the 0 the head is on blanks with blank to its left, which is in the closed set.

Checks (`wall2.py`, `wall3.py`): every isolated-1 `T` to 20 cells ending `0101` and to 18 ending
`01` (outcomes: the wall, the glider, the right-runner, never a fourth visit), and 8,000 random
isolated-1 `T` to 400 cells. Some do return first (`T = 101010001000101`, 170 of 17,709), always
to `(1, 1, 1, 2, 1, 2, g ≥ 2, …)` (`isodepth.py`), and the pass from there reaches the wall or
the glider. By gap lists (`isorule1.py`, `isov.py`: every `(1, odd, …)` of up to 8 gaps, each 1 to 5),
the first pass on an isolated-1 tape reaches the wall (53,048), the glider (3,063), the
right-runner (946), or returns once (1,536): to T0 `(1, 1, 2, 1, 2, …)`, which enters the glider,
or to `(1, 1, 1, 2, 1, 2, …)`, `(1, 1, 1, 1, 2, 1, 2, …)` or `(1, 1, 1, 1, 1, 2, 1, …)`, whose
passes reach the wall or the right-runner. So a hand proof has three parts: the pass on an
isolated-1 tape lands in that list, T0 (done, 75 steps), and those three shapes.
Without the isolated-1 condition the lemma is false (1,720 of 6,763 tapes to 16
cells return to a non-glider visit first), so the condition is doing the work. Data on real
chains agrees: every pass that returns to a non-glider visit goes at least as deep as the pass
before it (`lodesc.py`, 116 of 116; the exceptions all end in the glider or the right-runner).

Routes to the wall lemma [open]: (a) a hand proof of the left walk over gaps `≥ 1` (no gap 0
means no halts in the walk, turns at α-odd `≥ 3` or β-even, then the cascade), (b) a rank over
the reachable set from isolated-1 visits, which `utmost rank` cannot express as is: it ranks
every configuration, and exempting visits with a `11` loses the rank (above). It needs a
"start set" `S` (closed under the machine except into settled) with the complement exempt, and
`Rank.reaches_of_exempt` with `stop = settled ∨ ¬S` gives the Lean side; `S`'s closure is a
new check.

### For the tooling lanes: the lowest-cell descent

The first lemma needs only this of a table (left version): every state entered by a left move
has its 0-transition moving left (or halting) and its 1-transition, if it moves right, writing
0. The mirror for passes to the right swaps the sides. `lowcell.py` finds it on one side for 30
of the 69 holes left (13 left, 17 right), #12, #11 and T20 among them; #1 and #5 fail it. Where it holds, any stretch of the
run that starts and ends inside its extreme cell erases a 1 there and reads nothing beyond, so
visit chains fall in the lexicographic order read from the far end, and a chain is finite as
soon as the passes keep coming back below a fixed cell. The second lemma (what the last
departures leave behind) is a small automaton over the right-moving transitions and could be
computed per machine the same way; for #12 it is "no `11`".

## lowcell lane (2026-12-29): the low-cell lemma in Lean, then #12

### The general lemma [lean]

`lean/Utmost/LowCell.lean` (default build, imports only `Utmost.Position`; all theorems on
`[propext, Quot.sound]`). Positions are `PConf`'s.

- `Cond M` (left version, decidable): a state some move to the left leads to moves right only on
  a non-blank, and then writes the blank. `CondR M := Cond M.reflect` is the right version.
- `Pass M c t lo`: `t` non-halting steps from `c`, `lo` the lowest cell reached, the start and
  the end right of it. `lowest`: `c.f lo` is non-blank, it is blank at the end, it is visited
  exactly once, and no cell left of `lo` changes. `lowest_right` is the mirror (`PassR`).
- `IsoCond M` (decidable): a move right writing a non-blank enters a state whose moves right
  write the blank. `isolated`: at the end of any stretch, a non-blank at `x` (a cell the head
  has been at or left of, with `x + 1` left of the head) is followed by a blank. For #12 this
  is "no `11` between the lowest cell and the head". `isolated_right` is the mirror.
- `window f b k`: cells `b .. b+k-1` read as a base-`n` number, `b` most significant.
  `window_falls`: if nothing left of `b` is non-blank at the start of a pass, then `b ≤ lo`,
  and for `lo < z` the window `[b, z)` falls; nothing left of `b` becomes non-blank.
- `descent` (and `descent_right`): with `P` a visit predicate and `S` a "settles" predicate
  that a run inherits from any later point, if every visit with nothing non-blank left of `b`
  settles or makes a `Pass` with `lo < z` ending at a visit, every such visit settles. This is
  the statement for "passes keep coming back below a fixed cell".
- `iter_ofTape`: the positional run follows the zipper run while it does not halt, for moving
  between `Rank.Reaches` statements and `PConf` ones.

On #12 `Cond` and `IsoCond` hold by `decide` and `CondR` fails, as `lowcell.py` says.

### #12: the isolated-1 visits never halt, by a closed set [ran]

`Mitm::forward_closure` (`src/regular.rs`): the least set of classes holding a pattern's classes
and closed under the class step except into the closed set. With `UTMOST_RANK_WITHIN=1` the
`--exempt` patterns of `utmost rank` are read as such a start set, and the classes outside its
closure are exempted, so the rank has to fall only within the closure (an experiment, not
emitted as Lean yet). For #12 over evtc's 26 patterns:

```bash
UTMOST_RANK_WITHIN=1 utmost rank 0LB---_1LC0RD_1LB0LA_1LC1RB --sweep --closed @few8/c12.txt \
  --exempt 'B:(0|10)*(1|)01[0]'
# within: 388 classes reached (367 outside the closed set); joined set passes its check
```

So the visits whose whole left part is isolated-1, blank beyond (the blank-`U` case of the wall
lemma), lie in a closed set of 388 classes over the 26x11 side automata that passes
`Mitm.check`: **their runs never halt**. Every start configuration of the closure to span 12
that is outside the closed set (27,467) enters it within 100,000 steps
(`UTMOST_RANK_WITHIN_AUDIT=12`). The wall lemma needs more, that the run enters the closed set
(the glider, the right-runner, or blank-left `B:[0].*`/`C:[0].*` when it gets to the wall), and
the rank within the closure is not found: 81 transitions left at the default effort, 65 with
shapes to `5:1` and 20M conflicts (188 s), and none with the four few8 refines.

At the class level the closure does not separate visits: from the visit classes of the start
set the run reaches exactly the same visit classes again (`UTMOST_RANK_CHAIN=PATTERN`, round
after round), with windows of 4 to 8 cells on either side as well (`UTMOST_RANK_WINDOW=L,R`;
up to 257x266 side states, 32,990 classes). The real chains have at most two returns, to the
four shapes above, so what tells a return apart is not in the cells next to the head.

### #12: a potential that falls at every step, and what is left of the wall lemma [hand, ran]

**The potential.** As for #9 (few3 lane), put `Psi = sum_i f(i) 2^-i - kappa(q) 2^-p` with
`kappa = (A 1, B 6/5, C 5/4, D 1/2)`. A step `(q, s) -> (w, d, q')` at `p` changes `Psi` by
`2^-p ((w - s) + kappa(q) - kappa(q') 2^-d)`, and the seven brackets are
`A0 -7/5, B0 -3/10, B1 -1/20, C0 -3/20, C1 -7/4, D0 -1, D1 -1/10` (exact, checked in
rationals). So every step lowers `Psi` by at least `2^-p / 20`, on every configuration, with no
invariant. While the head stays at or right of a cell `z`, `Psi >= -(5/4) 2^-z`, so
`sum_t 2^-p_t <= 20 (Psi_0 + (5/4) 2^-z)`: each cell is visited finitely often, and a run that
neither halts nor reaches `z` drifts right for good (`p_t -> infinity`). The constraints are
seven linear inequalities in the four `kappa`s; the box of solutions is small (with base 2,
`kappa_B < 4/3` is forced).

**Drift gives a left-end configuration.** In a drifting run every cell `x` has a last visit,
left by a right move, so by `B1 -> 0RD` or `D1 -> 1RB`. After `D1` at `x` the head is in `B`
at `x + 1` and must read 1 (else `B0 -> 1LC` brings it back to `x`), so some `x` is left last by
`B1`. Then the head is in `D` at `y = x + 1` and never again at or left of `x`: `D` must read 1
(`D0` goes back to `x`), then `B` at `y + 1` must read 1 (`B0 -> 1LC`, `C1 -> 0LA` goes back).
Replace everything left of `y` by blanks: the configuration is in `D:[1]1.*` (`D` at the left end
of the tape on `1 1`), its run is the drifting run's on the cells `>= y`, and it never reaches
`y - 1`. If it enters the closed set, the drifting run does too: every left part of evtc's
patterns except `B:[0].*` and `C:[0].*` begins with `.*` and has at most one 0 beyond its last 1
(all 24 read off `few8/c12.txt`), so it lies in the cells `>= y - 1`, and cell `y - 1` is 0 in
both runs (`B1` wrote it); `B:[0].*` or `C:[0].*` would walk the head left over blanks to
`y - 1`.

**What this leaves.** Call **Claim N**: every configuration `D:[1]1.*` (blank left) halts or
enters the closed set. Claim N gives the wall lemma for every `T` (the isolated-1 condition is
not needed), and more: for any configuration take `z` left of the head and of every non-blank;
the run halts, drifts (and then enters the closed set by Claim N), or reaches `z`, where it is in
a state entered by a left move (`A`, `B` or `C`) on a blank with blanks to its left, which is
`B:[0].*` or `C:[0].*` within a step. So with Claim N **every configuration of #12 halts or
enters evtc's 26 patterns**, and `machineDecidedBy_of_reaches` decides #12 with no rank and no
exempt set.

Claim N on data [ran]: every `D:[1]1R` with `|R|` to 18 (262,144 configurations) enters the
closed set, none halts, the slowest in 418 steps; random `R` of 30, 60 and 120 cells likewise
(at most 641 steps). The run eats `R` from the left: `D1 -> 1RB`, `B1 -> 0RD` turn `11` into
`10`, `D` on a 0 after `1 0` steps through it (`10[D0]x -> 010[Dx]`, the right-runner's step),
and `B` on a 0 sends a left walk back over what it has written, which reaches the left end
(blank, closed) or turns.

Claim N's own runs: since a run from `D:[1]1.*` starts at its left end, the isolated-1 lemma
(`LowCell.isolated` with `lo` the start) says the cells from the left end up to the head never
hold `11`. Over evtc's automata times the no-11 automaton (`--refine 'B:(0|10)*(1|)[0].*'`) the
forward closure of `D:[1]1.*` has 404 classes and passes `Mitm.check` (without the refinement it
reaches a halting class): **no run from `D:[1]1.*` halts**. The rank within that closure is not
found (72 transitions left, default effort). Claim N by induction on `|R|` works when the drifting
run never comes back to its start cell (the next left-end configuration is `D:[1]1R[2:]`), and in
the cycles seen in the data (`[B1]1111010001101 -> [B1]111101001101 -> ...`, `R` shrinking by one
a cycle), but not when the run extends the frontier before the next left-end configuration.

Data on Claim N's chains [ran] (`docket4x2/lowcell/`: `nret.py`, `nret2.py`, `exc.py`,
`dstat.py`, `dstart.py`; `potential.py` checks the seven brackets): in the drifting runs
from `D:[1]1R` the left-end configurations come at `y_1 < y_2 < ...` with steps of 1 or 2, and
the length `F - y` of what is right of them (`F` the last 1) changes by `-2`, `-1` or `0`, never
up (10,602 steps over 3,000 runs of `|R| = 26`); it settles at 1 (the right-runner) or 5 (the
glider). The excursion from `y + 2` back to `y` extends the frontier by at most one cell (14 of
2,970), and has 1 turn in three quarters of runs but up to 61 turns. A typical chain is a gadget
that eats a run of 0s one cell a cycle (`[B1]1111010000110100 -> [B1]1111010001101 ->
[B1]111101001101 -> ...`). So Claim N looks like induction on `F - y` with something finer for
the steps that keep it, which needs the excursion understood. The rank within the closure of
`D:[1]1.*` (no-11 refine, and the ten run-length side pairs of `runsk.py` with `kL, kR` to 3) is
not found; the measure the data shows, `F - y`, is not visible to the rank, since `y` is where a
left end would be, not a mark on the tape.

### Where this leaves #12 (lowcell lane)

- Lean: `Utmost.LowCell` (default build) has the low-cell lemma, the isolated-1 lemma, the
  window descent and both mirror versions, on `[propext, Quot.sound]`; `Cond` and `IsoCond` hold
  for #12 by `decide`. Nothing #12-specific is in Lean.
- The wall lemma, in its isolated-1 form and without it, follows from Claim N; with the
  potential, Claim N decides #12 outright over evtc's 26 patterns, by
  `machineDecidedBy_of_reaches`, no rank needed.
- A Lean proof along these lines has two costs worth knowing in advance. The drift step argues
  from a run's infinite future (the last visit of a cell), so the proof that every run reaches
  the closed set comes out classical (`Classical.choice` in `decided`) unless the potential is
  turned into explicit bounds. And the transfer from the blank-left run back to the real one is
  a statement about the closed set's left automaton (left words that end in a 0 and agree up to
  it reach states that the patterns treat alike), which `decide` can check on the product of the
  automaton with itself.

## claimN lane (2026-12-29): Claim N as a recursion on the right part

Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/claimN/` (`sim.py`, `gcn.py`, `rec.py`);
copies of what matters go to `../docket4x2/claimN/`.

### Only D11 events need an argument; the potential and the drift step drop out [hand]

Write `E(y)` for a *D11 event*: `D` at `y` on a 1, cell `y + 1` a 1, cell `y - 1` a 0 (always
true for `D`, which is entered only by `B1 -> 0RD`), the left part anything. **GCN** (Claim N
with any left part): from `E(y)` the run enters the closed set before the head goes left of
`y`, or the head reaches `y - 1`. GCN follows from Claim N by the lowcell lane's transfer, and
GCN alone decides #12, with no potential and no drift:

- **LC**: from any configuration with the head at `p`, the run halts, enters the closed set,
  or reaches `p - 1`. A step on a 0 moves left, and so does `C1`. `B1` at `p` (cell `p := 0`)
  puts `D` at `p + 1`: `D0` goes back to `p` and on to `p - 1`; `D1` then `B0` comes back to
  `p` in `A` and on; `D1` then `B1` is `E(p + 1)`, and GCN brings the head back to `p`, a 0, so
  on to `p - 1`. `D1` at `p` (cell `p := 1`) puts `B` at `p + 1`: `B0` comes back in `C`, and
  `C1` goes on to `p - 1`; `B1` is the `B1` case at `p + 1`, which comes back to `p + 1` (a 0)
  and so to `p` in `B` or `C`; `C1` goes on, and `B1` is the `B1` case at `p` again, which ends
  at `p - 1`. So at most two GCN calls per LC.
- **Every configuration settles**: take `z` left of the head and of every non-blank. By LC the
  head reaches `p - 1`, `p - 2`, ..., or the run settles first; at `z` it is in `A`, `B` or
  `C` on a blank with blanks to its left, which is `B:[0].*` or `C:[0].*` within a step.
  Induction on `p - z`, constructive.

So the classical step (a run's infinite future) is not needed at all, and neither is the
potential: everything is GCN.

### The run from a D11 event is a recursion on the right part [hand, ran]

Measure from `y` and write the right part as a word `t` from `y` (trailing blanks dropped), so
`E(y)` is `t = 1 1 v`. Let `Ret(t)` be what the run does until the head first reaches `y - 1`:
the state it arrives there in, `A`, `B` or `C`, and the tape from `y` at that moment; or
`closed`. (In the blank-left run, `B:[0].*`/`C:[0].*` at a head `h >= y` count as a return:
cells `y .. h-1` are blank and the walk carries on to `y - 1`, alternating `B`, `C`.) Hand
traces of the table give, for `G(v) := Ret(1 1 v)`:

- `G(0 v) = post0(G(v))`: `110 -> 011`, the D11 at `y + 1` (five steps), then on the way back
  cell `y` is a 0 and `post0(A, w) = (B, 0w)`, `post0(B, w) = (C, 1w)`, `post0(C, w) = (B, 1w)`.
- `G(1 0 u) = (B, 1101 u)`, including `G(1) = (B, 1101)`: a bounce (nine steps).
- `G(1 1 u) = comb(G(u))`: D11 at `y + 2` with `y, y+1 = 1 0`; on the way back
  `comb(A, w) = (B, 11w)`, `comb(B, w) = (A, 01w)`, and `comb(C, w) = post0(G(w[1:]))`, a
  **relaunch**: `C` at `y + 1` writes 1, `B1` at `y`, and `D` at `y + 1` is a new D11 event over
  `1 w` (a `C` return always leaves `w[0] = 1`, written by its last `B0`).
- `G(empty) = closed` (the right-runner `D:.*0[1]1`) and `G(1101) = closed` (the glider,
  `D:.*0[1]11101`); without these two cuts the recursion loops on exactly these inputs
  (`G(1101) = post0(G(1101))`).

Checked against the machine (`docket4x2/claimN/rec.py` against `gcn.py`): every `t` to 18 cells
(262,143) and 3,000 random `t` of 12 to 82 cells, state, tape and closed outcome identical.
No run from `E(y)` halts (the isolated-1 lemma: `A1` would need `11` left of the head two
steps earlier).

**What the recursion is on the tape.** Left of the particle (the D11) the tape is the call
stack: a frame `post0` is a cell `0`, a frame `comb` is `1 0`. That is why the region left of the
head is isolated-1 (no `11`). Returns are a left-moving wave through the stack, a finite
transducer (`A/B/C` against `0`/`10`), and a relaunch turns a `10` frame into a `0` frame.

**Claim N is the termination of `G`** (with the two cuts). Every call is at a position right
of its caller, so a call stack is a strictly increasing set of positions, and each frame makes at
most two calls (a `comb` relaunches at most once). Ordering stacks by their frames from the
bottom (`active > comb > post0 > none`) every step of the recursion falls, and that order is
well-founded once positions are bounded. Positions are at most `F - 1`, `F` the last 1, and
`F` grows only at `G(1)` (a bounce at the very end: `111 -> 1101`). So:

- **A frontier bound closes Claim N.** If the frontier grows at most `c` times before a return or
  a cut, positions stay below `F_0 + c`, and the recursion (equivalently the run, by the
  potential: `<= 65 * 2^(F_0 + c + 2 - y)` steps) terminates.
- **Data on the bound [ran]** (`rec2.py`, every `v` to 14 cells): returns have at most one
  growth; closed outcomes at most two (two growths, then the glider). In lengths, `G(1 1 v)`
  calls `G(v)` (shorter by 2) and relaunches on `w[1:]`, of length `|v| + 1 + g` with `g` the
  growth inside `G(v)`; so the relaunch is shorter than its caller unless `g = 1`, and then it is
  as long. After a return with growth, the relaunch never grows again (`bg.py`, every case to
  14 cells: 140 returns, all growth 0, and 27 cuts).
- **Growth outputs end in few shapes [ran]**: every return with growth leaves a tape whose last
  five cells are `11101`, `11011`, `10111`, `01111` or `11111` (at most one 0, not last), and an
  input ending so keeps that ending, but can still grow once (`110111`), so the ending alone is
  not the invariant.
- **Dead end [ran]**: a right-end abstraction that keeps the last `K` cells exactly and lets
  particles arrive from the left in any order (`visits.py`: arrival at offset 0, straddling at
  `-1`, or the two straddling bounces) finds growth cycles for `K = 6, 8, 10`, e.g.
  `011101 -> 111011 -> 110111 -> (0)011101` with a growth each lap. They need an outside that
  keeps relaunching, so what bounds growth is the stack below the end, not the end alone.

### Claim N reduces to two lemmas about finished computations [hand, ran]

Write `G(u) ⇓ (s, w, g)` for a computation of the recursion that finishes in a return (state
`s`, output `w`, frontier growth `g = |w| - |11u|`). Two lemmas, both about pairs of *finished*
computations:

- **K'.** If `G(u) ⇓ (C, w, 1)` and `G(w[1:]) ⇓ (s', w', g')`, then `g' = 0`. By induction on
  derivations this gives **L1**: every return grows at most once (the only place growth adds up
  is a `comb` relaunch).
- **K.** If `G(u) ⇓ (C, w, 1)` and `w = 1 1 1 u'`, then `G(u')` is not `(C, ·, 1)`, except at
  `u = 01`, where `w[1:] = 1101` is the glider cut.

**They give Claim N, constructively,** by strong induction on `n = |v|`, assuming every shorter
argument finishes. `0v'` and `10u` are immediate. For `11u`, `G(u)` finishes (it's shorter).
Then:

- A cut, `A` or `B` result: done.
- `(C, w, g)`: the relaunch is `G(w[1:])`, with `|w[1:]| <= n - 1 + g`, and L1 gives `g <= 1`.
  At `g = 0` it is shorter.
- At `g = 1` it has length `n`. Write `v_1 = w[1:]`:
  - `0x` or `10x`: done as before.
  - `1101`: the glider cut.
  - `11u_1`: `G(u_1)` finishes (it's shorter). Only `(C, ·, 1)` would relaunch at length `n`
    again, and K excludes it.

So the termination question becomes a safety question about finished computations. Those can
be proved by induction on derivations once the right invariant is found.

The same argument read classically says what a counterexample would look like:
- a chain `v_0, v_1, ...` of one length `n`, with `v_i` at `y_0 + i` and one growth per link;
- the stack left behind is all `P0`, i.e. zeros;
- so it is a translated cycler of the machine, moving right one cell per link over a blank
  trail.

`kcheck.py`, every `u` to 16 cells (1,289 computations `G(u) ⇓ (C, w, 1)`):
- K' holds: every relaunch that returns has growth 0.
- K holds: an inner `(C, ·, 1)` appears once, at `u = 01`, the glider.

### Why growth is rare: the end after a growth [hand, ran]

Right after a growth (`G(1)` at `F - 2`: `111 -> 1101`) the wave `B` writes a 1 on the cell to
the left (`B0 -> 1LC`, whichever frame it is). So the tape ends `1 1 1 0 1^k` with `k = 1`, the
single 0 at `F - k`. A particle reaching this end either:

- **Bounces** at `F - k - 3` (`r = 1 0 1^k`), giving `1 1 0 1^(k+1)`. The wave then writes a 1 to
  the left again, so the end is `1 1 1 0 1^(k+1)`.
- **Passes the 0** from `F - k - 2` (`r = 0 1^k`: shift, then `11` pushes through `1^k`). It
  grows if `k` is odd and is right-runner-cut if `k` is even. At `k = 1` the arrival at `F - 3`
  needs a push from `F - 5`, which is the glider cut first.

So a second growth needs `k` to reach an odd value `>= 3` by bounces (`b-4`, `b-5`, ...). Then
a particle has to arrive *even-aligned*. A particle entering the run of 1s left of the 0 from
the left (through a shift at the run's left end) stays aligned with the run's start. It bounces
iff the run has odd length. Relaunches inside the run set their own alignment.

The data (`endvis.py`, every `v` to 14 cells; the events after the first growth at the end):
- Returning runs see only bounces `b-4 b-5 b-6 ...` (up to `b-9`), then the return.
- A second growth happens only in runs that end closed: 3 runs, `G b-4 b-5 G b-9 b-8 gl`.

So K' and K say: after a growth, the stack below never delivers an even-aligned particle to an
odd `k`. The parity of the 1-runs that the wave rebuilds is where a proof would live.

**Dead end [ran]**: abstract interpretation of `G` (`absint.py`). Words are classified by the
`K` cells nearest the frontier, exact below length `K`, with a least fixpoint of results and a
reachable-call analysis with growth-before. It is too coarse at `K = 4, 6, 8`: the return growth
reaches the cap of 3. The class of a long word forgets its left part, and the relaunch
regenerates that freely. That is the same leak as the right-end abstractions: what the
particle's alignment depends on is the stack the wave rebuilt, which a suffix class discards.

**K' as a property of words [hand, ran].** Every `C` result is `post0` applied to a `B` result:
`(B, w') -> (C, 1w')`. So the relaunch after a `C` return is `G(w')`, the run from a D11 event
two cells left of the `B` return's call, on that return's own output. So K' says the
following: if `G(z) ⇓ (B, w', 1)` and `G(w')` returns, then `G(w')` does not grow.

`relB.py`, every `z` to 15 cells:
- 915 `B` returns with growth have relaunches that are `A`, `B` or `C` with growth 0, or cut.
- After `B` returns with growth 0, relaunches do grow (1,530 of them).
- The two kinds of return share outputs (`11011101` comes from `11111`, which grows, and from
  `101101`, which doesn't). So K' is about the set of outputs `W_B1`, not about how they were
  reached.

Without relaunches, the `B`-growth outputs are exactly `X 1101` with `X` in
`{11, 001, 1101}*`, the `B -> B` loops of the prepend automaton:
- from `B`: `comb` goes to `A` with `01`, `post0` to `C` with `1`;
- from `A`: either goes to `B`, with `0` or `11`;
- from `C`: `post0` goes to `B` with `1`.

Relaunches add the outputs whose end was bounced after the growth, such as `...111011`.

## claimN2 lane (2026-12-29): K and K', then #12 in Lean

Scratch scripts go to `../docket4x2/claimN2/`. Starting from the claimN lane's recursion `G`.

**A restatement used below [hand].** `comb(C, 1w') = post0(G(w')) = G(0w')`, so for the
outer call `G(11u)` a `C` return of `G(u)` with output `1w'` turns the call into `G(0w')`
at the same cell: the word `11u` is rewritten to `0w'`, of length `|11u| + g`.

### L1 and K' are false; the growth bound to aim for is two [ran]

The claimN lane's checks stopped at 14-16 cells. `am.c` (an abstract stack machine for `G`,
below, enumerating every `v` by length) finds the first return that grows twice at 21 cells:
`G(111100110000110000111) = (B, 1100100100100100100111011)`, growth 2, confirmed on the
machine itself by `claimN/gcn.py` (return in `B`, frontier 22 -> 24, 383 steps). So L1 fails,
hence K' fails somewhere inside that run, and the strong induction of the section above does
not go through as stated. What does hold on everything run:

- every `v` to 24 cells (2^23 words each length): total growth at most 2, never 3;
- returns grow at most twice (1 at 21 cells, 3 at 22, 15 at 23, 34 at 24);
- from the configuration right after any growth, with an arbitrary stack below (all stacks to
  20 frames, `fromZ.py`), at most one further growth.

The last line is the statement to prove (**G2** below): it gives total growth at most 2 for
every run, so positions stay below `F_0 + 2`, and the run then terminates by a lexicographic
measure on the stack (below), with no K, K' or L1.

**The abstract machine [hand, ran].** The tape from `y` is a stack of frames `a = 0` (a
`post0` frame) and `b = 10` (a `comb` frame), then either the particle `11` and an input
word `x`, or a wave in state `A`/`B`/`C` and an output word `w`. Particle: `x = 0x'` pushes
`a`; `x = 11x'` pushes `b`; `x = 10x'` bounces into `(B, 1101x')`; `x = 1` grows into
`(B, 1101)`; `x = ε` and `x = 1101` are the two cuts. Wave, popping the top frame: on `a`,
`A -> B` writing `0`, `B -> C` writing `1`, `C -> B` writing `1`; on `b`, `A -> B` writing
`11`, `B -> A` writing `01`, and `C` relaunches: the frame becomes `a` and the particle reads
`w[1:]`. On an empty stack the wave returns. `am.py` matches `rec.py`'s `G` (state, output and
growth) on every `v` to 14 cells. From `B` the wave eats frame pairs from the top: `aa -> 11`,
`ab -> 001`, `bb -> 1101` (back in `B`), and `ba` relaunches, turning `ba` into `a` with the
particle reading the output so far.

**Termination from a growth bound [hand].** Order configurations by the stack word with a
marker on top, letters ordered `wave < a < b < particle`, compared lexicographically from the
bottom. A push replaces the particle marker by a frame (falls), a pop replaces a frame by the
wave marker (falls), a bounce or growth turns the particle marker into the wave marker
(falls), and a relaunch turns the top `ba` into `a` (falls at the `b`). The stack never holds
more than `L` cells, `L` the tape length from `y`, so with `L` bounded the order is
well-founded (a number below `4^(L+1)`).

### Both halves of the machine are parity scanners [hand, ran]

Read in runs, the particle and the wave each do one simple thing.

- **The particle bounces at the first odd run of 1s of its input.** It reads a `0` as `a` and
  a pair `11` as `b`, so it passes a run of 1s of even length whole (it always enters a run
  aligned: after a `0`, or at the start of its input) and bounces at the last 1 of the first
  odd run, the `1 0` there becoming `0 1`. If every run but the last is even it reaches the
  end: the last run even is the right-runner, odd is growth, and the last runs `2^+, 0, 1`
  entered at the `11 0 1` are the glider cut. Hence **growth happens exactly when some
  particle's input has all its runs of 1s even except the last, which is odd** (and the
  ending is not `1^even 0 1`).
- **The `B` wave passes a stack segment exactly when its two counts agree mod 2.** Write the
  stack from the top as segments `0^z (10)^h` (a run of `z` frames `a`, then `h` frames `b`
  above it). From `B` the wave eats `(10)^h` in pairs and then the `0`s in pairs; it comes
  out of the segment in `B` iff `z ≡ h (mod 2)`, writing `(11)^⌊z/2⌋ [001 if h odd]
  (1101)^⌊h/2⌋`, and otherwise relaunches at the segment's bottom `0` against the `b` below it
  (or returns in `C`/`A` at the stack bottom).
- **The relaunched particle re-reading those outputs** passes a segment `(z even, h = 0)`
  (pushing `b^(z/2)`), turns from aligned to offset on one segment with `h ∈ {1, 2}`, and
  bounces at the next segment with `h ≥ 1` (or at the first with `h ≥ 3`). In blocks:
  aligned `11 -> b`, `001 -> aa` then offset, `1101 -> ba` then offset; offset `11 -> b`,
  `001 ->` bounce, `1101 -> b` then bounce.

**The end region after a growth [hand, ran].** The tape ends `1101 1^j` (`j = 0` right after
the growth). A particle reaching it aligned passes: `j = 0` is the glider, `j` odd the
right-runner, `j` even `>= 2` a growth. One reaching it offset bounces there and `j` grows by
one. So a further growth needs two offset arrivals and then an aligned one, each by a
particle whose whole input before the end region has even runs of 1s ("long passes").
A family where `j` climbs without bound and nothing grows: from `Z = bbbbaaaab` the end
region `001 1101 1^j` is met aligned at the `00` again and again, each time offset at the
`1101` (`viz.py`).

**Crawlers [hand, ran].** `(…a, particle, 1101 0 Y) -> (…aa, particle, 1101 Y)` in one
bounce and one relaunch: a `1101` head eats the 0s ahead of it one cell at a time. The glider
is a crawler at the end of the tape. Both second growths traced (`Z = bbbaabaa`,
`bbaabaaaabaaaab`) are a crawler meeting `1101 · 1^(odd) 0 1^k` with `k` odd: the head's last
1 joins the odd run into an even one, and the particle passes to the end.

### G2 is false too: three growths at 58 cells [ran]

The second growth is made by **context-free gadgets**: stacks `X` such that the run from
`(Y X, B, 1101)` reaches its next growth without ever popping into `Y`, so `Y` is arbitrary
(`gadget.c`: 498 distinct tops to 20 frames). At that growth the top is mostly
`(ab)^r ba b^m`. From `(Y (ab)^r ba b^m, B, 1101)` the run is forced for a while:

- `m` odd and `r >= 2`: the right-runner (`m = 3 mod 4`) or the glider (`m = 1 mod 4`) for
  every `Y`, no growth (`testtop.c`, every `Y` to 16 frames; at `r = 1` some `Y` return, at
  `r = 0` some grow);
- `m` even: it reaches `(Y, B, (001)^(r+2) 1101 1 (1101)^(m/2 - 1))` [hand, checked]: the
  wave eats `b^m` into `(1101)^(m/2)`, relaunches at `ba`, the particle bounces at the second
  `1101`, and the wave eats `(ab)^(r+2)` into `(001)^(r+2)`.

So everything rests on how the "barrier" `(001)^s` before the end erodes under an arbitrary
`Y`, and it is not monotone in `s` (`barrier2.c`, every `Y` to 21 frames, end `11011`): growth
from some `Y` at `s = 5` (2,989 of them) and `s = 7` (2), none at `s = 6`. The gadget
`X = bbabbaaaabaaaab` (bottom to top) leaves `(ab)^5 ba bb`, i.e. `s = 7`, and with
`Y = bbbbbbabbbbbbbaabbaaa` below it the run from `(Y X, B, 1101)` grows twice more.

On the machine (`claimN/gcn.py`): `v` = the 58 cells
`1111111111110111111111111110011110001111011110000110000111` (the particle pushes `Y X` and
grows), the run from `E(0)` over `1 1 v` returns in `C` after 2,967 steps with the frontier
59 -> 62. **Total growth 3**, past the "at most two" that held on every `v` to 24 cells and
every stack to 24 frames: the exhaustive checks were simply too short for a 36-frame stack.

What this means for Claim N: any bound on total growth in terms of the input still closes it
by the lexicographic measure, but no constant bound does, as far as anything seen says. The
open question becomes whether gadgets chain (each growth consuming fresh stack below, so that
growth is bounded by something like `|v| / c`), or whether some run grows without bound.

### What is left of the growth bound [hand, ran, open]

**The floor lemma [refuted below in Lean].** In a run, let `h_i` be the lowest
stack height between growth `i` and growth `i + 1` (`i >= 1`, counting from the first growth
of `G(v)`). Below `h_i` nothing is touched in that stretch, so the stack at growth `i + 1` is
`S_i[:h_i] U` with `U` built entirely in the stretch. *Floor lemma*: if a stretch pops all the
way down to its floor and ends in a growth, the next stretch goes below that floor before it
can grow again; that is, `h_(i+1) < h_i` whenever stretch `i + 1` ends in a growth. Then the
number of growths is at most `h_1 + 2 <= |S_1| + 2`, and the lexicographic measure finishes
termination. It held on the initial tests (`floor.c`: every stack to 22 frames, 400,000 random
stacks of 60 and 300 frames, and the 36-frame stack above, `h = 21, 0`), **but that is weak
evidence**: runs with two further growths are so rare that the random runs contain none and the
exhaustive ones none below 36 frames.

Two reasons to doubt it. At a floor the last pop is a `C` relaunch, after which the stretch is
exactly `G(x)` on the relaunched word `x`, with the floor as `G`'s empty stack. So the floor
lemma says such a `G(x)` grows once and then returns: L1 restricted to the `x` that arise there,
whose ends have the post-growth shape `1^J 0 1^k` (`J >= 2`). The 21-cell L1 counterexample
ends `00111`, which is not of that shape, so it does not refute the lemma, but nothing rules out
another one that is.

**No context-free chains at short lengths [ran].** `chain.c`: for every stack `T` to 22 frames, if
`(? T, B, 1101)` grows without touching `?`, the next stretch from its result touches `?` before
growing (no chain of two). The searches for a fourth growth find nothing. Below the 36-frame
example's return (`(?, C, w)`, `|w| = 63`) there are no growths with up to 24 unknown frames
(`lazyc.c`, 2^24 branches, all still descending at the depth cap). Nothing seen grows four
times, and nothing seen runs forever; every run tested returns or reaches the two cuts.

**A closed regular set for the leveled AM [ran, dead at these sizes].** `ctl/ctl.py` has CTL
over (stack, control with a level bit, right word). The left automaton is the top `K_L` frames;
the right is the first `K_R` cells, the last `T` runs of the word (lengths exact to a cap, then
mod 2) and exact words to 4 cells. At `(4,4,3,3)` and `(8,6,4,4)` it reaches a level-1 growth.
The failure is structural. What forbids a third growth is in the stack:
- the shape `(ab)^r ba b^m` at a growth, with `m` unbounded;
- `r` large enough when `m` is even;
- for `s = 7`, the arrangement of the stack below the barrier.

A window keeps none of these, and given G2's failure there is no fixed growth level to separate
anyway.

## #5 reduced to three returns and a counter [lean, open]

`lean/Decidability/M4N2/Few/F5/`, checked by `lake build FewBatch`.
For `1LA0LB_1RC0LA_0RD1RA_1RB---` (code 3,762,747,870) the theorem
`code_decided_of_total` reduces *all* starts to totality of `Run` in
`Runs.lean`. The termination claim is open.

Scan left in A with the left word nearest first, including the cell
under the head. On reaching the first unprocessed right cell, the
return forms are A with left word `11101 x`, B with `101 x`, C with
`1101 x` and D with `01 x`. In the A case, record a potential continuation
on `1 x` and count one. A series ends with a stop or with one of
`b(k,x)`, `c(k,x)`, `d(k,x)`, where k counts these continuations.
The series stores the actual first return too. We need that return
when the next right cell is zero. At a blank right end the four return
forms all belong to the checked closed set.

Let X denote the bit 1 and Y the block 101. Write R(w) for the series
on `1 w` with w in these letters. A frame P has the following action.

```
P d(k,x) = c(k,x)
P c(k,x) = b(k,Yx)
P b(k,x) = d(k,Yx)
```

A stop propagates through all frames. Incrementing the counter is
written I. The complete recursion is

```
R(empty) = d(0,empty)
R(X)     = stop
R(XYw)   = c(0,Xw)
R(XXw)   = P R(w)
R(Yw)    = stop                      if R(w) = stop or d(k,x)
         = P^(2k+1) b(0,Xx)          if R(w) = b(k,x)
         = P^(2k+1) I R(x)           if R(w) = c(k,x)
```

Only the last line makes a second call. The two letters suffice because
the same computation can be replayed with an arbitrary suffix up to
its first use. When the added suffix begins with a zero, R(empty)
and R(X) enter the previously handled region of words. The proof in
`Region.lean` adds any finite suffix one bit at a time.

`Frontier.lean` proves a further equivalence, `total_iff`. Weight X by 1
and Y by 3. The size of an answer is the weight of x plus 4k plus
2, 3 or 1 for b, c or d respectively. Until the first empty-word rule
this size is at most the weight of the input. That gives strict descent
in the second call. For everything else, start at d(0,empty) and close
under P, PI and the returning Y rules above. PI is needed when growth
occurs in a second call. It now suffices to prove that every c(k,x)
generated this way admits a run on x. Neither a fixed limit on the
counter nor a fixed bound on growth is assumed.

### #5 has returning words with arbitrarily many leading Ys [Lean]

`Few/F5/YPump.lean` checks the following three returns with the same
arbitrary suffix t. Each arrow prepends one Y to the *input* of R.

```
  b(2, YYY t)
→ c(0, YYY X YYY t)
→ c(1, YXYYXYXY t)
→ b(2, YYY XXYXY t).
```

The suffix grows by XXYXY each round. The word `Y XYXYYXX` gives
the first return with empty t. In particular `R(Y^5 XYXYYXX)` is
`c(0, YYY X YYY XXYXY)`. The theorem `YPump.cycle` iterates the
calculation on any input with the first return. By uniqueness of
`Run`, no fixed initial run of Ys forces a stop (`YPump.no_cutoff`).
These are separate finite inputs. This leaves totality open.

## #1 decided by left scans from the right end [lean]

`---0LB_1RC1LC_0RD0LD_1LA1RD`, code 70532353. The proof in
`lean/Decidability/M4N2/Few/F1/` uses the closed set from
`../docket4x2/few6/c1.txt`. It does not need the rank with the five
classes of left visits exempt, or a bound on the number of such visits.

Write left words nearest first. Two scans return to the first
unprocessed right cell in D. With r the unprocessed right half,
a(w) starts in A on 1w with right half r, and returns with left
word x. The scan e(w) starts in C on w with right half 10r and
returns with left word 1x. Store x in each case.

    a(ε) = e(ε) = 01             a(0w) = e(0w) = 01w
    a(1w) = 1 e(w)
    e(11w) = 1 e(a(w))          e(101w) = 1 e(a(a(w)))

A stop propagates out of a composition. The remaining cases
e(1), e(10) and e(100w) halt. Cut off e(1011) at the glider
`B:[0]011010.*` reached in eight steps. `Scan.sound` checks the rules
on actual configurations with arbitrary r.

Let m be the number of zeros with a minimum of one and k the number
of leading ones. **Every e scan finishes**, and on return the mass
m cannot rise. At equal mass the new leading length is at most

    max(2,k)     if m = 1 and 1 ≤ k ≤ 4
    k − 1        otherwise, with subtraction truncated at zero.

Induct on (m,k). In e(111w) = 1 e(1 e(w)), the first subcall can
add at most one leading 1 on a tie, so even the second call has
smaller measure. The displayed bound composes across these two
calls (`limit_three`). In e(101w) a zero is used up. As long as w
has a zero, all three subcalls have strictly smaller mass. Otherwise
w is a pure run. For n ≥ 12, e(1ⁿ) stops, by the 111 rule and
the cases 12, 13 and 14. Consequently e(101 1ⁿ) stops for n ≥ 13.
A proof-producing evaluator checks the three base cases and the
thirteen remaining long calls.

**The same measure settles the right frontier.** D on the blank
with left word 11w calls e(w). A return with x restores that
frontier with 11x. Zero leading length is in the closed set. For the
exceptions to descent it suffices to check 1ʲ and 1ʲ 0 1ⁿ for
j from 1 to 4. At j = 2 a single scan gives j = 1 and n + 2.
At j = 1, 3 or 4 a long tail (n ≥ 14) stops by the pure-run lemma.
`Frontier.lean` checks the short tails and pure words in the kernel.
Finally induct on the unprocessed right cells for arbitrary states
and tapes. `lake build FewBatch` checks the decider and theorem
`F1.decided`, both on `propext` and `Quot.sound` alone.

## #11 from the left [Lean reduction, open]

`---0LB_1RC0LD_1RB0RC_0LC1LA`, code 69977942.
`lean/Decidability/M4N2/Few/F11/` in `FewBatch`.
This approach needs neither a step potential nor the proposed
bound on non-record passes.

**Scan.** Read the left half nearest first. Start G(w) in D on
11w with an arbitrary right half. Return in B or C on that
unchanged right half, with the new left word x. Stop means a
halt or one of two escapes. D on 11 with only blanks beyond
drifts one cell left every five steps, adding a zero to the right.
B and C run right across blanks.

Write z for prepending 1 and interchanging B and C. All operators
preserve stop. Directly from the machine,

    G(ε), G(11), G(110w)     stop
    G(1), G(10)              C 01111
    G(100w)                  C 01111w
    G(0w)                    z G(w)
    G(101w)                  z G(10w)
    G(111w)                  t G(w)

where t(C x) = C 011x and t(B x) = z G(x). These are
`Scan.lean` and `Tape.lean`. Totality of G gives the decider by
induction on the unexamined right cells in B and C (`Decided.lean`).

**Two letters.** Write X for 11, Y for 011, and [w] for the bit
expansion of a word in X,Y. Use S(w) = G(1[w]). A C return on
x now denotes C [x], and a B return on x denotes B 1[x]. In
this notation the two operators are

    Z(C x) = B x             T(C x) = C Yx
    Z(B x) = C Xx            T(B x) = Z S(x).

Let V insert XX after the first Y, appending YX if there is no Y.
The complete recursion in `Digits.lean` (with U = T S) is

    S(ε)       = C YX
    S(Yw)      = C X V(w)
    S(XXXw)    = T T S(w)
    S(XYXw)    = T Z T S(w)

with stop on every other input. For arbitrary words G(w), induct
on length, keeping the invariant that a return is of length
at most |w|+2 or is in the two-letter language above. The only
nested call G(x), in G(111w), then either has shorter input or
is an S call. This is `total_of_digits` in `Total.lean`.

**Two infinite families proved.** Write p for any concatenation
of XXX and XYX. Theorems `end_empty` and `end_run` in `Tail.lean`
settle S(p) and S(p Y Xⁿ) for every p and n. The possible C
returns in the invariant are Xⁿ YX, YY Xⁿ YX, and Y i Y v with
i either letter. A B return on x either has S(x) stopping or
has S(x) = C Yv and S(X V(v)) stopping. The latter case closes
under both operations since TT gives B X V(v) and TZT gives
C YXYv. The two ways to get such a B from C require checking
Xᵐ YXXX and XYXXY Xⁿ YX. Only positive multiples of three for
m and n = 1 respectively can return in these checks.

**Remaining obligation.** `TailTotal` asks for a finite derivation
of S(p Y Xⁿ Y w) for all p, n and w. A nested call can extend
the tape even when the first scan does not. For example, with
X written 1 and Y written 0, S(10110101100) returns B on
00111011111101. The first call S(10101100) returns B on
1111011110 without growth, then S(1111011110) extends the tape
by three cells (`nested_growth`). The two families alone do not close
the induction. `code_decided_of_tail` takes just `TailTotal`
and decides all starting tapes and states. The conditional decider,
the tail reduction and `end_run` use only `propext` and `Quot.sound`.

## #12 on isolated commands [Lean reduction, open]

`lean/Decidability/M4N2/Few/F12/` in `FewBatch`. The machine is
`0LB---_1LC0RD_1LB0LA_1LC1RB` (code 837,013,561). This turns
the stack in the Claim N analysis into a word iteration. Its one
remaining obligation is `WellFounded Next`.

Read the left part nearest first in commands T = 0 and R = 10,
with arbitrary tape farther left. Write C(k,w) for C scanning the
first cell of k with 1w to the right, and F(k,w), f(k,w) for B on
the first bit of 111w, 1111w respectively with k on the left.
A scan G(k) from C(k,w) returns F or f on some t with the same w,
or exhausts the commands. Write the three outputs F(t), f(t), E.
Set P(F t) = F(Rt), P(f t) = f(Rt), A(F t) = f(t), A(f t) = F(Rt).
All operators propagate E.

    G(ε) = G(T) = G(R) = E
    G(TRk) = F(Tk)
    G(TTk) = P(G(k))
    G(RRk) = f(TRt)      if G(k) = F(t)
           = A(G(RRRt))  if G(k) = f(t)
    G(RTk) = f(TTt)      if G(k) = F(t)
           = f(Tv)       if G(k) = f(t) and G(RRt) = F(v)
           = A(G(RRv))   if G(k) = f(t) and G(RRt) = f(v)

Every F return loses two cells and every f return loses three.
All calls, including the third in the RT rule, have smaller input
mass (T weighs one and R two). `Scan.cost` and `total` prove this
by induction, `Scan.sound` realizes the returns on tape, and
`scan_iff` gives the executable evaluator.

**The growth rule.** Put V = 1101. At the wall C(k,V), there is
one successor u if G(k) = f(t) and G(RRRt) = F(u). Otherwise
there is none. This is `grow_iff`. The first return reaches f(t,V),
which takes 13 steps to C(Rt,V1). Two R commands prepend V, so
the second scan applies with a single data bit 1. Its F return
puts B on 1111, giving C(u,V) after 11 steps. Thus `Next.reaches`
works with any untouched left part and `Next.mass_eq` gives
mass(u) = mass(k) + 1. The other outcomes exhaust the stack or
give B on 111 or 1111101 followed by blanks. These two runs drift
one cell right in 5 or 19 steps, respectively.

**A verified example.** The following words of mass 57, 58 and
59 give two consecutive growths from the wall. Counting the
growth that enters the wall gives three in the convention of
Claim N above.

    RTTTTRTTTTRRTRRTRTTRRTRTRRRRRTRRRRRR
    RRTRRTRTRTRTRTTRTTRRTRTRRRRRTRRRRRR
    RRRRRRTRRTRTRTRTRTTRTTRTRTRRTRRTRTTTTTT

`Example.twice` proves both visits for every common command
suffix and any tape to its left. Without a suffix the last scan
exhausts its commands. A separate simulation from the first wall
reached the next two after 267 and 2,346 steps and crossed the
left boundary after 2,781.

**All starts.** Off the wall, F(k,0w) moves to F(Tk,w),
F(k,11w) to F(Rk,w), and F(k,10w) to C(k,Vw). The same two
scans as at the wall suffice in the last case, now resuming on w.
Induct on the right data with F and f together, then on the
arbitrary left part for the three ways a scan may exhaust its
commands. `code_decided_of_termination` gives the conditional
decider for every tape and state. The reduction and example
use only `propext` and `Quot.sound`.

### Which outputs can grow again [Lean]

There is also a single-scan test, `next_iff`. Growth from k to u
is equivalent to G(RRk) = f(u) with u starting in R. Every growth
output starts Rⁱ TRR with i positive, followed by either TR and
arbitrary commands or a shorter growth output (`Next.shape`).
Indeed a three-bit return on Rk comes from A in one of the nested
rules. Its stack is R followed by a four-bit return on some RRz,
so that remainder starts TR or comes from growth. Apply this to
the last non-nested RR rule inside G(RRRt). The remaining A
operations prepend only Rs.

For every suffix w and odd i, Rⁱ TRR TR w has no successor
(`odd_stop`). G(R TRR TR w) = F(RTR TTT w). Each further pair
of Rs alternates between F(RTR x) and f(TR RTR x), possibly
changing x. The F case goes to the glider, and in the f case
the second scan gives the runner. `termination_iff` leaves the
even i case and the nested case. The latter is necessary in
the description of the image. For example,

    RTTTTTTRTRTRTTTTRRTRRTRTTRRTRTRRRRRTRRRRRR

grows to RTRR followed by the mass-59 output above. It has eight
Rs between its first two Ts (`Example.nested_grow`), a shape
missed by the early short searches.

### The floor lemma fails [Lean]

`Floor` in `Floor.lean` says
that when k grows to u and dropping the last command of k
prevents growth, u alone cannot grow. Given that claim,
`Floor.termination` proves termination by induction on the
number of untouched commands. The proof splits off the shortest
prefix giving each growth, using `Next.append` for the common
suffix. The following three stacks of masses 63, 64 and 65 refute
the claim (`FloorExample.lean`, `not_floor`).

    RTTTTRTRTRTTTTRRRTTRTRTTRTTTTTRRRRTRTTTRRRTR
    RRTRRTRTRTRTRTTRTTRRTRTRRRRRTRRTRTRRTRTTT
    RRRRRRTRRTRTRTRTRTTRTTRTRTRRTRTRRTRTTTTTTTTT

The first growth needs every command. The second leaves the last
three Ts untouched and needs every command before them. The tape
simulation reached the wall again at steps 621 and 2,644 and
crossed the left boundary at step 3,241. Dropping the initial
stack's last R gives a crossing after 223 steps. To reproduce the
minimum heights 0 and 3 with `claimN2/floor.c`, pass `Z` and the
first stack reversed with T written as a and R as b.

The search inverted the scan rules on the output of the
36-command example's second growth. Varying that output and
inverting two growths produced inputs with just one untouched
command after the first growth. Changing the end of one of
these inputs gave the counterexample above.

### A weaker condition on shortest prefixes [Lean, open]

Appending a final T commutes with the scan, including exhaustion.
For a final R that enables a previously exhausted scan, the new
output ends in T. The base case is TR returning T. All further
scans preserve this T, by the first property. Thus a shortest
growth prefix is xR and its output is yT (`Next.minimal`).
Deleting this T restores the original mass.

`termination_iff_shortest` only requires termination on these y.
Indeed, to append one command to any terminating stack, follow
the original growths until they stop. An extra T does nothing.
If an extra R enables another growth, it is exactly a shortest
growth xR to yT. Now use termination on y and append the inert T.
Induction on the number of commands suffices. This allows any
finite number of further growths on y. The resulting conditional
decider is `code_decided_of_shortest`.

## #5 on right blocks [Lean reduction, open]

There is a second reduction, in `Few/F5/East*.lean` and namespace
`F5.East`. Here X = 00 and Y = 010 on the **right** of B on zero,
nearest cell first. Only two kinds of return require further work.
The earlier reduction in `F5.Runs` uses different blocks on the left.

**One scan.** On an arbitrary bit string w right of the head, write
a(x) for a return to the left in A with 0x to its right, b(x) for
a return in B with x to its right. The S and M tokens of the two-stack
description above act on returns by N and M respectively. In raw bits,

    M(a(x)) = b(00x)             M(b(x)) = a(x)
    N(a(x)) = M(scan(00x))       N(b(x)) = b(010x)
    scan(10w) = a(01w)           scan(11w) = b(000w)
    scan(001w) = M(scan(00w))    scan(000w) = N(scan(w))

These are rules for successful scans. Every such scan of w gives
a(x) with |x| = |w| or b(x) with |x| = |w| + 1. In particular
the extra call to scan(00x) under N is shorter than 000w. The
single final one needs a padding zero, so we handle it separately.
The exceptional recursive call on that one would be from 0001,
already in the checked closed set. `Scan.total` and `entry_of_away`
cover these boundaries. Induct on the length of the initial left
tape for both A and B. The only possible unbounded chain remaining
is a succession of b returns at the blank left frontier.

**Block rules.** Write G(Xⁱ Y w) = Xⁱ⁺¹ Y XX w. Then

    m(a(x)) = b(Xx)              m(b(x)) = a(x)
    N(a(x)) = m(F(Xx))           N(b(x)) = b(Yx)
    F(XYw)  = b(G(w))
    F(XXXw) = N(N(F(w)))
    F(XXYw) = N(m(N(F(w))))

The base rule comes from the glider. The bit pattern 00010w
reduces to M applied to the scan of 0001w. Two such moves add X,
and the collision 00011w returns b(010000w).

**Partial blocks.** For any decomposition of a finite bit string
into blocks p and a remaining tail r, a b return either acts by
F(p) leaving r untouched, or has a decomposition with smaller
tail cost. The cost is twice the length plus the first bit (zero
for the empty tail). In a collision against a leading one of r,
the new tail may have the same length and start with zero.
`Scan.project` proves this dichotomy, including the cases when
the complete blocks end with X or XX. Induction on the cost and
then on accessibility for the block iteration proves sufficiency.
Conversely `F.scan` realizes every block return with any bit tail.
Thus `termination_iff` equates termination on arbitrary bit words
with termination on complete blocks.

**What remains.** A leading Y cannot return, and at most two
consecutive returns can use the glide rule. Expanding the other
rules, every b result starting in X is b(Xz) in one of two cases
(`Live`), with arbitrary w and intermediate words x and y.

    F(w) = a(x), F(Xx) = b(y), F(Xy)  = a(z)    [XXX]
    F(w) = a(x), F(Xx) = a(y), F(XXy) = a(z)    [XXY]

`code_decided_of_live` requires only accessibility of Xz under
the b iteration in these cases. The first case occurs. For
every common block suffix the following return holds.

    XXXXXYXXYXYXXYYYYXXXXYXYXYYY
      → XXYXXYYYXXXXXYXXXXXYXXYYXXXYXX

The result starts XXY XXY Y, which precludes a further scan.
`Example.live`, `Example.step` and `Example.stop` verify this
family. The reduction and the example use only `propext` and
`Quot.sound`.
