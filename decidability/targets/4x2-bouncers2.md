# (4, 2): six N bouncers that eat garbage, by hand (2026-12-29)

The bouncers2 lane. Six N holes rank with a frontier exempt
(`../data/4x2-noclosed-exempt.tsv`), so each is missing only `hE` of
`machineDecidedBy_of_rank_exempt`: every configuration in an exempt frontier
class halts or enters the closed set. The garbage lane
(`4x2-garbage.md`) showed why a far-end weighted automaton cannot supply the
measure (§5 there); here the measure is read off by hand and proved in Lean.

```
0LA1LB_1RC0LC_0LA0RD_1RB---   left exempt; processed region (100)* 1   <- nearest
0LA1LB_1RC0LA_0LA0RD_1RB---   left; its sibling, with a second (01) regime
---0LB_1RC1LD_1LA0RB_1RC0LC   right
0LB---_1LC0RD_1RB0LD_1RB0RA   right, sides b1.1.3.f
0LB---_1LC0RD_1RB0LD_1RB1LA   right, sides b1.1.3.f
0LB---_1LC0RD_1LD0LD_1RB1LA   right, period 5 (10100)*, 0* gaps
```

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean],
[open], [dead]. Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/b2/`.

## Collatz watch

None seen so far.

## 1. `0LA1LB_1RC0LC_0LA0RD_1RB---` (M1 below)

`A`: 0 → 0LA, 1 → 1LB. `B`: 0 → 1RC, 1 → 0LC. `C`: 0 → 0LA, 1 → 0RD.
`D`: 0 → 1RB, 1 halts.

### 1.1 The exempt rank [ran]

`utmost rank '0LA1LB_1RC0LC_0LA0RD_1RB---' --sweep --exempt 'ABCD:[0].*' --lean machine`:
7 levels in 0.26 s over the learnt closed set (15 x 6 side states). The left
class 0 holds only the blank half-tape (0 occurs once in `dL`), so `hE` asks:
for every state and every right half `r`, the run from `q:[0] r` (blank to
the left) halts or enters the closed set.

The closed set already marks most of these (scratch `mitm.py` evaluates the
emitted tables): `A:[0] r` and `C:[0] r` for every `r` (A walks off left on
blanks; C writes 0 and becomes A), `B:[0] r` for right classes 0, 1, 3, 5,
and `D:[0] r` for 0, 1, 2. The right automaton read from the far end has
6 states; in tape order (nearest cell first) its classes are
`S0 = (0|01)*`, `S1 = 1 S0` (together: the words with no `11`),
`S2 = (010)* 11 S0`, `S3 = 0 (010)* 11 S0`, `S5 = 10 (010)* 11 S0`, and the
sink `S4` (the rest). So what is left is `B:[0] r` with `r` in `S2` or `S4`,
and `D:[0] r` with `r` in `S3, S4, S5`: tapes holding a `11`.

### 1.2 One bounce, exactly [hand, ran]

From `B:[0] w` (frontier at cell 0, `w` from cell 1): `B` writes 1 and the
right sweep starts in `C`. The sweep is a transducer: `C` reads 1 (writes 0)
→ `D`; `D` reads 0 (writes 1) → `B`; `B` reads 0 (writes 1) → `C`; `B`
reads 1 is a slip: `B1 → 0LC`, `C` reads the 1 `D` just wrote, `C1 → 0RD`,
`D0 → 1RB`, net effect the previous cell becomes 0 and `B` goes on one cell
right. `D` reads 1 halts; `C` reads 0 turns (`C0 → 0LA`). So the sweep parses
`w 0^∞` into blocks `1 0 1^j 0` and stops at the first block start that
reads `0` (turn) or `11` (halt). Each block is rewritten in place to
`0^(j+2) 1`. The left sweep (`A1 → 1LB`, `B1 → 0LC`, `C0 → 0LA`, `A` skipping
0s) turns each rewritten block's final `11` into `01` and passes through,
reaching cell 0 (the 1 `B` wrote) and then `B` on cell -1: the next frontier
visit. Net:

    B:[0] b_1 ... b_m 0 Z   →   B:[0] 1 c_1 ... c_m 0 Z,
    b_i = 1 0 1^(j_i) 0,  c_i = 0^(j_i + 2) 1  (same cells),

or a halt when the parse meets `11`. Checked against the machine on 20,000
random `w` of length up to 16 (scratch `m1.py`, 0 mismatches).

In gaps: after one bounce `w = 1 0^(a_1) 1 0^(a_2) 1 ... 1` (gaps `a_i >= 0`,
an infinite gap after the last 1). The sweep reads gaps from the left:

- `a = 0` at a block start: halt.
- `a = 2`: output gap 2, go on.
- `a >= 3`: output 2, then the turn; the gap left behind is `a - 2`.
- `a = 1`, then `j - 1` zero gaps, then `a' >= 1`: output gap `j + 2`; if
  `a' = 1` go on at the next 1, otherwise turn, leaving `a' - 1`.

The rest of the sequence is untouched. The clean bouncer is all gaps 2,
`(100)^k 1`, and gains a gap 2 a bounce. Checked against the cell rule on
20,000 random gap sequences (scratch `gapb.py`, 0 mismatches).

Two facts follow at once. Every output gap is at least 1 (`j + 2`, `a - 2`
from `a >= 3`, `a' - 1` from `a' >= 2`), so **zero gaps (`11`s) are never
created**, and the sweep never passes a zero gap without consuming it (a
block with `j >= 2`) or halting on it. And a tape with no `11` is in the
closed set (classes `S0`, `S1`). So the number of `11`s is a first
coordinate that never rises, and between its falls everything happens left
of the first `11`.

### 1.3 The measure [hand, ran, lean]

Write the gaps as `2^p V 0 W`: the leading gaps 2 (the clean bouncer's
`(100)^p`), then `V` up to the first zero gap. The 2s pass through a bounce
unchanged and gain one; what happens to `V` depends on `V` alone:

- `V = (a, ...)`, `a >= 3`: becomes `(a - 2, ...)` behind one more 2, so
  `V` loses 2 cells (a gap 2 joining the prefix takes 3, the frontier gives 1).
- `V = (1, a', ...)`, `a' >= 2`: becomes `(3, a' - 1, ...)`, one cell more.
- `V = (1, 1, ...)`: the 1s become a 3 and the sweep goes on into the rest,
  which again ends one cell longer.
- `V` empty: the sweep meets the `11` at a block start and halts; a gap 1
  right before the `11` makes a block with `j >= 2` that eats it.

So the cells of `V` go +1, -2, +1, -2, ... and

    mu = 2 * cells(V) + 3 * [V starts with a gap 1]

falls by at least 1 at every bounce that keeps every `11`. The measure is
`(number of 11s, mu)` lexicographically. Checked exhaustively on every gap
sequence of length up to 8 with gaps up to 5 (2,015,539 of them, scratch
`m1mu.py`, no failure), then proved.

The worst case of length `L` cells is `V = (1, L - 3)`, `2L - 7` bounces
before the `11` is reached (scratch `vdyn.py`): the gap shrinks by one cell
every two bounces, the "2·gap + cap" of the garbage lane's §2.

`D` at the frontier needs no measure: `D` writes 1 and the sweep starts in
`B`, the left sweep comes back and stops on `A` or `C` at the frontier, both
in the closed set (all 32,767 tapes of length up to 14 checked by simulation
first: halt or a `C` visit).

### 1.4 Lean [lean]

`lean/Decidability/M4N2/Bouncers/B1.lean` (about 720 lines), in
`BouncersBatch`; `decided` on `[propext, Quot.sound]`, `lake build
BouncersBatch` 17 jobs, seconds, 60 MB (the closed set is 15 x 6, the rank
7 levels). The proof:

- `sweep`: the right sweep by induction on the gap list with the mode (`0`
  at a block start, `k + 1` inside a block's run of 1s) and the blocks
  behind it (`rbs`, most recent first); its conclusion is the left sweep's
  configuration, reached by `lsweep` over the blocks. The bounce's gaps are
  `sw 0 g`, a structural recursion that mirrors the machine.
- `cnt_sw` (no zero gap added), `cells_sw` (at most one cell more before
  the first zero gap, two modes at once), `mu_sw`.
- `bf_all`: strong induction on the zero gaps, then on `mu`; with no zero
  gap the tape is in class 1 of the right automaton (`classR_tow`), marked
  for `B`.
- `df`, `af`, `cf`: the other three states at the frontier; `tow_of` puts
  any `1 r` in gap form up to blanks.

Pitfalls met: `g_same`'s tapes have to be given explicitly (`(t := ...)`),
or the anonymous constructor elaborates against the wrong tape; `rw [tow_eq
g]` turns `hd0 (tow g)` into 1 where a `show` cannot.

## 2. `0LA1LB_1RC0LA_0LA0RD_1RB---` (M1's sibling), first look

[ran] The plain exempt rank (no `--sweep`) with `--exempt 'ABCD:[0].*'`
finds 35 levels in 12 s over a 35 x 13 closed set (`alternate-right-3`).
Frontier marks: `A` and `C` for every right class, `B` for classes
{0, 1, 3, 6, 11}, `D` for {0, 1, 2, 5, 8, 9, 11, 12}.

[hand] The right sweep is M1's except that `B1 -> 0LA` makes it zigzag:
each block `1 0 1^j 0` becomes `1^j 0 1 1` in place. The left sweep pairs
the 1s it reads (`A` keeps one, `B` zeroes the next), and `B` reading 0 left
of an odd run turns right (`1RC`), starting a fresh right sweep inside the
same bounce. So one bounce can hold several nested zigzags; M1's bounce had
exactly one turn at each end.

[ran] Prominent turns per bounce (scratch `prof.py`, 1,500 random starts of
length 4-16 in each state): M1 has at most 1 interior peak; M2 has up to 4
(390 with one, 30 with two, 5 with three or four). From 3,000 random starts
of length <= 16 every run is marked or halts within 11 frontier visits
(1,321 marked `B`, 1,307 halts, 372 marked `A`). Not taken further yet: the
nested zigzags make its macro the hardest of the six.

## 3. The four right-exempt machines: ranks

[ran] All four rank with the right frontier exempt, `--sweep`, `--exempt
'ABCD:.*[0]'`:

| machine | sides | closed set | levels | time |
| --- | --- | --- | --- | --- |
| `---0LB_1RC1LD_1LA0RB_1RC0LC` (M3) | learnt | 39 x 32 | 12 | 2.3 s |
| `0LB---_1LC0RD_1RB0LD_1RB0RA` (M4) | `bdom.py sides b1.1.3.f` | 46 x 18 | 16 | 0.9 s |
| `0LB---_1LC0RD_1RB0LD_1RB1LA` (M5) | `bdom.py sides b1.1.3.f` | 68 x 20 | 20 | 5.9 s |
| `0LB---_1LC0RD_1LD0LD_1RB1LA` (M6) | `bdom.py sides b10100.1.2.f` | 101 x 45 | 14 | 8.7 s |

The sides files come from `python3 decidability/docket4x2/bdom.py sides
VARIANT` and are passed by `UTMOST_RANK_SIDES`. Mirrors, to read them as
left-frontier machines like M1: M4 `0RB---_1RC0LD_1LB0RD_1LB0LA`, M5
`0RB---_1RC0LD_1LB0RD_1LB1RA`, M6 `0RB---_1RC0LD_1RD0RD_1LB1RA`, M3
`---0RB_1LC1RD_1RA0LB_1LC0RC`. Interior peaks per bounce (as in §2): at most
one for each of the four, so all four have M1's shape of bounce.

## 4. M4 `0LB---_1LC0RD_1RB0LD_1RB0RA`

Read in the mirror `N4 = 0RB---_1RC0LD_1LB0RD_1LB0LA`, frontier on the left.
The frontier visits cycle `D, B, A` (one bounce each).

[ran] From `B:[0] w` to the next `B` frontier visit, exactly (scratch
`n4b.py`, 30,000 random `w` of length <= 16, 0 mismatches):

- parse `w` into blocks `1 0^k 1` until a 0 at a block start (the turn
  cell); `Z` is what follows that 0;
- if a block never closes (a 1 with only blanks after it) the run escapes
  to the right and never comes back;
- otherwise, if any block has `k >= 2`, the left sweep halts;
- otherwise the tape becomes `1 0 1` + the blocks' images + `Z`, with
  `11 -> 01` and `101 -> 101`.

So the tape is `(101)^n Z`, where `(101)^n` is the parsed prefix of `101`
blocks, and the bounce maps it to `(101)^(n+1) Z'` with `|Z'| < |Z|`: the
turn cell is consumed and the images of the remaining blocks have the same
length. [hand] The measure is the length of `Z` after the maximal `(101)`
prefix (trailing blanks trimmed). With `Z` empty the tape is `(101)^n` and
stays in that family.

[read] From main (the narrow-exemption survey lane), the narrowest
exemptions that still rank over the same closed sets: M3 `B:.*10110[0]` (9
levels), M2 `B:[0]1.*` (35, plain), M1 `B:[0]10010.*` (10), M6
`B:.*00101[0]` (30), M4 `A:.*10100[0]` (13), M5 `B:.*00101[0]` (29). A
narrower exemption shrinks the statement of `hE` but not its proof: the
exempt visit recurs once a bounce, so a proof still follows the run through
bounces with a measure, and the other frontier visits it passes through are
then cheap. The proofs here keep the whole frontier exempt.

### 4.1 Correction: the measure [ran]

The trimmed length of `Z` alone does not fall: `(101)^n 011 -> (101)^(n+1)
11` keeps it at 2 (the sweep that runs to the end of the tape writes its turn
1 past the last 1). What falls is, writing the tape as `(101)^n w` with `w`
not starting with `101`,

    psi w = 2 * (cells of w up to its last 1) + (first cell of w)

checked on every `w` of length <= 12 and `n <= 2` (scratch `m4model.py`, no
failure). Cases: `w = 0 Z` leaves `Z` (one cell fewer); `w = 1 1 v` leaves
`0 Y` with `len1 Y <= len1 v + 1` (the first cell goes from 1 to 0, the
length grows by at most one); `w = 1 0 0 v` never comes back (a halt or the
run off); `w` blank is in the closed set.

### 4.2 The bounce in the machine's own orientation [hand, ran]

Frontier on the right, the tape to its left read nearest first. `B` at the
frontier writes 1, and the left sweep is a two-mode transducer: `C` at a
block start (reads 1: on to `D`; reads 0: the turn), `D` in a block with a 0
pending behind it (reads 0: the pending cell becomes 1 by a three-step
`D B C` wiggle; reads 1: the block closes by `D A B`). So `1 0^k 1 -> 1^k 0
1` in place, and `D` reading blanks forever is the run off, `Dl [] (0 ::
1^j ++ P acc)`, which is in the closed set for every `j` and `acc`: the
right classes of the cells behind the sweep stay in a 10-class set `T`
closed under reading `1` and `01` (`inT_step`, one `decide`).

The sweep back reads the rewritten cells in units aligned with the blocks,
`0 1` for `k = 0` and `0 1 1` for `k = 1` (the second a seven-step wiggle
through `A`), and three 1s halt (`A` reads 1). It passes two frontier visits
(`D`, then for `k_1 = 1` also an `A` and a `B`) before the `B` visit the
macro stops at; the run is followed through them, since `G` only asks for a
halt or the closed set. The macro was checked against simulation on 6,000
random tapes (`m4check.py`: the macro's tape is the first or second `B`
visit; `none` exactly when the run halts or runs off).

### 4.3 Lean [lean]

`lean/Decidability/M4N2/Bouncers/B4.lean`, in `BouncersBatch`; `decided` on
`[propext, Quot.sound]`. `lake build BouncersBatch` (B1 and B4): 18 jobs,
35 s, 6.5 GB peak (the rank check of B4's 16 levels over 46 x 18). Parts:

- `rsweep`/`lsweep`: the two sweeps by structural recursion, continuation
  style, with the bounce as the function `bn` (mode, blocks behind, tape
  ahead) and `lsw`;
- `esc_marked`: the run off, by the class set `T`;
- `bn_out`: what a bounce leaves after the blocks behind it, `L acc ++ 1 0
  Y` with `len1 Y <= len1 u + m + 1`, and that no bounce comes back from a
  mode above 2;
- `bf_main`: strong induction on `psi`, generalized over the prefix
  `(101)^n` (`bn_pre` passes it); `bf_blank`: `(101)^n` is in the closed
  set (left classes {0, 5, 20}).
- `af`, `cf`, `df`: one or three steps to `B` at the frontier.

Pitfall met: `lsw (k + 2) acc R` does not reduce to `none` until `acc` is
split (the match splits on `acc` first), so the impossible case needs both
`[]` and `_ :: _`.

## 5. M5 `0LB---_1LC0RD_1RB0LD_1RB1LA` (M4 with `D1 -> 1LA`)

Read in the mirror `N5 = 0RB---_1RC0LD_1LB0RD_1LB1RA`, frontier on the left,
`B` visits every two cells (`D, B` alternate).

### 5.1 The bounce, exactly [hand, ran]

From `B:[0] w` to the `B` visit two cells left (scratch `m5rule.py`; 20,000
random `w` of length <= 16 against simulation, 0 mismatches): parse `w`
into units with `C` at a unit start:

- `C` reads 0: the turn (`TC`); `Z` is what follows that 0;
- `C` reads 1, `D` reads `0^k` and a closing 1 (blanks forever: the run
  off), then `A` reads the next cell (1: halt) and `B` the one after: 0
  completes a unit `U(k) = 1 0^k 1 0 0`, 1 is a turn (`TB`) with `Z` after
  it.

The new tape is `1 0 · fin(k_1) … fin(k_m) · (TC: 1 Z | TB: fin(k_TB) Z)`
with `fin(0) = 1 0 1 0` and `fin(k) = 1 0^(k+1) 1 0` for `k >= 1`; units
keep their length, so the tape grows by the 2 cells at the frontier. Unlike
M4 no `k` halts in the sweep back: the 1s of `1^k` are crossed by a
three-cell wiggle `D A B D B` that leaves `D` going on, and the halts are
all `A` reading 1 right after a block.

Hand derivation of the sweep back: `B` expects 1 and `D` expects 0; `D`
reading 1 at `u` (always with `u+1 = 0` and `u+2 = 1` behind it) wiggles to
`D` at `u - 1`, cells `(u, u+1, u+2) -> (0, 1, 0)`. Entering a unit's
`0 1 0 1` in `B` or in `D` leaves the same cells `1 0 1 0`, so the phase
does not matter, and `1^k` turns `0101` into `0010` (k >= 1).

The steady family is `(1 0 1 0 0)^n 1 0 1 = 101 (00101)^n`, `B` marked
for every `n` checked, mapping to `n + 1` (period 5, the sides
`b1.1.3.f`'s classes).

### 5.2 The measure: open [ran, open]

No measure of M4's kind. Writing `w = (10100)^n Y`, a bounce maps `Y = 0 Z`
to `101 Z` (2 longer, `n` kept), `Y = 10101 Z` to `10 Z` (`n + 1`), `Y =
U(k >= 2) …` to `0^(k-1) 1 0 …` (`n + 1`), `Y = U(0) …` to `1 0 1 0 1 0 …`;
and a parse that runs past the end of the tape writes its turn 1 three cells
past the last 1, so the trimmed length can grow by 5 in one bounce (`11 ->
1010101`). Chains are short (at most about `len Y` bounces up to length 15,
`m5zone.py`), but:

- [dead] `a * len1 + b * [starts 101] + c * [runs past the end] + d * head`:
  no integer solution on all `Y` of length <= 13 (`m5mu3.py`); 26 failures
  at best, all `10101 Z -> 10 Z` where `10 Z` runs past the end.
- [ran] An LP over 15 local features (`m5lp2.py`) finds `8 len1 - 9 ones +
  2 past + 20 [starts 11] - 3 [starts 101]`, which decreases on every
  bounce with `len Y <= 14`, but it is not bounded below (ones count
  against it), so it is no proof as it stands; the fractional LP optimum
  moves with the data size, a sign of fitting.
- The three-region picture (prefix, a processed zone of `fin`s, raw
  garbage beyond the furthest cell any sweep read) shows zones of at most 7
  cells on random starts, but long ones exist (`(1100)^m 0` leaves `10
  (1010)^m 1`), so a lexicographic (raw, zone) measure needs a description
  of zones closed under the bounce. Not found.

### 5.3 The bounce in zero counts, and a measure [hand, ran]

Write the tape left of the frontier by its zero counts: `D = z_0, z_1, …` is the
tape `0^(z_0 - 2) 1 0^(z_1) 1 …` (the first count includes the head cell and the
blank right of it, so `z_0 >= 2`). The left sweep reads, after each 1 that closes
a unit, a count `z`: `0` halts (`A` reads 1), `1` is the turn `TB`, `2` starts the
next unit `(2, k)` (`C` reads its 1, `D` its `k` zeros and the closing 1), `>= 3` is
the turn `TC`, and the end of the list is `TC` on blanks. In the same order of cases
the new tape is `2 :: bnc D` with (`m5z.py`, 20,000 random `D` against simulation,
0 mismatches)

```
bnc []             = [1]               bnc (2 :: k :: X) = 1 :: (k + 1) :: bnc X
bnc (0 :: _)       = halt              bnc [2]           = run off (closed set)
bnc [1]            = []                bnc (z + 3 :: X)  = 1 :: z :: X
bnc (1 :: c :: X)  = (c + 1) :: X
```

So units `(2, k)` become `(1, k + 1)`, and the units `(2, 1)` are the prefix that
rides through: `bnc (2 :: 1 :: X) = 1 :: 2 :: bnc X`, so `2 :: bnc ((2, 1)^n ++ X) =
(2, 1)^n ++ 2 :: bnc X`. With `strip` taking off leading `(2, 1)`s, `sg X` the sum of
`z + 1` over `X` (the cells), and `X = strip D` nonempty,

`psi X = 6 sg X + a0 + a1`, `a0` = 44, 18, 22 for a first count 1, 2, 3 (else 31),
`a1` = 30, 0, 9 for a second count 0, 1, 2 (else 18),

falls by at least 4 every bounce. An LP over local features found it (`m5glp.py`,
stable from sum 12 to 16); by hand: `sg (bnc X)` is `sg X + 2` (end), `- 1` (`TC`,
`TB`) or `- 2` (`TB` at the end), and in the first two cases `bnc X` starts with
`1`; after the `(2, 1)` of the output is stripped, a first unit `(2, k)` (`k != 1`)
leaves `(k + 1) :: bnc X'` and `6 (δ - 2) + a0(k + 1) - a1(k) - 18 + a1' <= -4`; the
other first counts (`1 :: c`, `z + 3`, `[1]`) are a few lines each. The base
`strip D = []`, `D = (2, 1)^n`, is the steady family `101 (00101)^(n-1)`, marked for
`B` (left classes `{0, 5, 48}` under `1 0 1 0 0`). The run off is `D` on blanks with
`0 :: imgs` to its right, marked (right classes `{1, 5, 16}` closed under the image
`1 0 1 0 1^k`, through `{1, 3, 5, …, 19}` for the `1^k`).

The sweep back is cleaner in cells than in counts: the left sweep turns a unit
`1 0^k 1 0 0` into the image `1^k 0 1 0 1` in place, and the sweep back passes an
image in `B` (leaving `B` if `k = 0`, else `D`) or in `D`; entering in `D` is the
same as in `B` except that the two cells behind it, `0 1`, become `1 0`. So every
image ends as `fin k = 1 0^(k+1) 1 0` once the next one (or the frontier) is entered.

### 5.4 Lean [lean]

`lean/Decidability/M4N2/Bouncers/B5.lean` (about 820 lines), in `BouncersBatch`, row in
`decidability/data/4x2-bouncers-proved.tsv`. The emitted block from `machine` to
`machine_decided_of_exempt` is the rank of 20 levels over the `68 x 20` closed set
(`bdom.py sides b1.1.3.f`, `--sweep --exempt 'ABCD:.*[0]'`), unchanged. The proof:

- moves `al0` ... `dr1` (`dr1` is the sweep-back wiggle through `A`), `dlz`/`drz` over runs,
  `unit` (the left sweep over `1 0^k 1`);
- the sweep back: `img k`, `finc k F = 1 0^(k+1) 1 0 F`, `SB` (pending image in `B` or `D`),
  `img2`/`imgB`/`imgD`, `back` over the images, `back0` from a turn;
- counts: `tw`, `bnc`, `outz` (units put back in front), `bk_tw` (the sweep back's cells are
  `1 :: tw (outz …)` up to a trailing blank), `lsA` (the left sweep, by recursion on the counts,
  one case per line of `bnc`), `bf_bounce`;
- the run off: `inT = {1, 5, 16}`, `inU = {1, 3, …, 19}`, `esc_marked`;
- the measure: `strip`, `sg`, `h0`/`h1`, `psi`, `bnc_sg`, `strip_bnc` (the prefix rides
  through), `dec` (the case analysis of 5.3), `bf_base` (`inS = {0, 20, 44}`), `bf_main` by
  strong induction on `psi (strip (2 :: Y))`, `tw_of`, `bf`, `af`, `cf`, `df`.

`lake build BouncersBatch` (B1, B4, B5) under the heavy-build lock: 19 jobs, 73 s real, peak RSS
16.5 GB (the emitted `machineClosed_check` and `machineRank_check`; the hand proof elaborates in
3 s with those two stubbed), all three `decided` on `[propext, Quot.sound]`.

## 6. M6 `0LB---_1LC0RD_1LD0LD_1RB1LA` (M5 with `C0 -> 1LD`): rule and measure [ran, open]

Same zero counts as M5 (5.3). The only change is `C` reading 0 at a unit start, i.e. a count
`z >= 3` after a closing 1: `C0 -> 1LD` sends `D` one cell further. With `z >= 4` `D` reads 0,
turns (`D0 -> 1RB`, `B1`, a wiggle), and the sweep back is exactly M5's `TC` (it is M5's `imgD`
with `X = 0^(z-4) 1 …`), so the output is M5's. With `z = 3` `D` reads the 1 that ends the count
(`D1 -> 1LA`) and the left sweep goes on (call it `V`: cells `0 0 0 1 -> 0 1 1 1`). The sweep
back passes `V`'s piece `1 1`, and its wiggles erase the 1 that starts the next-farther output,
so the counts after it gain two zeros. Exactly (`m6rule2.py`, 20,000 random tapes against
simulation, 0 mismatches):

```
bnc6 = bnc (5.3) on every pattern, plus   bnc6 (3 :: X) = 1 :: bump2 (bnc6 X)
bump2 [] = [],  bump2 (c :: Y) = (c + 2) :: Y
```

(equivalently a transducer with a carry `a in {0, 2}` added to the next emitted count: a unit
`(2, k)` emits `(1 + a, k + 1)` and resets it, a `3` emits `1 + a` and sets it to 2.)

**An inert family, not just a prefix.** `(2, 1)` still rides through, and now so does `3`:
`strip X` (as in M5) has fixed points `F = 3 :: {(2,1), 3}*`, exactly (all 7 fixed points with
cells <= 14 are in `F`). On them the bounce only grows the `(2, 1)` prefix. These are the
`101 (00101)^n 0001 …` families seen earlier. They are in the closed set (for `n >= 1`): the
left classes of `tw Z`, `Z in {(2,1), 3}*` (fold far end first), close in `{0, 8, 18, 43, 73,
81}`, and for each `B` at the frontier on `1 0 1 tw Z` or `C` one step later (on `1`, right
`[1]`) is marked (`b2-m6.lean`'s `101 x 45` set). Marking itself is not uniform in `n` outside
`F`, so it makes a poor base; `F` and `[]` are the base.

No cycles off the base: every chain from cells <= 14 reaches halt / run off (14,754), `[]` (705)
or `F` (405), within 12 bounces.

**The measure.** A head-local measure on all of `strip X` is infeasible (LP, `m6lp.py`): the
active part sits behind an inert prefix of any length. Split `X = P ++ R` with `P` the longest
prefix in `{(2,1), 3}*`, backing off one block when `R` would start with `1` (a `TB` reads the
block before it; `split2` in `m6inert2.py`). Then, with `sg` the cells,

`mu X = 12 sg X - sg P + 32 [R0 = 1] + 4 [R0 = 2] + 32 [R1 = 0]`

falls on every bounce off the base: all 24,387 transitions with `sg <= 16` (`m6mu.py`; the LP
found it at `sg <= 11` and it is unchanged at 14). The inert cells weigh 11, the active ones 12,
because a `TB` behind a `3` moves a block from `P` into `R`. Not proved by hand yet.

**Lean plan (not started).** Reuse B5 with `cl0` replaced (`Cl (0 :: l) r <- Dl l (1 :: r)`):
in `lsA` the count-3 case is a move `Al (0 :: 0 :: 0 :: 1 :: l) r <- Al l (1 :: 1 :: 1 :: 0 ::
r)` and the `z >= 4` / end cases go through `imgD`; the images become a list of pieces
(`1 0 1 0 1^k` and `1 0 1 1`), and `SB`'s finished list needs the head `1 0 -> 0 0` that `V`'s
wiggles make (the `bump2`). Then `split2`, `mu`, a `dec` by cases on `R`'s head and the block
backed off, and the base by the class set above.

## 7. M3: first look [ran]

M3 (`---0RB_1LC1RD_1RA0LB_1LC0RC` in the mirror) visits `B, C` alternately with period-5
processed blocks `10110`. Its macro is not written down yet.
