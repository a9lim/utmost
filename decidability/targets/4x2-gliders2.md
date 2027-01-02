# (4, 2): gliders 2, T20 and T19 by hand (2026-12-29)

The gliders2 lane. Targets: T20 `1LA0RB_1LC1RA_0LD---_1LA0LC` (AT), then T19
`1LA0RB_1LC1RA_0LD---_0RA0LC` (AT), then T24 `1LB---_1LC0RD_0LB1LA_1RB0RB`. Both of the first
two rank over evtc's closed set with a wall exemption (`4x2-family2.md` §2-3), so each is a rank
plus `hE`. Output: modules under `lean/Decidability/M4N2/Gliders/`, a root
`lean/GlidersBatch.lean`, rows in `../data/4x2-gliders-proved.tsv`. Scratch scripts are in the
lane's scratchpad (`gl2/`).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing yet.

## Log

### 1. Passes, and what E is [hand] [ran]

T20: `A0 -> 1LA`, `A1 -> 0RB`, `B0 -> 1LC`, `B1 -> 1RA`, `C0 -> 0LD`, `C1` halts, `D0 -> 1LA`,
`D1 -> 0LC`. family2's ten phase rules compose into three passes (tape order, left to right):

- **Z pass** (right-moving, `B` at a chunk start): reads chunks `1 0^j 1` and writes each as
  `0^j 1 0` (`j = 0` is the unzip `11 -> 10`, `j >= 1` a launch and glide). At a chunk boundary
  that reads `0` it writes `1` and turns left. A chunk that never closes is the right glider.
- **W pass** (left-moving, `C`): reading leftward, `C` on `1` halts; `C` on `0` and `D` on `1`
  erase both and go on; `C` on `0` and `D` on `0` write `1 0` (`D`'s cell 1) and start F.
- **F pass** (`A` leftward): fills zeros with 1s; at a 1 it writes 0 and starts a Z pass on the
  cell to its right. On the blank left half it is the left cycler.

So a Z pass from `z` pairs the 1s `a_1 = z < b_1`, `a_2 = b_1 + 1 < b_2`, ... and leaves 1s at
each `b_i - 1` and at the turn cell `b_m + 1`. E (`B:.*[.]1`, the exemption that ranks) is a Z
pass reaching the wall: E1 when the last chunk ends on the wall (the wall moves one cell right),
E0 when the pass turns on the cell before it.

Fates from E [ran] (all words to 18 cells, and random ones to 80): halt, the left cycler, the
right glider, or a **wall cycler**: `B:.*010000[1]1`, period 21, shift 1, the block
`1 0000 [B1] 1` moving right through blanks and visiting E every period (in evtc's set). T19's
is `1 000 [B1] 1`, period 19. At 16 cells the E starts split 95,540 halt, 18,710 glider,
13,557 wall cycler, 3,265 left cycler, none unresolved.

**The E visits are not bounded** [ran]. Later visits before the run settles (the wall cycler's
own not counted), exhaustively by word length: at most 3 at 16 and 18 cells, 4 at 20 and 22,
5 at 24 (fifteen words, all `11...01001000` with `B` on 1, all ending in the wall cycler);
random 11-free words of 80 cells reach 10. So about one visit per four cells: no finite
unrolling of the E-to-E map closes, and nested regular sets `E_k` (k visits left) don't either.

### 2. Cheap tools [ran] [dead]

- Nothing exempt over evtc: 22 levels, 177 class transitions left (7.9 s). With
  `UTMOST_RANK_JOIN=1`: the same, 177 left (36 s, three joined sets).
- runsides grid over evtc, nothing exempt, sides `0=3.2,1=2.1` to `0=6.3,1=1.1` (16 pairs,
  12 s each): all hit the limit.
- Narrower exemptions: `B:.*0[.]1` ranks exactly as `B:.*[.]1` does (every reachable E has a 0
  left of the head); `B:.*[1]1`, `B:.*[0]1`, `B:.*1[.]1`, `B:.*00[.]1` and `B:.*X[1]1` for the
  near-wall words `0000`, `000`, `00`, `10`, `01`, `100` do not rank. Both halves of E are needed.
- A linear potential over E-to-E steps (1- to 3-gram counts, suffix features, length; 804
  distinct steps from all 16-cell chains) is infeasible as an LP.

### 3. The macro system [ran] [lean]

Between Z turns the run is a rewriting of the tape word. A *turn* is `B` on a 0 at `x`; it
writes 1 there and the W pass reads leftward. Write the cells left of `x` as `(1 0)^m` and then
the rest (rightward words, `<1>` the turn's 1):

```
odd   1 0^(2b+3) (10)^m <1> R  ->  0 (10)^(b+1) [turn] 0^(2m) 1 R
even  1 0^(2a+2) (10)^m <1> R  ->  0 (10)^a 0^(2m+1) 1 0 Z(R)
zero  1 (10)^m <1>             ->  halt
none  (10)^m <1>, blank beyond ->  left cycler
Z(1 0^j 1 R) = 0^j 1 0 Z(R);  Z(0 R) = a turn on that 0;  Z(blank) = a turn there;
Z(1 0^j, blank beyond) = right glider
```

and the wall cycler is the turn `1 0000 1 0 [turn]` with nothing to the right. E1 is a Z pass
whose last chunk ends on the wall; E0 a turn on the cell before the wall.

- `decidability/docket4x2/gliders2/t20macro.py` runs these rules on gap lists. Checked against
  the machine cell by cell at every Z turn: 0 mismatches over 630,000 macro steps (random
  starts of 30 and 60 cells) [ran].
- `lean/Decidability/M4N2/Gliders/T20.lean` proves each rule against the machine (`tn_odd`,
  `tn_even`, `tn_halt`, `tn_left*`, `br_chunk`, `br_glider`, `tn_cyc`) and collects them in an
  inductive `Mc` with `mc_sound` [lean]. `exempt_reaches_of` then reduces hE to
  `MacroE0 : ∀ l, Mc true l [1]` and `MacroE1 : ∀ l, Mc true (0 :: 1 :: l) []`: from every
  left half-tape, the macro run from the wall's two turns ends. `decided_of` is T20's decided
  theorem for the hole's code, 3,854,597,479, from those two; axioms `[propext, Quot.sound]`.
  So what is open is a statement about lists of bits, with no machine in it [open].
- `decidability/docket4x2/gliders2/t20mc.py` runs `Mc`'s rules as a procedure. On every left
  word of 16 and 18 cells, both starts, it ends (at most 56 rules), with the same four counts
  as the machine's fates above; on random words of 60 cells it ends and agrees with simulation
  on halting [ran].

### 4. Why it ends, as far as seen [ran] [open]

- **Every macro step lowers the tape lexicographically**, read from the left from a fixed
  origin [hand, ran]. The leftmost cell a step changes is the far 1 of the gap `0^G` (F turns
  it to 0); everything left of it is untouched. 0 exceptions in 29,000 random steps.
- That order is not well founded on its own: the tape grows by one cell at the right at each
  E1, and `1, 01, 001, ...` is a descending chain. The wall cycler is exactly such a chain
  (its first changed cell moves right with the wall). An infinite run would need the leftmost
  changed cell to move right without bound; a binary-counter count bounds the steps whose first
  change is at or left of a cell `c` by `2^(c - o + 1)`, `o` the leftmost 1. What's missing is a
  bound on the right end, i.e. on the number of E1s.
- **Junk is eaten at least every other E visit** [ran]. Call a visit *consuming* if the run since
  the previous one reached a cell left of every cell visited before. In 50,000 random starts at
  30 and 60 cells, the longest run of non-consuming visits in a row is 1. If that were proved,
  E visits are at most about twice the input length, the wall is bounded, and the
  binary-counter count ends the run.
- The visited region is not simple. At E visits it is always 11-free (the input's `11` pairs are
  what the run halts on: 11-free inputs never halt), but 11-free inputs are not processed ones:
  random 11-free words of 80 cells make up to 10 E visits. The visited words at E visits
  (`gl2/procword.py`) look like `0 (10)^* ... 0^a 1 0^b 1 ... + a near-wall suffix` from
  `0000 11`, `0010 11`, `0010 01`, `1000 11`; their gap words are varied and the E-to-E map
  reads arbitrarily deep into them (the suffixes it needs grow like Fibonacci: 17, 40, 100,
  257, 671, 1781 at depths 6 to 16).

So the natural next step is a proof of the consumption claim: a description of the visited
region at E visits that the macro rules preserve, under which every second E-to-E run reaches
the junk. That's the B5-style bounce proof family2 suggested, with a richer body.

### 5. T19 [ran] [lean] [open]

T19 is T20 with `D0 -> 0RA`, so its W pass, at `C` 0 and `D` 0, steps back and writes 1 on both
cells before F goes on (`0 0 -> 1 1` where T20 writes `1 0`). Its exempt set `C:.*01[0]1`
(18 levels over evtc, 0.15 s) is the W pass right after a turn beyond the wall. Its macro rule
is one shape where T20 has two: `1 0^(e+2) (10)^m <1> R -> 0 Z(1^(e+2) 0^(2m) 1 R)`, with the
same Z pass, halt and left-cycler cases; the wall cycler is the turn after `1 000 1 0`.

- `decidability/docket4x2/gliders2/t19mc.py` runs the rules; from every left word of 16 and 18
  cells it ends (at most 285 rules, mostly chunks), and on 4,000 random words of 20 and 60
  cells it agrees with simulation on halting [ran].
- `lean/Decidability/M4N2/Gliders/T19.lean`: the same layer as T20's (`Mc`, `mc_sound`),
  `exempt_reaches_of` from `MacroE : ∀ α, Mc true (0 :: 1 :: 0 :: α) []`, and `decided_of` for
  code 3,854,597,411 from `MacroE`; axioms `[propext, Quot.sound]` [lean]. `MacroE` is open.

Both modules build in `lake build GlidersBatch` (7 s on the M5 Max once `Utmost` is built).

### 6. T24, briefly [ran] [dead]

Over evtc's 46 patterns, right-frontier exemptions (`ABCD:.*[0]`, `B:.*[0]`, `D:.*[.]`) leave
27 transitions, and adding zero-run patterns next to the right end (`ABCD:.*[.]0*001`,
`ABCD:.*10*[.]0*001`, `D:.*10*[1]001`, `ABCD:.*0*[.]001`) still leaves 27: the triage's count of
zeros in the run is not what a pattern over these side automata can exempt. With nothing exempt,
`lplevels.py` over the SAT search's 7 levels adds one level (strict on 43) and stops with 801
left. Not pursued further here.

### 7. Routes for MacroE

- **Consumption, proved.** A regular description `P` of the visited region at E visits that the
  rules preserve, with every second E-to-E run reaching the junk; then E visits are bounded by
  the input length and the lexicographic descent ends the run (§4). This is the B5 pattern with a
  body whose words grow like Fibonacci, so `P` is likely an 11-free language with structure near
  the wall.
- **Unvisited cells as symbols.** Run T20 on a 4-symbol tape where the input's cells are
  `J0`, `J1` (acting as 0 and 1, rewritten as plain 0 and 1 when read). Reading a `J` lowers the
  count of `J`s, so a rank that falls at every step not reading a `J` decides the machine.
  Over all tapes that rank would face T20's own problem on the plain part, so it needs an
  invariant: plain cells only in the shapes of `P`. Same missing piece, in a form the rank tools
  could search if `P` were known.
- **Ordinal.** The descent is a lexicographic one on words that grow at the right; any
  termination measure has to see the E1 count, which grows with the input, so no rank over a
  bounded set of tape features does (§2's dead ends are consistent with that).

## gliders3 lane (2026-12-29): MacroE0, MacroE1, MacroE

The second lane on T20 `1LA0RB_1LC1RA_0LD---_1LA0LC` and T19 `1LA0RB_1LC1RA_0LD---_0RA0LC`.
Scripts in `decidability/docket4x2/gliders3/` (`t20cells.py`, `t20stk.py`, `t19cells.py`,
`t19stk.py`, `dfs.py`, `streak.py`; each says how to run it). Probes marked *scratch* below were
one-off scripts that weren't kept.

### 8. Mc as two stacks of gaps [hand] [ran]

Write a turn `Tn l R` as two lists of naturals: `L` the gaps (zeros) between consecutive 1s left
of the turn cell, nearest first, and `R` the same to its right (`R = ()` nothing right of the
turn; `R = (0)` the wall 1 adjacent, E0). `L = (1^m, k, g, ...)`: `m` pairs `10`, then the gap
`k` to the far 1, then the gap `g` beyond it. `Mc`'s rules become:

```
H   (1^m, 0, ...)                -> halt
Lc  (1^m)  (blank beyond)        -> left cycler
O   (1^m, 2b+3, g, ...), R       -> (1^(b+1), g+1, ...), (2m) ++ R
E   (1^m, 2a+2, g, ...), R       -> Z(R) with base B = (2m+2, 1^(a-1), g+1, ...)   (a >= 1)
                                                     B = (2m+2+g, ...)              (a = 0)
    Z: pop pairs (0, r) off R into C = (r+1, ...) (last popped nearest), then
       R = ()        -> (1) ++ C ++ B, ()        a turn on the blank: the wall moves (E1)
       R = (r>=1,..) -> (1) ++ C ++ B, (r-1, ..)
       R = (0)       -> right glider
Cyc (1, 4, ...), ()              -> wall cycler
```

(a missing `g` is blank: `g+1` and `2m+2+g` are then blank too). `gliders3/t20stk.py` runs this
and agrees with a cell-level run of the same macro steps (`gliders3/t20cells.py`) on fate and
number of steps over 20,000 random starts of 1-40 cells, and `t20cells.py` agrees with
gliders2's `t20mc.py` on 3,000 [ran]. Observations in this form [hand]:

- Every push from a turn other than the very first is `2m` with `m >= 1`, because each turn after
  an O or E step has `L = (1, ...)` or `(1^(b+1), ...)`. So the zeros of `R` come only from the
  start (`R = (0)` at E0) or from decrements.
- Processed entries of `L` are all `>= 1` (`1`, `g+1`, `2m+2`, `r+1`); only junk has `0`s.
- The wall moves only when a Z pass empties `R`. At E1, `L = (1^m, k, g, ...)` with `m >= 1`, and
  - `k = 2a+2, a >= 1`: E1 with `(1, 2m+2, ...)`, then E1 with `(1, 4, ...)`: the wall cycler;
  - `k = 2`: E1 with `(1, 2m+2+g, ...)` at once;
  - `k` odd: an excursion with `R = (2m)` at the bottom, which returns to E1 only through a Z pass
    that pops `(0, 2m)` last, so the next E1 has `L = (1, 2m+1, ...)`.
- The glider `(1, 4, G, ...)` eats a top entry `r >= 1` of `R` one cell a step (`G += 1`); at `(0, r2)`
  it leaves `(1, r2+1, 4, G+1, ...)`. If `r2` was a push (even), the next two O steps put `r2`
  back and push a `2`: `(1^(r2/2), 5, ...)`, then `(1, 1, ...)` with `R = (r2, 2, ...)`.

### 9. Excursions, read prefixes and wakes [hand] [ran]

An *excursion* is the run from one E event (`R = ()` or `(0)` at a turn) to the next. Each is
finite: the width is fixed inside it (the wall moves only at its end) and every step lowers the
tape lexicographically (§4). So `MacroE0`/`MacroE1` say exactly that there are finitely many
excursions.

An excursion from `(L, R)` reads entries of `L` as `k` down to some depth; call the entries down
to the deepest one read its *read prefix* `P`. The entry after `P` is at most bumped (`g+1`) or
merged (`2m+2+g`), never read, so the excursion and its result depend on `P` alone, and its
result is `Q ++ (bumped next entry) ++ (rest of L untouched)`. Call `Q` the excursion's *wake*.
Since `L` is processed cells above junk, an excursion that reads into the junk has the whole
processed region inside `P`, so after it the processed region is exactly its wake.

**Streaks** [ran]. After an excursion that returns (reads exactly `P`, wake `Q`), call the number
of further excursions that return inside `Q` its *streak*; the excursion after them reads new
input (past `Q`) or ends the run. Over every read prefix, both E forms, with a sentinel entry
after `P` marking the boundary (`gliders3/streak.py t20 W`):

- to 20 cells, streaks are 0, 1 or 2, and every streak of 2 ends in `cyc`;
- at 24 cells, `(0,S) 6588, (0,cyc) 626, (0,glider) 3899, (1,S) 586, (1,cyc) 482,
  (1,glider) 315, (2,S) 6, (2,cyc) 4350`: six streaks of 2 now end by reading new input, e.g.
  from `P = (1, 1, 1, 1, 3, 2, 9)` and from `(1, 3, 0, 1, 1, 1, 3, 7)`, the second through
  `(1, 3, 4, 11, 1)`, `(1, 3, 4, 2, 2, 1, 1, 1, 2)`, `(1, 3, 4, 2, 3, 3, 1) [0]`;
- at 27 cells, `(0,S) 23920, (0,cyc) 2186, (0,glider) 13788, (1,S) 3055, (1,cyc) 1709,
  (1,glider) 1784, (2,S) 79, (2,cyc) 14963`: still at most 2 (5m50s);
- on 20,000 random runs of 40-200 cells (scratch), the processed-only continuation from every E
  visit made at most 2 wall moves.

A constant bound `B` on streaks would prove both lemmas: each excursion that leaves its
predecessor's wake reads at least one more input entry, so a run from `n` input gaps has at most
`(B + 1)(n + 1)` excursions, each finite. For T20, `B = 2` holds over every read prefix to 27
cells, so it is still the live target; but its clean form (2 only on the way to the cycler) fails
from 24 cells, the cases that realise it change with the width, and T19's longest streak went
from 2 to 3 between 18 and 24 cells (§10). A proof of `B = 2` has to work for wakes of every
shape. If it doesn't hold, what's needed instead is a quantity on wakes that each returning
excursion lowers and only reading input raises.

What the wakes look like (scratch probes over random runs and read prefixes): their tops are few —
`(1, S+c)` (the next excursion reads the boundary at once), `(1, e, 1^j)` and `(1, 1, e, 1^j)`
(even `e >= 4`: case (a), on to the cycler), `(1, 2, 4, 2, ...)` (case (b), then (a)),
`(1, 2j+1, 4, ...)`, `(1, 1, 2j+1, 4, ...)` and a few more — but the tails below the top are
varied (the number of wake shapes grows about 1.5x per cell), and some streak excursions read 15
entries deep. The one non-trivial streak step seen is

```
(1, 2j+1, 4, 2c+1, t1, ...)  ->  (1, 3, 4, 2j, t1+2, ...)          c = 1
                              ->  (1, 3, 4, 2j, 2, 1^(c-2), t1+1, ...)   c >= 2
```

and from `(1, 3, 4, 2j, W)` the next excursion goes `(1,5,2j,W) [2]`, `(1,1,2j+1,W) [2,2]`,
`(1^j, W1+1, ...) [4,2,2]` into `W`. There a glider round eats the `4`, pops `(0, 2)`, decrements
the entry below, and two O steps rebuild `(2, 2)` on top: `R = header (4, 2) ++ base`, the base
acting as a counter (`(2)`, `(2,1)`, `(2,1,1)`, ...) that the turn has to outrun to the boundary.
Why it always does is the open part; that race is where a proof of the claim has to live.

### 10. T19 as two stacks; both machines to 28 cells [hand] [ran]

T19's `Mc` on gap stacks (`L`, `R` nearest first, the turn's 1 between them; a list ends where
the tape goes blank). Every turn of a `MacroE` run has `L = (1^m, k, g, X)` with `m >= 1`:

```
k = 0                     halt              L = 1^m   left
(1^m, 2c+2, g, X), R   -> (1^(c+1), g+1, X),  (2m-1) ++ R                        [Ev]
(1^m, 2c+3, g, X), R   -> Z(x = 2m; R) over the base B = (1^c, g+1, X)          [Od]
  Z(x; ())         -> (1, x+1) ++ B, ()                                          [E: wall moves]
  Z(x; (r>=1, R')) -> (1, x+1) ++ B, (r-1, R')
  Z(x; (0))        -> glider
  Z(x; (0, y, R')) -> Z(y; R') over the base (x+1) ++ B
cyc: R = () and L = (1, 3, ...)
```

(`gliders3/t19stk.py`; it agrees with the cell-level macro `gliders3/t19cells.py` on every turn
of 5,000 random runs, and `t19cells.py` with gliders2's `t19mc.py` on the fates of 3,000.) The `Z` of T19 pops pairs `(r, 0)`; T20's
pops `(0, r)` because its Z starts one cell further on.

What falls out by hand:

- **Odd `k` at the wall goes to the cycler in at most two steps.** At `R = ()`, Od gives
  `(1, 2m+1, 1^c, g+1, X), ()`, again odd at the wall, and then `(1, 3, ...)`. So only even
  `k` at the wall starts a real excursion: `(1^m, 2c+2, g, X), () -> (1^(c+1), g+1, X), (2m-1)`.
- **Conveyors.** `(1^n, 2n, 2n-1, 2n-1, ..., 2n-1, g, ...)` moves each `2n-1` from `L` to `R`
  (one Ev step each, the head `(1^n, 2n)` unchanged), and Z moves pairs `(r, 0)` of `R` back to
  `L` as `r+1`. So stuff travels across the turn and back; "consumption" is murkier than in T20.
- **Counter.** `(1, 3, x, X), (r, R')` runs `r` Od steps to `(1, 3, x+r, X), (0, R')`, then pops.

Data:

- **Exhaustive to 28 cells, both machines** (`gliders3/dfs.py t20|t19 n`: every input word of
  at most `n` cells from the exempt starts, as a tree sharing prefixes; the unread rest is a
  sentinel, expanded only when a step reads or bumps it). Every run ends. Most E visits in one
  run: T20 5, 5, 5, 7, 7 at `n` = 12, 16, 20, 24, 28; T19 3, 4, 4, 6, 6, 6 at `n` = 10, 14, 18,
  22, 26, 28. Longest runs at 28 cells: 96 (T20) and 148 (T19) turns. Random T19 runs at 60 and
  200 cells (scratch) also make at most 6 E visits. So the wall moves only a few times, the
  count growing slowly with the input, in both machines.
- **T19's streaks grow.** Over every read prefix (`gliders3/streak.py t19 W`), at 18 cells the
  longest streak is 2 (on the way to the cycler); at 24, `(0,S) 3456, (0,cyc) 740,
  (0,glider) 1665, (1,S) 531, (1,cyc) 354, (1,glider) 80, (2,cyc) 1533, (2,glider) 24,
  (3,glider) 6`; at 27, `(0,S) 8088, (0,cyc) 3171, (0,glider) 5781, (1,S) 3276, (1,cyc) 1888,
  (1,glider) 1548, (2,S) 2, (2,cyc) 6267, (2,glider) 123, (3,glider) 30`. Three excursions in a
  wake (of 9 entries, at 24 cells) happen on the way to a glider, and from 27 cells two in a
  wake are followed by new input.

So T19's streak bound, if it has one, is at least 3 (T20's stays 2 to 27 cells, §9). The data
support that every run ends, that the wall moves few times, and that the excursions inside one
wake are few. Either a constant streak bound or a quantity on wakes that returning excursions
lower would do; the T19 form is the simpler place to look for one: one rule on each side, the
conveyors and the counter above, and odd `k` at the wall already disposed of.

## gliders4 lane (2026-12-29): a measure for MacroE0, MacroE1, MacroE

The third lane on T20 and T19's macro lemmas. Scratch scripts in the lane's scratchpad
(`gl4/`); kept ones go to `decidability/docket4x2/gliders4/`.

### 11. Cheap tries first [ran]

- `--closed-search` from T20's own E moments, over evtc's set [ran, dead]: twelve starts taken
  0, 3 and 8 steps after an E visit (`B` one short of the wall) whose runs don't halt in 20,000
  steps, search bounds 8 and 10: every try leaves the same 171 class transitions (evtc alone
  leaves 177). Expected: E visits do halt from some inputs, so no closed set holds them all,
  and what the search adds is already near evtc's cyclers.

### 12. Streaks are not bounded by 2 [ran]

A beam search over inputs (`gl4/beam.py`: extend the read prefix gap by gap, keep the runs
with the most E visits) finds 9 E visits from the 50-cell input `E1 | 7 12 9 6 6 4` (gaps
nearest first), past the 7 that the exhaustive search sees at 24 and 28 cells; large gaps
are what the exhaustive search couldn't reach. Its excursion from the E1 visit
`(1, 7, 4, 2, 2, 5, 2, 2, 1, 1, 1, 2, 7, 4)` reads exactly that prefix (55 cells) and is
followed by **five** excursions that stay inside the wake before the wall cycler, by
`streak.py`'s own definition (`gl4/streak1.py t20 '[1,7,4,2,2,5,2,2,1,1,1,2,7,4]' '[]'`):

```
[]  1 3 4 3 9 2 3 2 1 3 6 2 2 | S
[]  1 3 4 2 11 2 3 2 1 3 6 2 2 | S
[0] 1 3 4 2 2 2 1 1 3 3 2 1 3 6 2 2 | S
[]  1 1 4 1 1 7 2 1 7 2 1 3 6 2 2 | S
[]  1 6 2 1 7 2 1 7 2 1 3 6 2 2 | S
[]  1 4 1 3 1 7 2 1 7 2 1 3 6 2 2 | S    -> cyc
```

The last three are the quick approach to the cycler (`(1, 1, 4, ...) -> (1, 6, ...) ->
(1, 4, ...)`), but three non-trivial excursions return inside one wake. So the streak bound
`B = 2` of §9 fails for streaks ending in `cyc` at 55 cells.

It fails for streaks that end by reading new input too. `gl4/beam3.py` (the same beam, a run's
streaks counted as E visits between reads of the unread rest as `k`; bumping it is free, as in
`streak.py`) finds, checked with `streak.py`'s own definition (`gl4/verify.py`):

- streak 3 ending in `S` from the E1 read prefix
  `P = (1, 3, 4, 14, 2, 1^14, 2, 1^9, 29, 27)` (31 entries, 136 cells), and from
  `(1, 3, 4, 14, 2, 1^14, 13)` (71 cells);
- streak 4 ending in `S` from `P = (1, 3, 4, 24, 1^10, 2, 1^11, 2)` (84 cells), and from
  `(1, 3, 4, 24, 1^10, 2, 1^3, 2)` (68 cells) in the family `(1, 3, 4, 2j, 1^p, 2, 1^q, 2)`.

So T20's streaks grow with the input, like T19's: no constant `B` works, and the reduction
"`B = 2` gives `3(n + 1)` excursions" has a false premise. The wakes that carry long streaks
are runs of pairs (`1^p`) between small even gaps under the top `(1, 3, 4, 2j)`. What a proof
needs is a quantity on wakes that returning excursions lower, not a count.

### 13. The excursion as a recursion of counters [hand, ran]

The R stack of T20's two-stack form is a stack of counters, and a run between two E visits is
a recursion over them. At a turn with `R = (r, ρ)`, `r` is the active counter: an E step
decrements it (`r ≥ 1`: the turn moves one cell right into its zeros) or, at `r = 0`, pops
`(0, ρ_1)` and moves `ρ_1 + 1` into `L`; an O step pushes `2m` above it. Below the active
counter nothing is ever decremented, so an entry below the top leaves `R` either as the active
counter, exhausted, or as the second of a popped pair, transferred whole. Hence:

```
Sub(L, r):                      a turn with counter r on top, ρ below (untouched here)
  for c = r, r-1, ..., 0:       the turn is at x0 + (r - c)
    halt or left: the fate
    O step: res = Sub(L', 2m)   a child with counter 2m, 2m + 1 cells to the left
            res = α: return β   the child ran out, so this counter is transferred (pop (0, r))
            res = β: next c     the child was cut short, and this counter counts down
    E step: next c
  return α                      this counter ran out; the caller's next one is transferred
```

`L` is threaded through: an E iteration rewrites `L`'s top as §8 says, and each `β` return
puts `r + 1` on `L` under the final `1`. A call completes (`α`) iff none of its children
completes, and is cut (`β`) iff one does. Inside an excursion the stack height is at most the
width, which is fixed, so every call ends: that is §9's "each excursion is finite" again. At
the top, from E1 (`R = ()`), the first O step starts `Sub(·, 2m)`: it is cut (`β`) when a
child completes, which is the next E1, with `L = (1, 2m + 1, …)`; its last iteration (`c = 0`)
is the E0 visit; if it completes the run ends in the glider. From the second E1 on, the top
call is `Sub(·, 2)` almost always, since `(1, 2m + 1, …)` at E1 pushes 2: the E1 visits of a
run are mostly `(1, 3, Z)`, `(1, 3, 4, …)` most of all.

So `MacroE0`/`MacroE1` say: the top-level loop "E1, then `Sub(·, 2)`, cut by a completing
child, then E1" runs finitely often. What would bound it is a quantity on `Z` that each cut
lowers. Bottom-first lexicographic order on `L` (gap entries read from the far end, a larger
entry counting as smaller) does fall at every excursion, since the read prefix is rewritten
and the entry under it bumped, but it isn't well founded once entries can grow without bound,
and the wall cycler `(1, 4, g) → (1, 4, g + 1)` is exactly such a chain.

### 14. What an infinite run would have to look like [hand]

Cells freeze from the left in any run (§4), so in an infinite one let `q` be the deepest gap
entry bumped infinitely often: everything under it is eventually fixed, `q` grows without
bound, and every bump of `q` is an excursion that reads the whole block `F` above it. Between
bumps the excursions stay inside `F`. A bump by `δ` narrows `F` by `δ - [the excursion ends at
E1]`; an E1 inside `F` widens it by one. If `F`'s width is bounded along the bumps, some `F`
repeats and the run is a translated cycler of the macro system; if not, the streaks inside `F`
grow without bound. So `MacroE0`/`MacroE1` come down to (A) the wall cycler is the only
translated cycler of the macro system and (B) no wake carries ever longer streaks inside a
block that keeps being re-read. Neither is proved.

- (A) on data [ran]: `gl4/tcyc.py`, 20,000 random fronts of 10 to 80 cells (E1 and E0
  starts, the rest a symbolic sentinel that may be bumped but not read): none returns to an
  E visit with the same block above a bumped sentinel; 9,063 end in the glider, 7,151 in the
  wall cycler, 3,786 read the sentinel. `dfs.py` to 28 cells would have looped on any
  translated cycler that fits, and didn't.
- (B) is where §12's streaks live: they grow (3 at 136 cells, 4 at 84) but each ends.

### 15. The E-visit count grows slowly [ran]

Most E visits in a run, T20: 7 by exhaustion at 24 and 28 cells; 9 by beam search
(`gl4/beam.py`, gaps to 16) from `E1 | 7 12 9 6 6 4` (50 cells); a beam with gaps to 40 found
no more than 8. T19 (`gl4/beam_t19.py`, gaps to 30): at most 5 visits after the start (59
cells), within the 6 the exhaustive search sees to 28. With the in-wake streaks unbounded but
the visit count barely moving, the counts look like a slowly growing function of the input
(gaps and pair runs matter through their residues mod 2 and 4: over `(1, 3, 4, 2j, 1^p, 2,
1^11, 2)` the number of visits before new input is periodic in `j` and `p` mod 4 except at a
few resonant pairs, 3 at `(8, 10)` and 5 at `(12, 10)`).

### 16. T19's streaks reach 4 [ran]

`gl4/famsearch.py t19` (40,000 random read prefixes built from runs of `1`s and gaps to 30,
streaks by `streak.py`'s definition through `gl4/streak1.py`) finds a streak of 4 ending in the
wall cycler from `(1^19, 4, 1, 8)` (54 cells), and a streak of 2 ending by reading new input
from a 100-cell prefix; the exhaustive count at 27 cells (§10) already had `(2, S)` twice,
smallest `(1^7, 2, 0, 2, 6)`. The 4-streak, E visit by E visit (`gl4/phi19.py`):

```
start  1^19 4 1 8 S
E      1 38 3 4 1^2 S
E      1 2 3 37 2 2 1 S
E      1^2 5 3 4 1 2 1 5 4 3 3 3 2 2 S       (126 turns)
E      1 5 1 4 4 1 2 1 5 4 3 3 3 2 2 S
E      1 3 1 2 4 4 1 2 1 5 4 3 3 3 2 2 S     then cyc
```

The E-visit beam (`gl4/beam_t19.py 3000 30 30`) reaches 5 visits after the start, from
`(1, 10, 1, 16, 19, 19)` (59 cells), the same shape: a long first excursion, then `(1, 5, …)`,
`(1, 3, 1, 2, …)` and the cycler. A streak beam with gaps to 50 (`gl4/beam3.py t19 1500 50`)
finds nothing past 2. So T19 has no streak bound of 2 either, though its long streaks seen so far
all end at the cycler.

### 17. Where this leaves the two lemmas [open]

No proof. What the lane established:

- closed-search from the machines' own exempt moments can't work (§11), so the lemmas are needed;
- constant streak bounds are false for both machines (§12, §16), which retires §9's plan;
- an infinite run would be either a translated cycler of the macro system or a wake carrying
  ever longer streaks inside a re-read block (§14), and the first isn't seen to 80-cell fronts;
- the excursion is a recursion of counters whose calls all end (§13); the open part is the
  top-level loop, one E1 per cut.

What looks most promising to me: an ordinal on the Sub call tree rather than on the tape, since
the tape orders tried (bottom-first lex, the counts in §11's quant/pq probes) either aren't well
founded or aren't monotone. The resonances in §15 (visit counts periodic in gaps mod 4 except at
a few points) suggest an invariant mod 4 on the `(1, 3, 4, 2j, 1^p, …)` wakes that a hand
analysis of that one family could find.

### 18. One word recursion for T19, T20 and #14 [lean, open, 2026-12-31]

For T19, [§30](#30-t19-and-m7-on-finite-tapes) continues this
reduction with exact tests in both directions.

[`Gliders/Scan/`](../../lean/Decidability/M4N2/Gliders/Scan/) gives
a common sufficient condition for all three holes. It uses no rank.
The only difference between the tables is D on 0, and the only
differences in the recursion are a pair of bits `P` and the stopping
words.

| Table | Code | D on 0 | P | Short cycle |
| --- | ---: | --- | --- | --- |
| #14 | 3854597343 | 0LA | 00 | 11100001 |
| T20 | 3854597479 | 1LA | 10 | 1110001 |
| T19 | 3854597411 | 0RA | 11 | 111001 |

**A second cycle for #14.** With B on the first bit of each word
and blanks beyond the last, the following are exact simulations.
The left tape is arbitrary and each arrow adds a blank on the left.

    11111000010010000100010001    → 405 steps
    111000000100010000100010001   →  33 steps
    11111000010010000100010001

Thus the pattern moves two cells right in 438 steps, forever.
[`Few2/F14/Glider.lean`](../../lean/Decidability/M4N2/Few2/F14/Glider.lean)
checks both arrows by `Margin.vrun` and proves nonhalting on the
whole family. The usual short cycle takes 25 steps per cell on
#14, 21 on T20 and 19 on T19. Adding the long cycle's phases to
evtc gives 219 × 150 side states for #14. A five-second sweep rank
left 72,982 class transitions [ran].

**The scan.** Start in B on the first cell of `w`, with 0 immediately
to its left and an arbitrary word beyond that. A stop is a certified
escape. A live result is a return across that 0 to the next cell on
the left, either in A with right word `x` or in D with right word
`0x`. Call the results `a(x)` and `d(x)` respectively. A further
zero on the left turns either of them into an A return with word
`L(a(x)) = 1x` or `L(d(x)) = P x`.

Write `U` for the scan. The following are the constructors of
`Scan.Eval`, with stops propagated from either call. The short
cycle and the first word of the long cycle for #14 can stop directly.

    U(empty)         = d(1)
    U(0v)            = d(1v)
    U(1 0^k)         = stop
    U(11v)           = d(00x)              if U(v) = d(x)
    U(1 0^(k+1) 1v)  = a(1^k P 00x)       if U(v) = d(x)
    U(1 0^k 1v)      = a(1^k L(U(x)))     if U(v) = a(x)

The last rule is the nested call. Two ones separated by `k` zeros
leave `0^k 10` in tape order. The return across the last 0 in A
therefore starts a fresh scan on `x`. The unprocessed left word
gets shorter with each completed return. At the left end all
three left-moving cases escape. `Scan.code_decided` turns totality
of `U` into a decider on all tapes in all four states.

**Where to prove totality.** A D return has `|x| ≤ |w|` unless
`x = 0^(2n) 1`. Define a family of words inductively.

- Include every `1^k P 0^(2n) 1`.
- From any word `x` already included and any live result of `U(x)`,
  include `1^k L(U(x))` for each `k`.

An A return has `|x| ≤ |w|+1` or belongs to this family
(`Scan.a_bound`). In the nested rule the original input has at least
two more cells than `v`, so the second call is on a shorter word
or on a member of the family. For words with an even leading run
of ones the fourth rule iterates down to a D return. If an odd
initial run is followed only by blanks the scan stops.

It remains to show that **each word in the family with an odd initial
run of ones followed by a positive gap and another one** has some
finite evaluation. This is `Scan.Remaining`. The implication
`Scan.decided_of_remaining` and the decider use only `propext` and
`Quot.sound`. All three instances are still open.

**T19, two odd gaps and a suffix test [Lean].** Write `H = L ∘ U`
on live results. A pair of leading ones on a word returning `a(x)`
changes the result to `a(H(x))`. We propagate a stop at any point.
Use the following words, with all indices starting at zero.

    O_i(t)       = 0^(2i+1) 1 t
    B(i,m,t)     = 1^(i+2) 0^(2m+2) 1 t
    C(n,m,t)     = B(2n+1,m,t)

Every A result has the form `B`. On input of form `B` every A
result has tail `O_i(O_j(t))`. For the induction keep one
intermediate fact. If the gap from the first to the second one
in the input is even, the output in A has either an odd gap in
its tail or the form `C`. In the nested rule a further D return
is impossible on `C`, and otherwise adds an odd gap by

    H(B(2i,m,t)) = B(0,i,O_m(t)).

Thus the family generated above consists of runs of ones and
words `B` whose tails are empty, a single `O_i` on empty, or
`O_i(O_j(t))`. The first two tails on `C` give stops by induction
from the wall `111001`. For the last tail, suppose first that
`U(t) = d(0^(2r) 1 v)`, i.e. the initial run of ones in `t` has
even length. Write `T = O_i(O_j(t))`, `D = O_j(O_r(v))`.

    U(C(0,0,T))   = a(C(i,1,D))
    U(C(0,1,T))   = a(C(0,i,O_1(D)))
    U(C(0,m+2,T)) = a(C(0,0,O_0^m(O_i(O_1(D)))))

In the last two lines the output has at least three odd gaps
after the even one. Applying the same formulas once gives an H
result with an even initial run, so every subsequent H is explicit.

It suffices to test `C(n,m,O_i(O_j(t)))` with **an odd initial
run of ones in t**. Require H to perform any prescribed finite
number of crossings or reach a stop. When `m = 1` also test the
variant inserting a single leading one after the first crossing.
To see why this suffices, induct on the number of crossings for
`n ≤ 1` or `m = 1`. The last two formulas followed by at least
one H give an A payload `B(2l,p,u)` with `l ≤ 1` or `p = 1`.
Crossing this gives `C(l,p,u)`, within the induction. In the first
formula with one extra pair (`n = 1`), the extra crossing leads to `1 H(C(i,1,D))`.
This is the variant test if `v` starts with an odd run. Otherwise
the second formula puts it within the induction for `i = 0`,
or gives an even initial run for `i > 0`. Finally for arbitrary
`n` the first formula only needs `n` crossings on `C(i,1,D)`.

[`Scan/T19Tests.lean`](../../lean/Decidability/M4N2/Gliders/Scan/T19Tests.lean)
proves `tests_iff` (equivalence with scan totality) and
`decided_of_tests`, both with only `propext` and `Quot.sound`.
The odd-suffix tests remain open.

### 19. T9 by right scans and an exact cycle [Lean, decided]

`0LA1LB_0LC---_1LA0RD_1RC0RC`, code 656020725.
`Decidability.M4N2.Gliders.T9.decided` covers every state and finite tape.
The proof is in `Gliders/T9/`. Run `cd lean && lake build GlidersBatch`.

**Two scans.** Start in C on the right word w, including the cell
under the head. On reaching the first unprocessed cell on the left,
return either in A with right word x, written a(x), or in C with
right word 01x, written b(x). Let G(w) be the auxiliary scan starting
in C on 101w with an extra 0 on the left. It returns in A with right
word G(w). A scan can instead enter a known nonhalting set.

```
C(ε)   = a(1)          C(0w) = a(1w)          C(1) = b(1)
C(10w) = b(x)          if C(w) = a(x)
       = a(G(x))       if C(w) = b(x)
C(11w) = a(00x)        if C(w) = a(x)
       = a(0101x)      if C(w) = b(x)

G(ε)   = 0101001
G(1w)  = 10100x        if C(w) = a(x)
       = 1010101x      if C(w) = b(x)
G(0w)  = 0 G(x)        if C(w) = a(x)
       = 101 G(x)      if C(w) = b(x)
```

For example C on 10w reaches C on w in two steps, with 10 waiting
on the left. If C(w) returns b(x), it puts C on 101x with the
remaining 0 waiting, precisely the start of G(x).

**Cycle.** When the argument of G is exactly `010101011`, take two
steps to C on `1010101011`. After 41 more steps the right word and
state are the same and the left word has gained 100 (nearest first).
The theorem `period` in `Tape.lean` checks this with
an arbitrary left context. The same predicate detects the left
escape, A on blank with no further cells to the left.

**Weight.** Read w from its far end starting in color 0, adding a
weight per transition. The measure is the sum W(w) plus a final
bonus depending on the color and on the scan, C or G. To find the
table, track the first nine bits with zero padding and separately
recognize the exact suffixes of the exceptional word, including
the empty suffix. This gives 522 colors. Merge colors and solve
the linear inequalities again, retaining the exact test. The final
certificate in `Data.lean` has 89 colors and 342 return entries.

A return entry (j, e) in the row for the input color records a
possible output color j and the inequality W(x) + e ≤ W(w) + 1024.
The three lists are for a, b and G in that order. In `Check.lean`,
`First` checks the decrease to the first C call. `Nested` uses that
call's return entry to check the decrease to G and both entries to
bound the final result. `stamp_check` verifies that the color used
to bypass the induction really implies the exact cycle word.
Lean checks these inequalities on the integer table by kernel
reduction. The search and rounding are outside the proof.

Induction on the measure proves termination or escape, together
with the return inequalities. Induction on the left word handles
the rest of the computation. A, B and C consume one cell at a time
unless C on 1 launches a scan. D simply steps to C. The decider
and correctness theorem depend only on `propext` and `Quot.sound`.

### 20. T11 and T12 by counting returns [Lean, decided]

T11 `0LB---_0LC0RC_0RD1LA_1RB0RB` and T12 (#67)
`0LB---_0LC0RC_0RD1LA_1RB0RD` differ only at D on 1. The
[shared proof](../../lean/Decidability/M4N2/Gliders/T11T12/Decided.lean)
starts with two right scans G and J. Both tape words are nearest
first. G(w) reads w in B with 10 on the left. J(w) reads w in
the target of D on 1, with 0 on the left. The two returns b(x)
and c(x) read the next left cell in B and C respectively, with
01x and 0x on the right.

Before reaching the blank end, J has budget |w| and G has
|w|+1. A b(x) return costs |x|+1, a c(x) costs |x|, and x
starts with 0. For example G(100w) runs G(w) with 010 pending.
This block changes b(x) to b(001x). On c(x) it launches J(x)
with 000 pending. The budget of G(w) bounds |x|, so the new
scan has strictly smaller budget than G(100w). Each pending 0
changes b(x) to c(01x) or c(x) to b(x).

The other outcome of either scan is b(0) with a stack of
s = 0 and u = 010 pending. Here a pass either consumes the
stack or reaches another b(0) with a new stack in a positive
number of steps. The [transducer](../../lean/Decidability/M4N2/Gliders/T11T12/Pass.lean)
works in two modes, starting at b(0x) and c(010x). Its results
are exit, a(v) for G(10x) with v pending, and b(v) for G(x)
with suv pending. At empty x these requests lead back to b(0)
with uv and suv pending respectively.

Read the stack from the far end. Label each word by how many
passes return, capped at 15. To compute the next approximation,
keep the current DFA state together with the two pass results
on the part read so far, replacing each result's stack by its
DFA state. An exit has count 0. A return has count one more
than that of the new stack, up to the cap. Minimize after
each round. The [generator](../docket4x2/gliders2/t11t12.py)
finds 1,783 DFA states and 8,679 triples witnessing closure.
[Lean](../../lean/Decidability/M4N2/Gliders/T11T12/Count.lean)
checks both transitions of every triple, the initial triple,
and the count equation. Crucially, a return to a stack of
count 14 fails the check. Thus count 15 always leads back to
15, and every smaller count decreases on a return. The finite
bound is sharp on ssuuusu.

The decider recognizes these infinite stacks on any prefix of
the left tape and also the six-step left drift. In particular
`C:111001111[0]` reaches the same infinite stack `uususususu`
in 710 steps on T11 and 628 on T12.
`long_glider` checks both starts. Induction on the remaining
left word finishes the proof for arbitrary states and tapes.

`lake build GlidersBatch` checked both executables and proofs
using only `propext` and `Quot.sound`. Against a 1,500-step
simulation through seven cells, all 6,152 starts agreed for each
machine. T11 halted on 2,009 of them, the longest in 79 steps.
T12 halted on 2,013, the longest in 70 steps.

### 21. T24 by removing unpaired ones [Lean reduction] [open]

T24 is `1LB---_1LC0RD_0LB1LA_1RB0RB`, code 4119685996. Both
tape halves are nearest first. The [left scan](../../lean/Decidability/M4N2/Gliders/T24/Scan.lean)
L(w) starts in B reading w. A return b(x) is B at the next
unread right cell with 00x on the left. A return d(x) is D at
that cell with 0x on the left. T, S, V consume 01, 1, 111
respectively. The successful cases are

```
L(1w)    = d(w)             L(00w) = T L(w)
L(010w)  = V L(w)
T d(x)   = d(10x)           T b(x) = S T L(0x)
S d(x)   = b(x)             S b(x) = d(00x)
V d(x)   = b(00x)           V b(x) = d(0000x)
```

All individual scans terminate or reach a detected drift. Count the
left cells of a return, including its 00 or 0. L stays within its
input length and T adds at most two. In the nested branch T b(x)
has input length |x|+2, and both inner calls have input length at
most |x|+1. Induction on the number of unread right cells handles
arbitrary right halves.

At the blank right edge iterate b(x) → T L(0x) or d(x) → V L(x).
Cut b(10101w) and d(1010w) immediately. In 23 and 21 steps
respectively the same configurations recur with w replaced by 0w
and 100w. In a direct trace the start
b(101101101011011010010101010110101101101011) takes nine returns
and 2,349 machine steps to get to the D drift.

Count the ones followed by a one or the end of the word. The count
never rises, since all added prefixes end in zero. If it stays
constant, each use of the first rule consumed a 1 followed by a 0.
Then the whole derivation projects to the maximal prefix of blocks
0 and 10. Write digits 0 and 1 for these two blocks. The only
changed rules in this notation are

```
L(1w) = d(0w)       L(01w) = V L(w)       T d(x) = d(1x)
```

The cuts become b(111w) and d(11w). The remaining goal
[`T24.DigitTermination`](../../lean/Decidability/M4N2/Gliders/T24/Digits.lean)
asks for accessibility of every tagged digit word under these returns.
Induction first on the count, then on accessibility of the projected
prefix, proves that this suffices for the machine on all tapes.
[`eight`](../../lean/Decidability/M4N2/Gliders/T24/Example.lean)
certifies eight successive returns on the digit word
d(101001111000000101000000101) before a drift. No uniform cap is
known. `lake build GlidersBatch` checked the reduction, including
`decided_of_digits`, using only `propext` and `Quot.sound`.

**Two pending pairs.** Write P = 00 in the digit alphabet. Call a
word anchored if it lies in `(1|00)*11.*`. The suffix after 11 is
arbitrary. The [scan invariant](../../lean/Decidability/M4N2/Gliders/T24/Anchor.lean)
proves that two successive T's, starting at *any* exit, return an
anchored word whenever both succeed. Here is the induction.

* L on an anchored word, or any word starting in 1, can only return
  d. Indeed L skips each initial P at the cost of a T on d.
* The first T returns d on an anchored word or a word starting in 1,
  or b on an anchored word or one starting in P or 1PP. A second T
  from any of these alternatives returns an anchored word. To check
  the b case, put Z(x) = T L(0x), so T b(x) = S Z(x).
* Z(x) is anchored with one possible exception, d(1PPw). If x is
  anchored or starts in P or 1PP, the exception drops out. Indeed
  Z(Pw) = T Z(w), and the extra T handles the exception too.
  Z(1w) = T V L(w) gives an anchored word if L(w) returns d, since
  T b(Pu) = S T Z(u). If L(w) returns b(u) we get d(1PPu).
  For anchored 1w, L(w) can only return d. For w starting in PP,
  L(w) itself uses two T's, so u is anchored. The Lean proof
  packages the clauses in one induction on the scan derivation.

It suffices to handle anchored words. One return from d gives V
of some exit, hence b(Px) or d(PPx), both anchored after one more
return. From b we have the Z clause above. Finally, anchored d
returns to b(Px), and b(Px) returns to T Z(x). Anchored b(1w)
has L(w) = d(x) if it succeeds, so it returns to S T Z(x).
Thus [`Pending`](../../lean/Decidability/M4N2/Gliders/T24/Pending.lean)
asks for accessibility only of T Z(x) and S T Z(x). Both are
anchored by the two-T result.

### 22. T2 by a nine-state weight on the return [Lean decided]

T2 `---0LB_1RC0LC_1LA0RD_1LB1RD` (code 69870271) has a long
counter transient in [the triage](4x2-triage.md). The proof works
one level above that counter. A single nested scan can already
take exponentially many machine steps. Only the returns of the
whole scan need a weight.

Both tape halves are nearest first. Start B on the left word w
beginning with 1. Its return M(w) is the new left word when D
reaches the original right half. P(w) starts B with 101w and
F(w) with 1011w. For Z(w), start B on w with 0, k+2 ones, 0
pending on the right, for arbitrary k. When it returns the new
left word is 101, k ones, Z(w). These are all the
[successful rules](../../lean/Decidability/M4N2/Gliders/T2/Rules.lean).

```
M(11w)  = 01w          M(101w) = P(w)
P(0w)   = 101 Z(w)     P(1w)   = F(w)
F(1w)   = 1 F(w)       F(01w)  = 101 M(P(w))
Z(0w)   = 1 Z(w)       Z(11w)  = 011w
Z(101w) = 1 M(P(w))
```

[Length](../../lean/Decidability/M4N2/Gliders/T2/Total.lean)
suffices for each scan. P always returns a leading 1 and adds
exactly three cells. Calling M on that result can require P
only on an input at most as long as w. That is strictly shorter
than the outer P input. Unmatched patterns either halt or reach
B drifting left through blanks.

D handles arbitrary right halves one cell at a time using this
scan. At the blank right edge a leading 0 on the left makes D
drift right. Leading 11w becomes 101w. From 101w, two restarts
give 101 followed by P(w) without its leading 1. This jump
reduces the number of leading ones of w until a jump gives an
01 prefix. From there one more jump if needed gives 011.
On the remaining suffix x, pairs of jumps now implement

```
K(x) = M(F(x)).
```

The [weight](../../lean/Decidability/M4N2/Gliders/T2/Weight.lean)
reads x from the far end, then adds a bonus for the final state.
The nine states come from merging a five-bit window, fitting
nonnegative transition weights and a bound on the weight change
for each mode and pair of endpoint states. Lean checks the bounds
against all nine scan rules. The two bounds for F and M together
force a strict drop on K outside color 7. That color forces prefix
01011. The [cycle proof](../../lean/Decidability/M4N2/Gliders/T2/Stop.lean)
composes the successful rules twice on an arbitrary suffix.

```
01011v → 101101011v → 01011 01101011v
```

Thus D with left prefix 10101101011 at the blank right edge
keeps going forever. On the minimal example the two K returns
take 384 Turing steps.

`lake build GlidersBatch` checked the decider and proof using
only `propext` and `Quot.sound`. All 6,152 starts through seven
cells agreed with a 1,500-step simulation. There were 4,158
halts, the longest in 111 steps. This closes the last hole in
group A.

## 23. M3 right scans and triples

[lean] [open] M3 (#66) `---1LB_1RC0LD_0RB1RC_1LA0LB`, code
263041597. The [scan](../../lean/Decidability/M4N2/Gliders/M3/Scan.lean)
starts just after B crosses a zero to the right. It works on the
remaining right word w, nearest cell first, with arbitrary tape to
the left of that zero. Write b(x) or d(x) for a return to the
untouched left half with x on the right. S toggles the tag and
prepends 0 to the word.

```
G(01x) = b(110x)
G(1x)  = S G(x)
G(00x) = b(11y)     if G(x) = d(y)
G(00x) = S G(y)     if G(x) = b(y)
```

On an empty word or a single 0 the machine escapes right. Every
successful scan returns a word of length |w|+1. Both recursive
calls on 00x therefore have shorter inputs. Every b return has
form (00)^k 110v. A d return has one extra initial zero.

At the blank left edge D halts via A and B repeats on the returned
word. Other left contexts reduce to this case by induction on
their length. Two 25-step identities on the right word in B at
that edge cut the drift for every suffix v.

```
001100011v → 1100000110v → 001100011 00v
```

Count overlapping occurrences of 111. A scan never increases this
count. For equal counts, the same scan rule works on the words
cut immediately before their first triple. In the 01 case equality
ensures 1x does not start with a triple. In the third case y starts
with 0. In the last case both calls preserve the count.

The [reduction](../../lean/Decidability/M4N2/Gliders/M3/Clean.lean)
first inducts on this count, then on accessibility of the cut word.
It remains to prove `CleanTermination`, accessibility under b returns
outside the drift for words (00)^k 110v containing no 111. The
[example](../../lean/Decidability/M4N2/Gliders/M3/Example.lean)
certifies ten successive such returns followed by d on a 73-bit input.
`lake build GlidersBatch` checks the conditional decider and the
example with only `propext` and `Quot.sound`.

## 24. M6 and M7 by powers of one operation

For the related T19 and M7 arithmetic recursions, see
[§30](#30-t19-and-m7-on-finite-tapes).

[Lean reduction, open] [`CDScan/`](../../lean/Decidability/M4N2/CDScan/),
[`Gliders/M6/`](../../lean/Decidability/M4N2/Gliders/M6/),
[`Gliders/M7/`](../../lean/Decidability/M4N2/Gliders/M7/).
The two families in [`4x2-gliders.md`](4x2-gliders.md) §§3,5
can be cut at the blank left edge. No description of the set of
intermediate tapes during a period is needed.

| machine | standard table | B1 | code |
|---|---|---|---|
| #33 | `---1LB_1LA1LC_1RD0LC_0RC0LA` | 1LC | 255152729 |
| M6 | `---1LB_1LA0LC_1RD0LC_0RC0LA` | 0LC | 254484561 |
| M7 | `---1LB_1LA1RC_1RD0LC_0RC0LA` | 1RC | 255486813 |

The three machines agree off B1. Scan 0w in D until the first
crossing of the starting cell to the left. The result is A with
right word x, B with 1x, or C with x. The full right word has
length |w|+1. The nested call made after an initial 00 takes an
input of length |w|−1. Every scan finishes or reaches the
rightward walk on blanks (`CDScan.total`).

The frontier is C on a blank with no cells to the left and 0w
to the right. It writes 1 and starts the scan. C results start
a new visit. On M6 and M7, B results also start a new visit.
The rest halt. Induction on the unexamined left half handles
arbitrary starts. Thus #33 reduces to termination of the C
iteration (`decided33`).

### The word operations

On M6 and M7 let R(w) be the next frontier word and J(w) = R(1w).
Put i = 1 for M6 and i = 0 for M7. The following rules give
exactly the successful returns, writing powers for iteration.

    R(0^(2k) 1 x)   = J^(k+1)(x)
    J(0^(2k+1) 1 x) = i 1^(2k+2) 0 x
    J(x)             = 0 R(x)           when R(x) exists

`r_iff` and `power_iff` prove both directions. Each R adds one
cell. Between consecutive returns the word has shape
`0^(2k) 1^(2n+3) 0 x` on M6 and `0^(2k+2) 1^(2n+2) 0 x` on M7
(`frames_iff`).

### M7

For every positive odd j, let W be `00 1111 0 111 0 1^j 01`.
Then R(W x) = W 0 x for every x. In `M7/Drift.lean`, the identity
J²(101x) = 0 J²(10x) moves two ones out of the way. The odd
rule evaluates the remaining variable run. The guard checks the
fixed prefix, the parity of j and the final 01.

### M6

Fix a positive even j and put

    V(b,x)   = (10)^b 1110 1^j 01 x
    W(k,b,x) = 0^k 1110 V(b,x).

For all nonnegative r, a and arbitrary x, with b = a+r,

    R(W(4r+4,2a,x))    = 1^(2b+5) 01 V(b,10x)
    R²(W(4r+4,2a,x))   = W(2b+4,b,10x).

In particular r = a gives a drift by two cells. Whenever b is
even the second word is already in this family with parameter
b/2. The guard detects this entire set by counting blocks of
0000 and 1010, then testing the final run and delimiter
(`M6.glide_iff`).

The proof uses J²(0101 x) = 0000 J²(x), and
J²(1101 x) = 0 J²(110 x). On a block
`0^(2k+1) 11 (10)^a s`, two applications of J increase both k
and a by one. Together these give the inner calculation
(`M6.runPairs`)

    J²(110 V(2a,x)) = 0^(2a+3) 11 V(a,10x).

Another 2r applications increase both counts, then a single J
finishes the first return. `M6.pair_sound` realizes the pair of
returns on the actual machine.

Both guards are executable. `decided_of_termination` in each
namespace asks for accessibility of R outside the guard on the
indicated shapes. These two hypotheses remain open. Direct
simulation agreed with the frontier return rules on all 8,191
words through 12 bits for each of #33, M6 and M7. It also checked
the periods on four suffixes per instance, with j through 27 on
M7 and j through 18 and a through 9 on the aligned M6 family.
Build with `cd lean && lake build GlidersBatch`. The axiom checks
use at most `propext` and `Quot.sound`.

## 25. Two odd runs on M7

Work in `lean/Decidability/M4N2/Gliders/M7/`. When a frontier word
beginning in 00 returns and the next word returns as well, the
intermediate word has the form

    W(a,b,i,j,t) = 0^(2a+2) E(b) D(i) D(j) t
    E(b) = 1^(2b+2) 0
    D(i) = 1^(2i+1) 0.

All four parameters are nonnegative. The odd runs in D(i), D(j)
come from the odd rule for J. On computing R(00w), either R(w)
has an odd number of leading zeros and J turns the even run
into an odd run, or R(w) itself has a positive even number of
leading zeros and R(00w) = 0 R(R(w)). The latter case recurses
with one fewer output zero. In the first case, if w already
begins with 00 or E(b), the odd-leading output of R(w) supplies
another odd run. This gives `two_odd` in `OddPair.lean`.
By §24 all sufficiently late words on a continuing orbit start
in 00, so the restriction applies throughout the orbit after
the initial returns.

On W, the next return has the following exact factorization,
including the condition that all the operations are defined
(`factors_iff` in `Factor.lean`).

    J^a(0 J^b(0^(2i) J(00 J(0^(2j) J(0t)))))

In particular t must contain a one. Call a word covered when
it has the form W(0,b,i,j,0^(2m) 1 x). Its last zero run,
including the delimiter of D(j), has odd length. These are all
the returns on covered inputs, with V = D(j) D(m) x.

    b = 0      0^(2i+2) E(1) V
    b = 1      00 E(i) D(1) V
    b = k+2    00 E(0) (10)^k D(i) D(1) V

The proof in `Runs.lean` uses the promotion identity of §24.
The second and third outputs are always covered. Away from the
glider, at most **seven** consecutive returns can have covered
inputs. For the proof set C(0..3) = 2,1,4,4 and C(n) = 5 for
n ≥ 4. The following positive height strictly decreases whenever
both the input and the output are covered and outside the glider.

    b = 0, i = 0     C(j)+1
    b = 0, i > 0     1
    b = 1            C(i)
    b = 2            3
    b = 3            C(i)+2
    b ≥ 4            4

The bound is attained on W(0,3,4,0,1 x) for arbitrary x
(`Seven.lean`). Direct simulation from the left frontier
with word `001111111101111111110101`, with and without extra
suffixes, visited the next seven frontiers at steps 305, 422,
687, 880, 949, 1038 and 1147. The simulator also agreed with
the factorization on 16,384 inputs and the three explicit
returns on 5,400 covered inputs.

`Cross` skips the covered stretches. It goes from an uncovered
word to the next uncovered word by one to eight returns. If
R(00w) can itself return, then R(w) must return to a word
with an odd number of leading zeros. This is impossible when
w and R(w) are both covered. Stripping further initial pairs of
zeros preserves the existence of two returns (`can_strip`).
It follows that the only starting forms needed for accessibility
of Cross are

    W(a,b,i,j,0^(2m+1) 1 x)
    W(a+1,0,i,j,0^(2m) 1 x).

The first has a positive even final zero run. The second has
an odd final zero run, at least four initial zeros and exactly
two ones in the first run. `Cases.lean` proves `residual_iff`
and `decided_of_residual`. Accessibility on these two forms
remains open. Build with `cd lean && lake build GlidersBatch`.

## 26. One extra zero or a third odd run on M7

The two families of §25 shrink further. It suffices to prove
accessibility of Cross on the following words, with arbitrary
nonnegative parameters and arbitrary finite x subject to the
indicated exception.

    single(a,i,x)     = W(a,1,i,0,01 x)
    triple(a,i,j,m,x) = W(a+1,0,i,j,D(m) x)    exclude m=0 with x starting in 00

Here is the invariant. Allow the leading zero count of W to be
any positive number h and say the tail t is *third* if it starts
with D(m) for some m. Each level includes all earlier levels.

* Level 0 requires a third run if b = 0.
* Level 1 requires a third run unless b = 1, j = 0 and h ≥ 2.
  When b = 1 and i = 0 the tail cannot start in 100.
* Level 2 excludes 1000 at the start of t when b = 0.
* Level 3 excludes 000 at the start of t when b = 1 and j = 0.

A return on a frame (a positive even number of zeros followed
by E(b) and any word) gives level 0. For the new condition b = 0,
peel the first two zeros as in §25. In the odd case a single
leading zero on the intermediate word is necessary to produce
E(0). This is impossible for R on E(b) followed by any word.
If the inner input is itself a frame, its output has the two
odd runs of §25 and J adds one. The even case recurses. The
intermediate word of any two returns starting on 00 also has
level 0 (`Third.lean`, `Level.lean`).

Both R and J increase the level by one, up to 3. Induct on the
size of the output. For J on an odd h, the new first odd run
is the old E(b) with its first one removed. The old second
odd run becomes the new third. For even h use J(w) = 0 R(w).
For R on h ≥ 4, peel 00 and apply R and J in succession. For
h = 2 and a covered input use the three explicit rules of §25.
In particular, the four-ones rule transfers the exclusion of
100 to that of 1000, and the two-ones rule transfers the latter
to that of 000.

The remaining case is h = 2 with t = 0^(2m+1) 1 x. Here b > 0.
In the factorization of §25, J(0t) starts with at least two
zeros, an even run and an odd run. Then J(0^(2j) J(0t)) has
level 0. If its argument has an odd leading zero count, the
new even run has length at least four. Otherwise use the frame
result. Applying J to 00 followed by a level 0 word gives level 2
directly in the odd case and by two inner returns in the even
case. The remaining b operations reach level 3.

Thus four initial returns suffice to reach level 3, which
persists through covered streaks. In the first family of §25
the odd extra zero count must be one and b = 1, j = 0. In the
second family b = 0 forces a third odd run and the exclusion
of 1000 gives the exception above. See `Raise.lean` and
`Narrow.lean` for `Level.next`, `narrow_iff` and
`decided_of_narrow`. The two accessibility claims remain open.

## 27. Testing both M7 families on strictly shorter words

Write d(w) = n when n ordinary returns from w reach a word
with an odd number of leading zeros followed by a one. This
is a partial function. For example d is undefined on a glider.
Testing d(w) = n requires only n calls of the scan. Use P for
prepending 00.

**Predicting J powers.** Suppose J^k(Pw) admits another return.
Assume that any odd-leading R(w) has the level 0 shape of §26,
as holds for all frames and for all results of R. Then
`predict` in `M7/Predict.lean` gives exactly two possibilities.

* The output is P R^(2k)(w).
* For k > 0, d(w) = 2k−1. If this last word is
  0^(2a+1) E(b) D(i) D(j) t, the output of the power is
  W(0,a,b,i,D(j) t), which is covered.

Indeed J(Pw) = 0 J(R(w)) when R(w) exists. If R(w) begins
with an even number of zeros, this is P R²(w). If R(w) begins
with an odd number of zeros, the odd rule gives the second
case. It must come last since a further J on a covered word
would produce an odd leading zero count, which J preserves.
Both formulas also work in reverse (`Prediction.power`).
When the output admits **two** further returns the first
case forces d(w) = 2k+2 by stripping P as in §25.

**Single.** Set

    v = J(J(001 x))
    s = 0^(2i) J(00 v).

The length of s is the length of single(a,i,x) minus 2a+2.
Its return formula is J^a(0 J(s)). For positive a, keep only
inputs where s exists and d(s) is **2a or 2a+3**. Indeed an
odd-leading s would make 0 J(s) covered, ruling out a further
return after the power. Otherwise apply the prediction to
J^a(P R(s)). This test leaves a = 0 unrestricted.

**Triple.** Set

    w = 0^(2i) E(1) D(j) D(0) 1^(2m) 0 x.

The length of w is the length of triple(a,i,j,m,x) minus
2a+3. The return is J^(a+1)(Pw). Keep only d(w) = **2a+4**.
The second case of the prediction leads into a covered streak.
On leaving any such streak the two-ones rule of §25 must have
been used, so the new first run has four ones. At level 3
only single needs checking from there (`after_covered`).

Keep the exception of §26. Unless m = 0 and x starts in 1,
add the restrictions i = 1, j ≠ 3 and, when m > 0, j ≠ 1.
In fact the suffix after D(0) must then start in an even
number of zeros followed by a one. For i = 0, Pw is already
covered. For i ≥ 2, w cannot return twice by `strip_blocked`.
At i = 1 the case j = 3 reaches a glider in three returns,
and j = 1 with positive m is a glider already.

`M7/Tests.lean` proves that accessibility outside the glider on
these restricted families is equivalent to the original
termination condition (`tested_iff`). This remains open.
The tests also agreed with direct machine simulation on 2,160
single and 11,934 triple inputs and 529 further single inputs
with positive a selected from long traces. Build with
`cd lean && lake build GlidersBatch`.

## 28. #33 by two kinds of steps

[Lean reduction, open] [`CDScan/Plain/`](../../lean/Decidability/M4N2/CDScan/Plain/).
For #33 keep the words with an even initial run of zeros
followed by a one. Write U for the frontier return of §24
restricted to these words and D(x) = U(1x). These are partial
functions with disjoint domains. U adds one cell and D adds two.
In particular the extra input one in D is part of the word
and does not change the machine.

Use P(x) = 00x, F(0^(2k) 1 x) = 1^(2k+2) 0 x.
Here are all successful steps (`Rules.lean`, `up_iff`, `down_iff`).
Take the rule whose right side is defined, including when both
10x and 1x match the input.

    D(10x) = 11 F(x)
    U(1x)  = D(x)
    D(1x)  = P U(x)
    D(Px)  = F D(x)      if D(x) exists
    U(Px)  = D U(x)
    D(Px)  = P U²(x)     if U²(x) exists

Thus U(P^a x) = D^a U(x). Every output has a frame
W(a,x) = P^a 11x. On any frame v the word F(v) cannot take
a D step. Indeed F(W(a,x)) = 1^(2a+2) 01x, and stripping 2a+2
ones from a D input would have to leave a D input.
Consequently D on Px can leave the initial pair only on the
last step of a D run. Also D on a frame is either of this
form or gives a word starting with P. So any D run of three
or more steps has a pair before its third step.

For every n, D^n(Px) = Py iff U^(2n)(x) = y (`double_iff`).
It follows that termination on all words of **either** iteration
is equivalent to termination of the frontier returns
(`dual_iff`, `termination_iff`). All claims use accessibility,
including the direction from the absence of long runs of D
to the corresponding statement for U.

### Exact two-step test

Write S(n,x) = D U^n(x) and V(n,x) = insert(S(n,x)), where
insert replaces W(b,t) by W(b,110t). In fact insert(v) =
U(F(v)) on frames. A negative count gives no result.

It suffices to take inputs W(a+1,x) and test the following
cases. Each expression giving a result computes U² on that
input. The other cases cannot continue for two steps.

* If x has an even run of zeros before its first one,
  take S(2a+4,x) or V(2a+1,x).
* Otherwise x must be 0 followed by 2k zeros and 10w. Put
  t = D F(0^(2k) 10w). Take S(2a+1,t) or V(2a−2,t).
  Here |t| = |x|+3, still shorter than W(a+1,x).

For the first rule, U(11x) = P U(x). Follow the initial pair
through a+1 down steps. Keeping it throughout uses 2a+2 up
steps, followed by U on a pair. Losing it on the last step
uses 2a up steps, followed by F D and hence insert after the
final U. In the other rule U(110v) = 11 F(v). The first down
step produces P D(F(v)), leaving a down steps on this pair.
These decompositions prove both directions of `test_iff`.

From W(0,x), an up step either produces a pair immediately or
gives 11 F(v), from which any further up step gives a pair.
Thus accessibility of the outputs of the two tests implies
accessibility everywhere (`tested_iff`, `decided_of_tested`).
Proving it remains open. On the 16,384 inputs with 0 ≤ a ≤ 3
and |x| = 12 the tests agreed with direct machine simulation,
including 119 successes in the first case and 135 in the second.
Build with `cd lean && lake build GlidersBatch`.

## 29. M6 by the parity of the train and two inner calls

[Lean reduction, open] [`M6/`](../../lean/Decidability/M4N2/Gliders/M6/).
Continue with R and J of §24. Use the following blocks, including
their final zeros. A train of length r consists of r copies of T.

    T = 10           D(n) = 1^(2n+1) 0
    E(n) = 1^(2n+2) 0
    B(n) = 1^(2n+3) 0                   A = B(0)
    S(a,b,x) = 0^(2a+2) B(b) x

Write G for the words starting in T^r E(n) or T^r B(b) E(n).
Write Fits(n,x) if x belongs to G and, when n is positive, x
starts in E(m) for some m. Write OddPair(x) if J²(x) exists with
an odd number of leading zeros.

`narrow_iff` reduces termination outside the drift guard to
accessibility on the following five families. The parameters are
arbitrary natural numbers and x is any finite word subject to the
tests in the table.

| input | test |
|---|---|
| S(a,b,E(n) 1 x) | Fits(n,1 x) |
| S(a,0,T^(2s+2) E(n) x) | always |
| S(a,0,T^(2s+1) E(n) x) | OddPair(D(n) x) |
| S(a,0,T^(2s) B(b) E(n) x) | OddPair(D(n) x) |
| S(a,0,T^(2s+1) B(b) E(n) x) | OddPair(E(b) E(n) x) |

In rows three and four, x itself must have an odd initial run of
zeros followed by a one (`oddPairD`). The conditional decider is
`decided_of_narrow`.

### Why these words suffice

Every return on S has one of the forms below, with Fits(n,x)
in both cases (`rich`).

    0^k B(b) E(n) x
    0^(k+3) A D(n) x

Induct on the output length. The simultaneous claim is that
when J(0t) has shape 0^j B(d) u with j odd, Fits(d,u) holds.
The last J in R(S) acts on the previous R result, from removing
two initial zeros. With only two zeros the previous result is
0^(2b+2) J(0t). A positive even zero count at this last J gives
0 followed by a shorter R result on another S. An odd count
creates the first form, using the simultaneous claim or the
shape of the previous result. A zero count gives the second
form by J(B(b) E(n) x) = 0^(2b+3) A D(n) x. For the simultaneous
claim, J(0t) either starts with ones or is 0 J(w) with w already
a return. Apply the same cases to J(w). The zero count case now
uses the simultaneous claim on a shorter word.

When k = 0 in the first form, one more return gives S(b,0,D(n) x).
Odd initial zero counts cannot return. This gives
`restricted_iff` and accounts for the runs and trains in the table.

### Exact formulas and the parity tests

All these identities include definedness. Put H(x) = 110 x and
V(x) = J(000 J²(x)). The three formulas in `Split.lean` are

    R(S(a,b,E(n) 1 x)) = J^a(0 J^b(0^(2n+1) V(x)))
    R(S(a,0,T^(2s) 11 x)) = J^a(00 J^(2s+2)(H(x)))
    R(S(a,0,T^(2s+1) 1 x)) = J^a(0 J(0^(4s+3) J²(x)))

For example, the last identity follows by moving the initial 1
of the train past two J calls, then moving s pairs of 01 past
them. Each pair adds four zeros. Direct tape simulation matched
the last two identities on 14,336 inputs with train lengths
0 through 6, suffix 11 followed by nine arbitrary bits, and
a from 0 to 3. It matched the first on 15,360 inputs with
a from 0 to 3, b from 0 to 4, n from 0 to 2 and |x| = 8.

The important family for the parity tests is

    L(a,r,b,n,x) = S(a,0,T^r B(b) E(n) 1 x).

The even train calculation of §24 extends to arbitrary b
(`EvenTrain.lean`). For a even, R(L(a,2s,b,n,x)) has odd
initial zero count. For a = 2h+1 and d = s+h,

    R²(L(2h+1,2s,b,n,x)) = L(b+d+1,d,0,n,T x).

Thus it suffices to handle odd trains in L. Indeed the formula
sets b to zero. A second use then gives L(d+1,d,0,n,y) with
the new d, which is already the guarded drift if d is even.

Finally, when J²(x) has even initial zero count it has shape
0^(2k) B(j) 1 t (`twice_cases`). Hence in the odd train formula
the word under J^a has shape 0 11 B(k+2s) E(j) 1 t. An even
power gives an odd leading zero count. An odd power a = 2h+1,
then one further return, gives L(h,h,k+2s,j,t). On L itself
this reduces a strictly if h is odd, and stops if h is even.
This proves the last row's test and handles the third row
the same way. In the fourth row the even train formula gives
a pair of inner calls on H(D(b) E(n) x). Moving 2b+1 ones past
the pair gives 0^(2b+1) V(D(n) x). The same even count argument
now works with extra pairs of zeros and extra pairs of J calls
(`Aligned.lean`, `Short.lean`).

Build with `cd lean && lake build GlidersBatch`. The axiom
checks use at most `propext` and `Quot.sound`.

## 30. T19 and M7 on finite tapes

The [T19 and M7 notes](../docket4x2/t19m7/README.md) continue §§18
and 24–27. Both machines remain open. Complementing the bits and
permuting the states relates their tables, but changes the blank.
The [common trit interpreter](../docket4x2/t19m7/notes/TriJoint.md)
puts that difference in the carry at the end of a word.

* T19 halting is equivalent to obtaining a numerical answer from
  [a partial arithmetic recursion A](../docket4x2/t19m7/notes/T19Double.md),
  or to reaching zero under [a total map G](../docket4x2/t19m7/notes/T19Gold.md).
  A [prefix test](../docket4x2/t19m7/notes/TriDepth.md) is complete
  if every infinite trit orbit has bounded depth.
* M7 halting is equivalent to reaching an odd integer under
  [a total map B](../docket4x2/t19m7/notes/M7Double.md) related to A
  by reflection in powers of two. A [low-bit test](../docket4x2/t19m7/notes/TriGap.md)
  is complete if every positive even orbit has bounded gaps 2n − B(n).

Build the [proofs](../../lean/Decidability/M4N2/Gliders/T19M7.lean)
with `cd lean && lake --wfail build Decidability.M4N2.Gliders.T19M7`.
The [finite checks](../docket4x2/t19m7/checks/check.sh) and the larger
enumerations described in the notes run separately from Lean.
