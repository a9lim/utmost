# (4, 2): the garbage-eating bouncers left after bouncers2 (2026-12-29)

The bouncers3 lane. Three N holes left by the bouncers2 lane (`4x2-bouncers2.md`), each
missing only `hE` of `machineDecidedBy_of_rank_exempt` (every configuration in an exempt
frontier class halts or enters the closed set):

```
0LB---_1LC0RD_1LD0LD_1RB1LA   M6: B5 with C0 -> 1LD; rule and measure found (bouncers2 §6)
---0LB_1RC1LD_1LA0RB_1RC0LC   M3: B and C alternate, period-5 blocks 10110 (bouncers2 §7)
0LA1LB_1RC0LA_0LA0RD_1RB---   M1's sibling, a second (01) regime (bouncers2 §2)
```

Where they stand: M6 is proved (`Bouncers/B6.lean`, §1.4) and M3 is proved
(`Bouncers/B3.lean`, §2.5), both in `BouncersBatch` and `4x2-bouncers-proved.tsv`. The
sibling is open: it has a measure (§3.3), but its wall-regime bounce is not in Lean (§3.4).
Scratch for the sibling: `.../scratchpad/sib/`.

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean], [open], [dead].
Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/b3/`.

## Collatz watch

None seen. All three are bouncers with a lexicographic measure.

## 1. M6 `0LB---_1LC0RD_1LD0LD_1RB1LA`

`A`: 0 → 0LB, 1 halts. `B`: 0 → 1LC, 1 → 0RD. `C`: 0 → 1LD, 1 → 0LD. `D`: 0 → 1RB,
1 → 1LA. Right frontier exempt. Starting from bouncers2 §6: the zero-count rule `bnc6`, the
inert family `F = 3 :: {(2,1), 3}*`, and the measure `mu`.

### 1.1 A small closed set [ran]

The `101 x 45` closed set of bouncers2 (`bdom.py sides b10100.1.2.f`, 14 levels) would cost
several times B5's 16.5 GB kernel check. Smaller block sides rank as well, all with
`--sweep --exempt 'ABCD:.*[0]'` (`bdom.py sides VARIANT` through `UTMOST_RANK_SIDES`):

| sides | closed set | levels | emitted |
| --- | --- | --- | --- |
| `b10100.1.2.f` | 101 x 45 | 14 | 579 KB |
| `b10100.1.1` | 88 x 32 | 9 | 264 KB |
| `b0010.1.2.f` | 63 x 29 | 16 | 257 KB |
| `b10.1.2.f` | 32 x 14 | 10 | 45 KB |
| `b10.1.2` | 32 x 10 | 8 | 30 KB |
| `b10.1.1` | 28 x 8 | 12 | 27 KB |

(`b1.1.3.f`, B5's, and the learnt sides leave 99 and 50 transitions.) The proof uses `b10.1.2`.
Everything the hand proof needs marked is marked there, by class sets of a few states
(`closure.py`):

- the blank `B:[0]` (`Bf []`);
- the inert family: left classes of `tw Z`, `Z in {(2,1), 3}*`, close in `S = {0, 4, 8}`
  (prepending `0 0 1 0 1` and `0 0 0 1`), and `B` at the frontier on `1 0 1 tw Z` is marked
  for each (so is `C` one step later);
- the run off: `D` on a blank with `0 1 0 R` to its right, `R` the rewritten pieces; right
  classes `T = {0, 1, 3, 5}` closed under prepending a unit's `1 0 1^k 1 0` (through
  `U = {1, 3, 5}` for the `1^k`) and a `V`'s `1 1 1 0`, from the bases `[]` and `[1, 1]` (the
  second for `C` at the frontier, below).

### 1.2 The bounce in cells, aligned with the pieces [hand, ran]

The left sweep reads counts `z` after each closing 1 (as B5): `0` halts, `1` turns (`TB`),
`2` opens a unit `(2, k)`, `3` is a `V` (`A B C D` over `0 0 0 1`, leaving `0 1 1 1`), `>= 4`
and the end of the tape turn (`TC`: `C0 -> 1LD`, `D` reads 0, a wiggle; the cells
`0 0 0 0 -> 1 0 1 0` nearest first). With the rewritten cells of each piece kept in its own
place, the right side of `A` after pieces `ps` (most recent first) is the concatenation of
`1 0 1^k 1 0` for a unit and `1 1 1 0` for a `V` (the frontier unit's last 0 is the blank right
of the frontier). Then the sweep back is simple: **every piece is entered in `B` with a 1
behind it** (the turn leaves `1 0 L`, and each piece leaves its output starting with 1), and

- a unit `1 0 1^k 1 0` is left as `0^(k+1) 1 0 1` (rightwards), touching nothing behind it;
- a `V` `1 1 1 0` is left as `0 1 0 1`, and its two wiggles turn the 1 behind it into 0.

So the new tape is `1 :: fo ps (0 :: L)`, with `fo` folding `ro (U k) l = 0 1 0^(k+1) 1 l`
and `ro V l = 0 1 0 0 l` over the pieces; in counts `ro (U k) (tw T) = tw (1 :: (k+1) :: T)`
and `ro V (tw T) = tw (1 :: bump2 T)`, which is `bnc6`. The turn's `0 :: L` is `tw` of the
turn's output (`(c + 1) :: X` for `TB`, `1 :: (z + 1) :: X` for a count `z + 4`, `[1]` at
the end), up to trailing blanks.

`C` at the frontier on `1 :: tw D` is the same sweep with the terminal `1 1` in place of the
frontier unit (`C0 -> 1LD`, `D1 -> 1LA`): its sweep back leaves `1 0 1 0` there, so the next
`B` visit is on `1 :: tw (1 :: bump1 (bnc6 D))` (`cfchk.py`, 20,000 random `D` against
simulation, 0 mismatches). The general `B` frontier `tw (z :: rest)` with `z >= 1` is one
bounce of the same sweep started in `C` (a count `z + 2`).

### 1.3 The measure, by hand [hand, ran]

Write `nu R = 12 sg R + 32 [R0 = 1] + 4 [R0 = 2] + 32 [R1 = 0]` and define `mu` by recursion
over the inert blocks:

```
mu (3 :: X)      = nu (3 :: X)      if X starts with 1, else 44 + mu X
mu (2 :: 1 :: X) = nu (2 :: 1 :: X) if X starts with 1, else 55 + mu X
mu X             = nu X             otherwise
```

This is bouncers2's `12 sg X - sg P + ...` exactly (equal on every list with `sg <= 14`,
`mu.py`): each inert block weighs 11 a cell, and the block before a 1 is the one the split backs
off. The proof of the fall goes through `T`, the bounce without the frontier's `(2, 1)`
(`bnc6 X = 1 :: T X`):

- **ride:** inert blocks pass, `T (3 :: X) = 3 :: T X` and `T (2 :: 1 :: X) = 2 :: 1 :: T X`
  when `bnc6 X` starts with 1, which it does unless `X` starts with 1;
- **(S1)** for `X` not inert with `bnc6 X = 1 :: W`, `mu W < mu X`: by induction on `X`; the
  inert cases are the induction (`44 + mu W < 44 + mu X`, and when `W` starts with 1,
  `nu (3 :: W) = 48 + 12 sg W <= 16 + mu W`), the rest a few lines each with
  `sg (bnc6 X) <= sg X + 2` (output starting with 1) or `sg (bnc6 X) + 1 <= sg X` (B5's
  `bnc_sg`, unchanged: a `V` adds `2 - 2`), and two bounds, `mu Z <= 12 sg Z + 64` and
  `mu Z <= 12 sg Z + 36` when `Z` does not start with 1;
- at the frontier `X' = strip (2 :: bnc6 X)`, and `mu (strip W) <= mu W`; the two `TB` cases
  at the front (`[1] -> [2]`, `1 :: c -> 2 :: (c + 1)`) by hand.

(S1) checked on all 4,260 cases with `sg <= 14`, the frontier fall on 6,114 (`mu.py`).

### 1.4 Lean [lean]

**M6 is closed.** `lean/Decidability/M4N2/Bouncers/B6.lean` (about 1,190 lines, 30 KB of them
the emitted rank), in `BouncersBatch`, row in `decidability/data/4x2-bouncers-proved.tsv`;
`decided` on `[propext, Quot.sound]`, `code_eq : machine.code = 837024300` by
`decide +kernel`. `lake build Decidability.M4N2.Bouncers.B6` under the heavy-build lock: 6.7 s,
peak RSS 1.8 GB (the `32 x 10` closed set and its 8 levels; B5's `68 x 20` took 16.5 GB). The
proof:

- moves as B5's, with `cl0` now `C0 -> 1LD`; `vee` (the left sweep over a `V`), `tcD`/`tc3`
  (a turn on four zeros or more), `unit`;
- pieces `Pc` (`u k`, `v`), their cells `cpa`, the right side `rs e ps` in front of a terminal
  `e`; the sweep back `pu`, `pv`, `back`, with the terminal's own end `he0` (`B`'s frontier) or
  `he11` (`1 1`, left by `C` at the frontier); counts `oz` and `fo_tw` (the sweep back's cells
  are `tw (oz ps T)` up to trailing blanks);
- `lsA`, the left sweep by recursion on the counts, one case per line of `bnc6`, generic in the
  terminal; `turnE`/`turn0` hand a turn to `back`;
- the run off `esc` (`inT = {0, 1, 3, 5}`, `inU = {1, 3, 5}`, one `decide` each), the bounces
  from the frontier `bf_bounce` (a unit first), `bf_v` (a `V` first), `bf_tc` (a turn first);
- the measure: `nu`, `mu`, the bounds `mu_le64`, `mu_le36`, `mu_one`, `strip_mu`, `bnc_sg`,
  `bnc_one`, `b1_bnc`; `s1` by recursion on the list (the inert blocks are the recursive
  calls); `dec`; the base `bf_base` (`inert`, `inS = {0, 4, 8}`); `bf_main` by strong
  induction on `mu (strip (2 :: Y))`;
- `bf` (any tape: blank marked, else one of the three first pieces then `bf_main`), `af`,
  `cf` (`C` at the frontier: two steps to `B`, or a left sweep before the terminal `1 1`), `df`.

It compiled nearly as written: the aligned pieces make every sweep-back step one of four moves
(`br1`, `dr0`, the wiggle `dr1`, and `drz` over runs), so no case of `lsA` needs its own
sweep-back lemma. Pitfalls met: `Cl (0 :: 0 :: [])` is not `Cl []` (the blank end needs the
turn stated from `D`, `tcD`, where `Dl (0 :: [])` and `Dl []` agree); `obtain ⟨_, rfl⟩` on
`X = W` keeps `X`.


## 2. M3 `---0LB_1RC1LD_1LA0RB_1RC0LC`

### 2.1 The bounce, in zero counts [ran]

`A1 → 0LB` and `A0` halts; `B0 → 1RC`, `B1 → 1LD`; `C0 → 1LA`, `C1 → 0RB`; `D0 → 1RC`,
`D1 → 0LC`. At the right frontier: `B` writes 1 and is `C` at the frontier one cell right;
`D` the same; `A` halts; `C` writes 1 and sweeps left (`A` on the cell before it: on 0 it
halts). So every exempt configuration is, after at most one step, `C` at the frontier on
`1 tw X` (zero counts as for M6: `tw X` is `0^x 1` for each count, nearest first), or a halt.

The rule, from `C` at the frontier on `1 tw X` to the next `C` at the frontier, on `1 tw Y`
two cells right (scratch `m3f.py`, 20,000 random `X`, 0 mismatches):

    f []                     = run off (left, on blanks)
    f [k]                    = 1 :: 0^k ++ [1]
    f (k :: (c+1) :: T)      = 1 :: 0^k ++ 1 :: c :: T
    f [k, 0]                 = halt
    f (k :: 0 :: 0 :: T)     = 1 :: 0^k ++ 1 :: bump1 T
    f (k :: 0 :: 1 :: T)     = 1 :: 0^k ++ 1 :: f T
    f (k :: 0 :: (c+2) :: T) = halt

The piece `[k, 0, 1]` (`0^k 1 1 0 1`) becomes `[1, 0^k, 1]` (`0 1 1^k 0 1`) in as many cells
and the sweep goes on; the first other piece ends it. The processed block `01101` is the piece
`[1, 0, 1]`, a fixed point, so `f ([1,0,1] ++ X) = [1,0,1] ++ f X`, independent of how many
blocks (checked for 0, 1, 2 blocks over every garbage of 7 cells, scratch `m3g.py`).
Non-halting cycles past the blocks: `[0] → [1,1] → [1,0,1,0]`, `[2] → [1,0,0,1] → [1,0,1,2]`,
and `[]` runs off. So the closed set has to hold these families, as M6's held its inert ones.

### 2.2 What the learnt closed set marks, and the dynamics past the blocks [ran]

The exempt rank over the learnt sides: 12 levels over a `39 x 32` closed set, 2.1 s, 149 KB of
Lean. Of the stripped lists (no leading block `[1,0,1]`) with counts up to 4 and length up to
8, `C` at the frontier on `1 tw (blocks ++ Z)` is marked for every number of blocks exactly
when `Z` is pieces `[k, 0, 1]` followed by nothing (the run off), or `[0]`, or `[1, 1]`; and
`[2]` is marked after 2 blocks or more, `[1, 0, 0, 1]` after 1 or more (the left automaton
counts blocks that far). So the `[2]` cycle needs up to three bounces by hand before it is
marked.

Every list up to 8 counts with counts up to 3 halts or is marked (87,381 of them, 77,534 halt);
bounces to the end are at most about twice the cells. In the even form `Z = 0 :: W` two
bounces make one step of

    g ((c+1) :: T) = c :: T          g (0 :: 0 :: T) = bump1 T          g (0 :: 1 :: T) = f T
    g [] : marked ([0])              g [0], g (0 :: (c+2) :: _) : halt

(`0 :: W → [1, 1, ...] → [1,0,1,0, ...]`, strip), and every other stripped list reaches the
even form in one or two bounces (`1 :: _` loses its block at once; `k :: _`, `k ≥ 2`, goes
through `[1, 0^k, 1, ...]`). The cells of `W` fall by one a step, except at
`g (0 :: 1 :: pieces ++ [k])`, where the terminal `[k]` gives three cells back. Repeated pieces
before a terminal cost linearly many bounces (`[0,0,1]^m ++ [3]`: about `8m`; `[3,0,1]^m`:
about `14m`), so a linear measure can exist, but not over a window of the first 2 or 3 counts
(the LP is infeasible): the pieces hide the terminal.

### 2.3 Run-length sides, nothing exempt (main's suggestion) [ran]

`runsides.py` (main's `docket4x2/`) over evtc's closed set, nothing exempt, 25 side pairs each
for M3 and the sibling (`--L`, `--R` over `0=K.P,1=K.P` with K.P in 1.1, 3.2, 4.2, 3.3 and
`1=0.1`): no rank. M3 leaves 52 to 232 class transitions, the sibling 12 to 27 (best: left
`0=4.2,1=1.1` or `0=3.3,1=1.1`, right `0=1.1,1=3.2`). What M3's measure reads (§2.4) is not run
lengths but the piece structure `[k, 0, 1]*` up to the far end, a regular property, so a side
automaton parsing pieces might do better; not tried.

### 2.4 The measure: one block per step, `2 · cells + [tk]` [hand, ran]

Write `f (k :: T) = 1 :: 0^k ++ 1 :: h T` with

    h [] = []           h ((c+1) :: T) = c :: T      h (0 :: 0 :: T) = bump1 T
    h (0 :: 1 :: T) = f T                h [0], h (0 :: (c+2) :: _) : halt

(the even-form `g` of §2.2 is `h`). Two bounces always add exactly one block:
`f (f (k :: T)) = [1,0,1] ++ D_k (h T)` with `D_0 U = 0 :: U`, `D_1 U = f U` and
`D_k U = bump1 (0^(k-2) ++ 1 :: U)` for `k ≥ 2`; and on a stripped `1 :: T` the first bounce
already gives the block, `f (1 :: T) = [1,0,1] ++ h T`. So the step `S` from a stripped list to
the list after the new block is one bounce for head 1 and two otherwise:

    S (1 :: T) = h T          S (k :: T) = D_k (h T)   (k ≠ 1)

Cells (`sg Z = Σ (z + 1)`) never rise at a step: `h` loses at least one cell, except
`h [] = []` and `h (0 :: 1 :: T) = f T` with `T` pieces then one count (`tk T`), where `f`
gives three cells back (`f [k] = 1 :: 0^k ++ [1]`); `D_k` adds what the head lost. A step
with head 1 loses at least two. So the ties are exactly the steps from `k :: T`, `k ≠ 1`, with
`tk (k :: T)`, where `tk` is "pieces `[k, 0, 1]`, then one count, then the end"; after a tie
`tk` is false (`f` of a `tk` list never is `tk`). Hence

    mu Z = 2 · sg Z + [tk Z]

falls at every step outside the base `{[0], [2]} ∪ {pieces then nothing}` (`[0]` and `[2]` are
fixed points of `S`, the non-halting cycles of §2.1; pieces then nothing run off). Stripping
blocks only lowers it (`tk` ignores leading blocks). Checked on every stripped list of length
up to 9 with counts up to 4 (2,118,998 steps) and 100,000 random lists up to 25 counts with
counts up to 8: 0 failures (scratch `m3mu.py`).

The base is marked by the learnt closed set except `[2]` with fewer than two blocks, which two
more steps (four bounces) settle.

### 2.5 Lean [lean]

`lean/Decidability/M4N2/Bouncers/B3.lean` (810 lines), in `BouncersBatch`. The emitted block is
the rank over the closed set learnt from the block sides `b1.1.2` (44 x 35, eight levels,
133 KB; `bdom.py sides b1.1.2`, reproduced byte for byte), not the plain learnt set (39 x 32,
twelve levels): it compiles in 63 s at 8.0 GB against 100 s at 11.6 GB. Under the lock,
`lake build Decidability.M4N2.Bouncers.B3`: 15 jobs, 51 s, peak RSS 8.1 GB, axioms
`[propext, Quot.sound]`, no warnings.

- Cells: `A`'s left moves, `B0`'s zigzag (`zzs`), `D`'s turn, the right sweep's wiggles
  (`unit`, `rsw` over units `1^k 1 0`), then `lsA`, the bounce in counts by cases on the
  second and third counts, recursing through pieces. `cf_step` is one bounce from `C` at the
  frontier on `1 tw X` with `pe X` false.
- Measure: `sg_f`, `sg_h`, `tk_f`, `mu_one` (head 1), `mu_D` (head `k ≠ 1`, outside `[0]`, `[2]`).
  No stripping is needed: both bounds hold for any tail, so `cf_main` is a strong induction on
  `mu Z` for `C` at the frontier on `1 tw (blocks n ++ Z)`, every `n` at once, and a step's new
  block goes into `n` (`blocks_add`, `f3_blocks`).
- Base by class sets, one `decide +kernel` over `Fin 44` (`cls_check`): pieces then nothing
  `{0, 11, 17, 22, 35}` (`inQ` closed under a 0 in front), blocks then `[0]` `{1, 26}`, blocks
  then `[1,0,1,1,0,1,2]` `{41}`. `[2]` behind one block or none takes two and four bounces by
  `cf_some` to two blocks.
- Pitfall seen: `exact` of a `cls_check` projection whose class argument is `_` timed out at
  `whnf` (Lean unfolding `classL (tw (blocks (n + 2) ++ [2]))`); stating the class set for the
  literal tail `blocks n ++ [1,0,1,1,0,1,2]` and rewriting by `blocks_add` fixed it.

## 3. The sibling `0LA1LB_1RC0LA_0LA0RD_1RB---` (M1 with `B1 → 0LA`)

`A`: 0 → 0LA, 1 → 1LB. `B`: 0 → 1RC, 1 → 0LA. `C`: 0 → 0LA, 1 → 0RD. `D`: 0 → 1RB,
1 halts. Left frontier (`--exempt 'ABCD:[0].*'`).

### 3.1 The exempt rank and what it leaves [ran]

The plain exempt rank (no `--sweep`) finds 35 levels in 12 s over a 35 x 13 closed set,
115 KB of Lean; with `--sweep` there is none (36 class transitions left). The left class 0
is the blank half-tape alone. Right classes in tape order: 0 and 1 are the tapes with no
`11`; the others are read off the prefix up to the first `11` (2 = `11 ...`, 3 = `011 ...`,
5 = `0011 ...`, 6 = `1 (001)* 011 ...`, 8 = `0^k 11 ...`, ...). `A` and `C` at the frontier
are marked for every class (`A` walks off; `C0 → 0LA`). `B` is marked for {0, 1, 3, 6, 11},
`D` for {0, 1, 2, 5, 8, 9, 11, 12}. With a `11` present `B` is marked only when the gaps
before it are `2^p 1`. So the hand part is `B:[0] r` for almost every tape with a `11`, and
`D:[0] r` (scratch `sib/cls.py`, `sib/marks.py`).

### 3.2 The bounce: what is simple and what is not [ran]

In gaps (`r = 1 0^(g1) 1 0^(g2) 1 ...`, as for M1):

- **The right sweep** is a transducer. A block `1 0 1^m 0` (`m ≥ 0`) becomes `1^m 0 1 1`: `B`
  reading a 1 is a slip (`B1 → 0LA`, `A1 → 1LB`, `B0 → 1RC`, `C1 → 0RD`, `D0 → 1RB`), which
  rewrites the `0 1` behind it to `1 0` and goes on in `B`. At a block start a 0 turns
  (`C0 → 0LA`) and `11` halts. In gaps, a 2 passes, `a ≥ 3` turns leaving `a - 2`, 0 halts,
  and a 1 opens a run block.
- **The left sweep** keeps and zeroes 1s alternately (`A1 → 1LB`, `B1 → 0LA`, `A` skipping 0s).
  When `B` reads a 0 (`B0 → 1RC`) it starts a new right sweep over what has already been
  swept. The new sweep can reach one cell past the first sweep's turn. These nested sweeps
  are the difficulty: a bounce from `2^2 1 1^5 3` turns at 19, 12, 17, 8, 20, 13, 18, 4, 16, 9,
  14 and -1 (`sib/turns.py`). Steps per bounce grow only linearly, though: 41, 47, 99, 105,
  157, ... for `2^2 1 1^n 3` (`sib/steps.py`).
- **The far side is untouched.** No bounce adds a `11` (17,011 random bounces, `sib/z11.py`).
  When none is lost, everything from the first `11` on comes back unchanged, gap for gap
  (31,772 bounces, `sib/suf.py`).
- **`D` at the frontier** goes in one bounce to `B` at the frontier, to `A` (marked), or
  halts. It never returns to `D` (40,000 random tapes, `sib/dfr.py`).

### 3.3 A measure for `B` at the frontier [hand, ran]

Write the gaps before the first `11` as `V = 2^p h`, with `h` not starting with 2. A bounce
from `B` does one of the following (40,000 random tapes with a wall and garbage beyond it, 0
exceptions, `sib/phase.py`; the first rule is exact, checked also on every `V` up to length 8
over gaps 1 to 4):

- `h` empty (the `11` right after the 2s): it halts.
- `h = a T`, `a ≥ 3` (the gap regime): `2^(p+1) (a-2) T`.
- `h = 1 T`, `p ≥ 1` (the wall regime): `2^(p-1) 1 T'`. In fact `2^(p-1) 1 2 1 H(T)`, and the
  2s factor out exactly: the result for `p` is `2^(p-1)` followed by the result for `p = 1`
  (checked for `p = 2, 3` against `p = 1` on every `T` up to length 5).
- `h = 1 T`, `p = 0`: a terminal outcome. It halts, or `A` ends at the frontier (marked), or a
  `11` is eaten.

So the wall regime is absorbing: its result again has `h` starting with 1, with one 2 fewer,
and at `p = 0` the run ends. The gap regime lowers `Σ h` by 2 each bounce, and by `a` when
`a - 2 = 2` joins the 2s. Hence the lexicographic triple

    (number of 11s,  [h starts with ≥ 3],  if h starts with ≥ 3 then Σ h else p)

falls at every `B` bounce that does not settle. Tapes with no `11` are marked. A lead of
`k` zeros (`B:[0] 0^k 1 ...`) becomes the gap `k` in three steps. This is the "two
regimes" of `4x2-garbage.md`, with the third coordinate it asked for being the phase.

### 3.4 What a Lean proof needs, and where it stands [open]

The gap regime and the halting wall are simple sweeps, like M1's in B1.lean (each `100` →
`011` → `001`, one turn). The wall regime is not: it needs the nested sweeps on an arbitrary
`T`. Only the shape of its result is needed (`2^(p-1) 1 ...`, the far side unchanged,
or terminal), but proving even the shape means following the run.

`H` is self-similar. `H(x T) = (x-1) T` for `x ≥ 2`. `H(1 T)` is a nested copy of the
bounce rule on `T`, with the same gap and wall regimes. A first guess at the whole recursion
(`sib/rule.py`) gets 87,378 of 87,381 cases right. Its nested `p = 0` case, a plain pass
that subtracts 2 from the first gap ≥ 3, fails exactly on `T = 1 1 1 2 2 1 x`, where a third
level of nesting runs the wall rule again.

Two routes look open, and one that does not:

- A recursive bounce function, verified as M3's `f3` was and proved with cell lemmas (slip,
  keep/zero pairs, the nested turn). It is likely a few times B1.lean's size.
- A factorisation lemma (the run on `2^p 1 T` is the run on `2 1 T` behind `p - 1` blocks
  `100`). It reduces the wall regime to `p = 1` but still needs the run on `2 1 T` to exit
  left in `A`.
- Not open: exempting only the gap-regime and halting-wall frontiers and leaving the wall
  regime to the rank. A hand proof from an exempt configuration cannot pass through a
  non-exempt one. The rank says that such a run reaches the closed set or *some* exempt
  configuration, but not which one, so the measure cannot be compared.
