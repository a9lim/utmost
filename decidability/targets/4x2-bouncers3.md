# (4, 2): the garbage-eating bouncers left after bouncers2 (2026-12-29)

The bouncers3 lane. Three N holes left by the bouncers2 lane (`4x2-bouncers2.md`), each
missing only `hE` of `machineDecidedBy_of_rank_exempt` (every configuration in an exempt
frontier class halts or enters the closed set):

```
0LB---_1LC0RD_1LD0LD_1RB1LA   M6: B5 with C0 -> 1LD; rule and measure found (bouncers2 §6)
---0LB_1RC1LD_1LA0RB_1RC0LC   M3: B and C alternate, period-5 blocks 10110 (bouncers2 §7)
0LA1LB_1RC0LA_0LA0RD_1RB---   M1's sibling, a second (01) regime (bouncers2 §2)
```

Marks: [ran] measured, [hand] by inspection or argument, [read], [lean], [open], [dead].
Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/b3/`.

## Collatz watch

None seen so far.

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
