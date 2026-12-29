# (4, 2): the block bouncers T3, T16, T25, T26 (block-bouncers lane, 2026-12-29)

Family 7 of `docs/STATUS.md`, from `4x2-triage.md` ("The block bouncers T3, T16, T25,
T26"). Every non-halting run from random cells becomes one clean bouncer that grows at both
ends, laying down a periodic block. (`4x2-blocks.md` is an earlier, unrelated lane's notes,
on the holes after the walk, trail and extent families; these notes are separate for that
reason.)

```
T3   ---0LB_1RC0LC_1RD1LD_1LA0RB   block 00101
T16  0LB---_1RC0LC_0RD0RA_1LA1RB   block 011101
T25  1LB---_1RC0LB_1LD0RB_1LA0LC   block 01
T26  1LB---_1RC0RB_1LD1LC_1RB0LA   block 0111
```

Marks: [ran], [hand], [read], [lean], [open], [dead].
Probe scripts (simulator, gap model, measure check, T25 maps): `decidability/docket4x2/blocks/`.

## Collatz watch

Nothing yet.

## 1. First look: every pass rewrites the whole body [ran]

All four toggle: a pass in either direction rewrites every block of the body, so the body
has two forms, one left behind by each pass. T26 from the blank tape: after a left pass
`A:[0](0111)^n 01`, after a right pass `(1000)^n 1[0]` (or `1010 (0010)^(n-1) 001[0]`, the
left end alternating). T3 (whose `A0` halts, so its bouncer needs a start):
`C:[0](00101)^n` and `(11110)^n[0]`. T16: `B:[0]0101 (011101)^n` and
`(101110)^n 110[0]`. T25: `A:[0]11 (01)^n` and `(00 (10)^n)[0]`.

T26's passes in the clean body, by hand from the table (`A0 1LB`, `B0 1RC`, `B1 0RB`,
`C0 1LD`, `C1 1LC`, `D0 1RB`, `D1 0LA`):

- right pass: `B` erases 1s going right with the two cells behind it blank; a `0 1` at `y`
  is a zigzag `C C D` that puts a 1 at `y - 2`; a `0 0` is the turn. So it reads tokens `1`
  and `01` and leaves a 1 two cells before each `01`.
- left pass: `C` passes 1s; a `0` at `z` with `z-1 .. z-3 = 1 0 0` is rewritten `1 0 1 1`
  (nearest first) by `C D A B C C`; `0 0` and `0 1 0 1` turn it, `0 1 1` halts.

## 2. Each machine ranks once one transition is exempt [ran]

With both frontiers exempt the learnt sides leave 358 to 1,917 transitions, and block
sides (`bdom.py b0111.1.1`, `b0111.1.2.f`) leave 24,000 to 32,000 on T26. But exempting
*any one* non-halting transition `Q:.*[s].*` gives a rank over the learnt closed set, for
all four machines, in seconds (`decidability/docket4x2/blocks/exsurvey.sh`, 20 s a try; e.g. T25 with `B0` exempt: 2
levels, 0 conflicts; T16 `A0`: 3 levels). So the rank's only obstacle is the bounce
itself, the cycle through every transition; cut it anywhere and the interior is easy.
The choice of exemption is then made for `hE`.

On T26 the natural cut is the turns:

- right turns `B:.*00[0]0.*` (`B` erasing, two blanks behind, `00` ahead): rank, 8 levels,
  10 s, over 121 x 17 learnt sides;
- left turns `C:.*0[0]1.*` and `C:.*101[0]1.*`: rank, 3 levels, 0.3 s, over 127 x 17;
- both: 3 levels, 0.3 s.

An audit of 200,000 random exempt starts (left turns) against the emitted closed set
(`audit.py`, Lean's `Mitm.inN` semantics via `family2/mitm.py`): 6,543 halt, 859 enter the
closed set, none stray. The wall bouncer below is in the learnt set for every length
checked.

## 3. T26: the bounce in gaps, and a measure [hand, ran]

T26 `1LB---_1RC0RB_1LD1LC_1RB0LA`. Notation: `Br l w` is `B` on the first cell of `w`,
`Cl l r` is `C` on the first cell of `l` (both lists nearest first).

**The right pass** in erase mode, `Br (0 :: 0 :: L) w`, reads `w` in tokens:
`1` (erased: `L -> 0 :: L`), `0 1` (a zigzag `B C C D B B`, which leaves a 1 two cells
behind: `L -> 0 :: 1 :: L`), and `0 0`, the turn: `Br (0 :: 0 :: L) (0 :: 0 :: Y)` goes to
`Cl L (1 :: 1 :: 0 :: 1 :: Y)` in eight steps. Blanks count as `0`, so the pass always
turns.

**The left pass** `Cl l R` reads `l`: `1` passes (`C1`); `0 1 0 0` becomes `1 1 0 1` in the
right list (`C D A B C C`); `0 1 1` halts (`A1`); `0 1 0 1` turns into
`Br (0 :: 0 :: 0 :: 1 :: l') R`; `0 0` turns into `Br (0 :: 0 :: 1 :: l') R'` (it needs `R =
1 :: R'`, which always holds inside a left pass). Both turns put the right pass in erase
mode, and the left pass's output is all tokens (`1` and `1101`), so the next right pass
crosses it without turning and reaches the cells the last right turn left: `1101`, then
whatever lay beyond.

**Exempt right turns, junk on the right.** From `Br (0::0::L) (0::0::Y)` one bounce reaches
the next right turn at the first `00` of `Y`'s token parse, so `|Y|` falls by at least 2 a
bounce until `Y` is blank. All that is left is the right frontier: `Cl L [1,1,0,1]` for
every `L`.

**The right-frontier bounce on gaps.** Write `L` (cells from `x - 3`, nearest first) as gaps,
`L = 0^a0 1 0^a1 1 ... 0^ak 1`, then blank. The next right-frontier turn is two cells
further right, and its `L` has gaps `bnc g = 1 :: F 0 g` with (`t26F.py`; against the
machine on every left word to 14 cells, 16,384, no mismatch)

```
F p []                = [p+1]                  -- turn on the blank, left end grows
F p (0 :: g)          = F (p+1) g              -- a 1 passed by C
F p ((a+2) :: g)      = (p+1) :: a :: g        -- turn 0 0
F p [1]               = (p+3) :: [1]           -- a block over the blank end
F p (1 :: 0 :: _)     = halt                   -- 0 1 1
F p (1 :: 1 :: g)     = (p+3) :: g             -- turn 0 1 0 1
F p (1 :: (b+2) :: g) = (p+3) :: F 0 (b :: g)  -- a block 0 1 0 0
```

`F` keeps the cell count (`sum (a+1)`) except at the blank end, where it adds 2 (or 4).
The clean prefix rides: `F 0 (1 :: 3 :: x) = 3 :: F 0 (1 :: x)`, so after the first bounce
`g = 1 :: 3^k ++ r` with `r` not starting with 3, and the next is `1 :: 3^(k+j) ++ Phi r`,
`Phi r = strip3 (F 0 (1 :: r))`. Cases: `Phi (0 :: _)` halts; `Phi (1 :: r') = strip3 r'`;
`Phi ((b+2) :: r') = 1 :: (b-2) :: r'` for `b >= 2`; `Phi (2 :: r') = strip3 (F 1 r')`.

**Cycles.** Over every `r` of up to 6 gaps each at most 5 (`t26phi.py`), the only cycles of
`Phi` are `{[], [1]}`, the clean bouncer (its left end alternates), and the fixed point
`[2]`, a **wall**: `... 1 0 0 1` at the far left, never eaten, with the bouncer growing only
to the right. Every other orbit halts (at most 18 bounces at that size).

**The measure.** With `cells r = sum (a+1)` and `h` the first gap,

    mu r = 2 cells r + 8 [h = 2] + 5 [h = 1] + 2 [h >= 4]

falls at every bounce of `Phi` off the three base points: checked on all 14.5 million
non-halting transitions with up to 8 gaps of at most 7, and 200,000 random lists of up to 30
gaps (`t26muchk.py`), no failure. An LP over head-gap features found its shape
(`t26lp.py`). By hand: `1 :: r'` loses the 2 cells of the 1 (`max(8, 5, 2) < 4 + 5`);
`(b+2) :: r'` with `b >= 2` goes to `1 :: (b-2) :: r'`, 2 cells fewer (`5 < 4 + 2`); `2 ::
r'` goes to `strip3 (F 1 r')`, which has 2 cells fewer unless the pass reaches the blank
end, and an output that reached the end starts with a gap of at least 4 (`-4 + 8 < 8`,
`4 + 2 < 8`).

## 4. T26 closed: `BlocksBatch`, `Decidability.M4N2.Blocks.T26` [lean]

The exemption is `C:.*[0]1.*` (`C` on a 0 with a 1 to its right, the start of every left-pass
token): rank of 4 levels over 109 x 17 learnt sides in 0.4 s, and the marked classes say exactly
"`C`, head 0, right side starting with 1" (checked by `decide`). Kernel check of the emitted part
alone 31 s / 6.2 GB; the whole module 36 s / 6.3 GB peak; axioms `[propext, Quot.sound]`.

The proof, in the order of the module:

- `lpass`: the left pass as a function `tr` on the left list, in continuation form: if every
  outcome `L` of `tr l` reaches the right pass `Br (0 :: 0 :: L) R`, then `Cl l (1 :: R)`. The
  trick that makes it compositional: `tr` records what is left behind `B` *after* the right pass
  has crossed everything the left pass wrote, since crossing `1` prepends `0` and crossing a
  block `1 1 0 1` prepends `0 0 1 0` (the block is unchanged by a bounce; a passed 1 becomes 0).
- `rpass`: the right pass `rp` over arbitrary cells; `rp_len`: it ends at the frontier or at
  least one cell short of where it began. So `qall` is an induction on the cells beyond the last
  turn, ending at `front_any`.
- `tr_tol`: on gaps, `tr (tol (a :: g))` is `Fc 0 a g` (the `F` of section 3), proved by
  structural recursion on `g` with `p` generalized.
- `mu_step`, `mu_fc`, `cells_fc`: the measure, by hand (section 3's argument; `F` adds at most 4
  cells, so the `2 :: r` case closes with room).
- `front_base`: the base points `1 :: 3^k ++ []` and `1 :: 3^k ++ [2]` are marked, via a set of
  7 left classes closed under reading a gap 3 (`inS_f3`, `inS_marked`, by `decide`).

Nothing in it is specific to the learnt closed set except `front_base`'s class set and the
exemption's shape, so the same skeleton should carry T3, T16 and T25 if their bounces have
token passes of the same kind.

## 5. T25: the frontier map is autonomous in the junk [ran, open]

T25 `1LB---_1RC0LB_1LD0RB_1LA0LC`. Single exemptions rank fast (`B:.*[0].*` 2 levels, 0
conflicts, 93 x 15 sides; `C:.*[0].*` 3 levels), so as with T26 everything is in `hE`.

Passes [hand]: the right pass reads `0 1` (B0, C1) and writes `1 0`, keeping `1 0` behind `B`;
a 1 read by `B` rewrites `1 0 1` (two cells back) to `0 1 0` and goes on; `0 0` turns (B0, C0,
D1), leaving `0 1` and `C` one cell left of the turn. The left pass reads `0 1` (C0, D1) and
writes `1 0`; `C` reading 1 turns at once (`1 0 1` to `0 1 0`, `B` three cells right); `0 0 1`
halts; `0 0 0 …` is a long left turn with mini-bounces inside it (a `B0 C0 D1` turn of length one
inside the zigzag, which a naive turn detector mistakes for a right turn).

Right frontier [ran, `t25f.py`]: from the right-turn checkpoint (`C` left of `0 1`, blank beyond)
every left word up to 14 cells (16,384) halts (3,019) or turns next at the frontier two cells
further right (13,365); none turns short. Write the left word as `(0 1)^k ++ J`, `J` not
starting with `0 1`. The map `J ↦ J'` does not depend on `k` (checked for `k = 4, 5` on every `J`
up to 10 cells), so the clean part only grows and the dynamics live in `J` (`t25j.py`,
`t25phi.py`):

- `1 :: x ↦ 0 :: x` (then renormalized, so `1 ↦ []`, `11 ↦ []`, `111 ↦ 1`, `101 ↦ 001`);
- `0 0 1 …` halts; `0 0 0 0 :: x ↦ 0 0 :: x`;
- `0 0 0 1 0 1 :: x ↦ 0 0 0 0 :: x`; the rest of `0 0 0 1 …` is a recursive rewrite like T26's
  block case (`0001 ↦ 00001`, `00011 ↦ 000101`, `0001111 ↦ 0001010101`, `00010001` halts).

Every `J` up to 12 cells ends clean (252) or halts (2,820) within 11 bounces (`t25orb.py`); no
cycle and no wall, unlike T26. What a proof still needs: an exact recursive form of the
`0 0 0 1` case and a measure for it (it can lengthen `J`, so `|J|` alone is not one), and the
right-junk induction (not yet checked for T25, though the right pass's token grammar suggests
the T26 argument carries over).

## 6. T3 and T16 [open]

Not examined past §1 and the exemption survey (T3: `C0` 5 levels, `D1` 4; T16: `A0` 3 levels with
0 conflicts, `B0`, `C0` 4). Both have five- and six-cell blocks, so their pass grammars will be
larger than T26's; the T26 skeleton (left pass as a function in continuation form, right pass
`rp`, induction on the cells past the last right turn, frontier map on blocks with a measure)
is the obvious place to start.

## 7. T25: the left pass in closed form (t25 lane, 2026-12-29) [hand, ran]

T25 `1LB---_1RC0LB_1LD0RB_1LA0LC`. **Exemption: the right turn `B:.*[0]0.*`** (B on a 0 with a 0
or blank to its right): rank of 2 levels, 0 conflicts, 0.33 s. `B[l|0|0 r]` goes in three steps
(B0 C0 D1) to `Q l r := Cl l (0 :: 1 :: r)`, so `hE` is exactly "every right turn settles", as in
T26's `qall`. (Other cuts also rank: `C:.*[1].*` 4 levels, `B:.*[0]1.*` 5, `C:.*[0]01.*` 10.)

**Macro steps** [hand], with `Br l w` = B on the first cell of `w`, `Cl l r` = C on the first cell
of `l`, lists nearest first:

- `Br l (0 :: 1 :: w) <- Br (0 :: 1 :: l) w` (B0 C1: a token `0 1` crossed, `1 0` left behind);
- `Br l (0 :: 0 :: w) <- Q l w` (the right turn), and blank alike;
- `Br (0 :: l) (1 :: w) <- Q l w` (B1 then the turn: a 1 just right of B, which in a right pass
  always has a 0 behind it, is a turn one cell back);
- `Cl (0 :: 1 :: l) r <- Cl l (0 :: 1 :: r)` (C0 D1: the left pass passes a token);
- `Cl (1 :: l) r <- Br (0 :: l) r` (C1: C on a 1 turns right at once);
- `Cl (0 :: 0 :: 1 :: l) r` halts (C0 D0 A1);
- `Cl (0 :: 0 :: 0 :: l) r <- Bl l (1 :: 1 :: 1 :: r)` (C0 D0 A0: three 1s, B on the next cell).

**The left pass is a function `tr` on the left list** (`t25tr.py`): from `Q L Y` the run stays
left of `Y` until B stands on `Y`'s first cell, with `tr L` behind it, whatever `Y` is.

```
tr (1 :: x)               = 0 1 0 :: x
tr (0 :: 1 :: x)          = 0 1 :: tr x
tr (0 :: 0 :: 1 :: _)     = halt
tr (0 :: 0 :: 0 :: 0 :: x) = 0 1 0 1 0 0 :: x          (blank: tr [] = 0 1 0 1)
tr (0 0 0 1 1^m 0 :: x)   = 0 1 0 1 0 0 ++ tr^((m+1)/2) x            (m odd)
                          = 0 1 0 1 0 0 0 ++ drop 2 (tr^(m/2+1) x)   (m even)
```

The last case is a nested bouncer: C0 D0 A0 writes `1 1 1`, B erases the `1^(m+1)` leftwards and
turns on the 0 before them, leaving `0 1 0^m 1 1 1`; the bouncer at the left then eats `0^m` two
cells a bounce (each bounce a left pass `tr` on what lies behind it), and three short turns
eat `1 1 1`. Checked against the machine on every left word up to 19 cells (524,288), no
mismatch. So `J ↦ strip01 (tr J)` is section 5's map, now exact.

## 8. T25: termination of `tr` and the frontier measure [hand, ran]

**Termination.** `ones (tr l) <= ones l + 2` (ones = number of 1s), by induction: the nested case
iterates `tr` `n` times on `x` with `ones (0 0 0 1 1^m 0 x) = 1 + m + ones x`, and every iterate
`tr^i x` with `i < n` has `ones <= ones x + 2i < 1 + m + ones x`. So `tr` is total (or halts), by
strong induction on `ones`, although the nested calls are on lists longer than the input.

**Growth lemma.** With `A l` = cells up to the last 1 plus adjacent `1 1` pairs (in gaps:
`(g0 + 1) + sum_{i>=1} max (g_i + 1, 2)`) and `e l = [strip01 l starts 0 0 0 1]`:

    A (tr l) + e (tr l) <= A l + e l + 4

(`t25mu.py`: all 425,612 non-halting words to 19 cells, no violation). `A` alone grows by 5 on
`(01 | 00010)^* 0001 (11)^*` (the nested bouncer reaching the blank end grows the left end by 3
cells, not 2); `e` pays for it, and by hand every case closes: `1 :: x` and `0000 x` grow `A` by
at most 2, `[]` by 4, `0 1 :: x` inherits, and in the nested cases the iterated lemma gives
`A (tr^n x) <= A x + 4n + e x - e (tr^n x)`, so `m` odd grows `A` by at most 4 and `m` even by
at most 5 with `e (tr l) = 0` (its output stripped starts `0 0 0 0`) and `e l = 1`.

**The frontier measure.** For `J = strip01 L` not blank,

    mu J = 3 A J + bonus J,   bonus: 1.. 6;  0 0 0 1 1.. 5;  0 0 0 1 then 0 or blank 4;  else 0

falls at every bounce: `mu (strip01 (tr J)) < mu J` unless the result is blank (clean). All
319,055 J-words to 19 cells checked; by hand from the growth lemma (the `m` odd case is the
tight one: `13 + 12n + 3 A x` against `14 + 12n + 3 A x`). The closed set holds 98 of the 768
J-words to 10 cells (for every `k`), but the measure needs only `J = []` as its base.

## 9. T25 closed: `Decidability.M4N2.Blocks.T25` in `BlocksBatch` [lean]

`lake build BlocksBatch` (from `lean/`, under the heavy-build lock): T25's module builds in 28 s,
peak RSS 4.8 GB; `decided` depends on `[propext, Quot.sound]`; `code_eq : machine.code =
4124912473` (`4x2-holes.tsv`, row 214). Row added to `decidability/data/4x2-blocks-proved.tsv`.
The exemption is `B:.*[0]0.*` (2 levels, closed set `ofTables 4 2 93 17`); its marks are
exactly `q = B`, `s = 0`, right class in an 11-class set `zero` that no class after a 1 is in,
so an exempt configuration is `B` on a 0 before a 0 or the blank, a right turn.

Layout, following T26's:

- Views `Al Bl Cl Dl` / `Br Cr`, step lemmas by `cases l <;> rfl`; macro steps `cross`, `turn`,
  `turn0`, `bturn`, `pass01`, `halt001`, `c000`, `erase` (B erasing `1^m`), `tail111` (the three
  short turns that eat `1 1 1`, then two crossings), `enter` (`0 0 0 1 1^m` up to the nested
  bouncer's first right turn).
- `TT b n l o`, one indexed inductive for both the pass and its nested iterations (no mutual
  inductive): `TT false 0 l o` is section 7's `tr l = o` (`none` = halts), `TT true n x o` is
  `n` iterations of `tr` from `x`. Constructors `one`, `pass`, `halt`, `four`, `blank` (`l` one of
  `[] [0] [0,0] [0,0,0]`), `odd`/`oddh`/`even`/`evenh` (the nested cases, `Zx z x` for "`z` is
  `0 :: x` or both blank"), `izero`, `istep`, `istop`.
- `lp`: `TT` is sound for the machine, in continuation form (`Q l R` from `Br t R` for the
  output `t`; for iterations, `Q x (0^(2n) ++ W)` from `Q y W`). `out01`: outputs start
  `0 1 0`. `tot`: every `l` has a `TT` derivation, by strong induction on `ones` with the bound
  `ones t <= ones l + 2` carried along.
- `gr`: the growth lemma `F t <= F l + 4`, `F = A + e`, by induction on `TT` (iterations:
  `F y <= F x + 4n`). `dec`: `mu t < mu l` when `A (strip01 l) != 0`, from `gr` on the
  sub-derivations. Every case is a handful of `A` facts (`A_01`, `A_1`, `A_11`, `A_0le`,
  `A_z1`, `A_pre6`, `A_nest`) closed by `omega`.
- `front`: strong induction on `mu`; base `A (strip01 L) = 0` means `L` has the cells of
  `(0 1)^k`, whose left classes lie in `{0, 2, 10, 25, 55}` (closed under reading `0 1`, all
  marked with `C` before `0 1`, by `decide +kernel`). `rp`/`rpass`/`rp_len` and `qall` are
  T26's, with this machine's tokens.

One pitfall: `omega` closing a non-decidable goal (`SameCells ...`) from contradictory
hypotheses goes through `Classical.byContradiction`, so the axioms showed `Classical.choice`
until that case was written as `absurd h (by omega)`.

## 10. T16: which transitions each sweep uses (t25 lane, first look) [ran]

T16 `0LB---_1RC0LC_0RD0RA_1LA1RB` from the blank tape keeps one body, `(101110)^n` read left to
right, at both frontiers (`B:[0]0101 (011101)^n` at the left, `(101110)^n 110[0]` or
`... 10[0]` at the right); a sweep rewrites it on the fly and restores it behind the head, two
steps forward and one back. `sweeps.py` (a step belongs to the sweep heading away from the
frontier the head last extended), 200,000 steps from blank:

- leftward sweeps: `A0 B0 B1 C0 C1 D0`, never `D1`;
- rightward sweeps: `A0 B0 B1 C0 C1 D1`, and `D0` only 132 times, once a pass: the right
  turn, `D` on the blank past the right end (`D:...10[0]`, then `D0 1LA`).

So `D1` marks the rightward sweep and the right turn is a `D0`, but `D0` is also the leftward
sweep's commonest move, so no one-transition exemption is "the turn" here as `B0`-before-0
was for T25. Exemption survey (20 s each): `D:.*0[0]0.*` ranks, 11 levels, 0.57 s; `D:.*[1].*`
ranks, 12 levels, 0.55 s; `D:.*[0]0.*` ranks, 28 levels; `D:.*[0]00.*` and `D:.*1[0]0.*` don't
within 20 s; `A:.*[0].*` (section 2) ranks with 3 levels. A T25-style proof would start `hE`
from `D:.*[1].*` (mid right sweep) or `D:.*0[0]0.*` and needs the two sweep grammars first.

## 11. T16: the bounce in closed form (t16 lane, 2026-12-29) [hand, ran]

T16 `0LB---_1RC0LC_0RD0RA_1LA1RB` (`A0 0LB`, `B0 1RC`, `B1 0LC`, `C0 0RD`, `C1 0RA`, `D0 1LA`,
`D1 1RB`). Checkpoint `Q L Y`: `D` on a 0 with `0 :: L` to its left (nearest first) and `Y` to its
right. Every `D0` in a run has a 0 behind it, so every `D0` is a `Q`; `D0` writes 1 and puts `A` on
the 0 behind.

**Left sweep** [hand]: `A` on a 0 reads its left list in runs. `0 1 [0]` goes to `[0] 1 0` (`A0
B1 C0 D0`, tape unchanged); `1 1 [0]` goes to `1 [0] 1` (`A0 B1 C1 A0 B0 C0 D0`); `0 [0]` is the
left turn (`A0 B0 C0`: `1 0` written, `D` on the next cell). So with `L = P ++ 0 :: L3`, `P` the
longest prefix in `(1^+ 0)*`,

    Q (P ++ 0 :: L3) Y   <-   Dr (0 :: 1 :: L3) (1 :: reverse P ++ Y)

(`Dr l w`: `D` on the first cell of `w`). The swept block is mirrored, i.e. shifted two cells
right, and the run never looks at `Y`.

**Right pass** [hand]: `D` with a 0 behind reads tokens `1 1 -> 1 0`, `1 0 0 -> 1 1 0`,
`1 0 1 0 -> 1 1 1 0` (`D1 B1 C1 A0 B0 C0`, `D1 B0 C0`, `D1 B0 C1 A0 B0 C0`), halts on `1 0 1 1`
(`A1`) and turns on `0` (that is `Q`). So `rp P w` prepends `1^a 0`, `a` in {1, 2, 3}, to `P` per
token. Both checked against the machine on 20,000 random `(L, Y)` (`docket4x2/blocks/t16macro.py`),
no mismatch.

**The left junk goes first** [hand]. After one bounce the right pass's left list is
`tokens ++ 1 :: L3`, and the right pass never touches `L3`. The next sweep crosses every token
(each is a run and a single 0) and the `1`, and turns at the first `0 0` of `1 :: L3`, so the next
`L3` is a suffix of `L3` at least two cells shorter. Once it is blank, every right turn has

    L = (1^(a_m) 0) ... (1^(a_1) 0) 1,   a_i in {1, 2, 3}  (blank beyond),

and the bounce is a map on `(a, Y)`: the right pass reads the runs `1, 1, a_1, ..., a_m` (the last
merged with `Y`'s leading 1s) with single gaps. In runs, `D` at the start of a run `r`: `r` even
turns at its end; `r` odd pairs with the next run, which must be `1` (else halt, `1 0 1 1`); a gap
of 2 or more after an odd run is a `1 0 0` token.

**The clean bouncer** (from the blank tape): `a = (3 1)^k 2`, `(3 1)^k`, `(3 1)^k 3` in turn, `Y`
blank. From every `L` up to 10 cells and `Y` up to 6 (260,000 starts), the macro run halts within
6 bounces or reaches that form; nothing else (no wall, no other cycle). At the frontier (`Y` blank)
the next turn is not always at the frontier: 726 of the 32,767 left words to 14 cells turn short,
at an even run inside the mirrored block.

## 12. T16: a measure at the frontier, and the proof plan [hand, ran]

**The frontier word.** With the left junk gone, the state just after the left turn and the
right pass's first token `1 0 1 0` is `V0 X`: `D` on the first cell of `X` with `0 1 1 1 0 1`
behind it, blank beyond. A bounce is

    X = tok_1 ... tok_k 0 Y'   |->   Phi X = 1 1 1 ++ phi(tok_1) ... phi(tok_k) ++ Y',
    phi(1 1) = 0 1,  phi(1 0 0) = 0 1 1,  phi(1 0 1 0) = 0 1 1 1

(halt if the parse meets `1 0 1 1`; a parse that runs into the blank finishes its token with
blanks). The right junk is part of `X`, and so are the short turns: a short turn is a parse
that stops before the end. With `C = 1 1 1 0 1 0`, `Phi (C ++ R) = C ++ Phi R` (checked on every
`R` to 16 cells), so the dynamics live in `R`, `X` with its leading `C`s stripped. The clean
bouncer is the cycle `[] -> 1 1 1 -> C 1 1 -> C C []`.

**The measure** `mu R = cells R + 3 [R starts with 0]` (`cells` up to the last 1; `mu` of a blank
is 0), by cases on the head of `R`:

- `0 :: Y` goes to `1 1 1 ++ Y`: `cells Y + 3 < cells Y + 4`;
- `1 1 0 0 :: Y` goes to `C ++ Y`, `1 1` and `1 1 0` go to `C` (blank);
- `1 1 1 :: X` goes to `C ++ 1 :: W` where `0 :: 1 :: W` is the image of `1 :: X`'s parse, and
  that image has at most `cells (1 :: X) + 2` cells, so `mu` falls by at least 1;
- `1 0 ...`, `1`, and `1 1 0 1 ...` go to `1 1 1 0 1 1 ...`, which halts at its next bounce.

So `mu` falls at every bounce that doesn't halt within two, unless `R` is blank. Checked on every
word to 18 cells and 300,000 random words to 60 cells (`t16mu.py`), no failure. Orbits are short:
the longest at `n` cells is about `n / 2` bounces, a gap of zeros eaten two cells a bounce.

**The reduction.** `D:.*0[0].*` (`D` on a 0 with a 0 or blank behind it, every `D0` of a run)
ranks with 4 levels in 0.22 s over a closed set of 13 x 59 classes. It is exactly the set of `Q`
configurations, so `hE` is `forall L Y, Q L Y`.

**Proof plan** (no nested-bouncer relation is needed, unlike T25):

1. `Q L Y <- Aq L (1 :: Y)` (`D0`), and the sweep `Aq L (1 :: r) <- Rr L4 (1 :: mirr cs r)` for
   `(cs, L4) = sp L` (the run parse), `Rr L3 w = Dr (0 :: 1 :: L3) w`.
2. `Rr L3 w <- Rr L4 w'` with `|L4| < |L3|` while `L3` is not empty (the right pass's tokens,
   then the sweep over them and into `1 :: L3`): induction on `|L3|`.
3. `Rr [] w` reaches `V 0 X` after one bounce (or halts).
4. `V k R` (`k` clean blocks already parsed): `V k R <- V k (Phi R)`, `V k (C ++ R) <- V (k+1) R`,
   strong induction on `mu R` for all `k`; base `V k blank` in the closed set by `decide`.

## 13. T16 closed [lean]

`lean/Decidability/M4N2/Blocks/T16.lean`, in `BlocksBatch`: `decided` for code 842,266,680,
axioms `[propext, Quot.sound]`, 15 s and 3.0 GB to check. The plan of section 12 went through as
written; the Lean names:

- `q_of`, `ruleA`/`ruleA0`, `ruleB`, `turnL`/`turnL0`, `pushB`, `block`: the steps of the left
  sweep; `blk`, `mirr`, `sweepB` (over blocks), `sp`, `sweep` (over any left list), `sp_lt`.
- `t11`, `t100`, `t1010`, `t1011` and the blank-end `t1`, `t10`, `t101`: the right pass's
  tokens; `pr`, `upr` (the pass in continuation form), `pr_acc`, `pr_some`.
- `rr_step`, `rr_all`: the left junk, by induction on its length; `rr_nil`, `d101`: the first
  bounce once it is gone.
- `cm`, `V`, `vC`, `front_turn`, `vb`, `vhalt`: the frontier word and the clean blocks riding;
  `cells`, `mu`, `cells_mirr` (an image has at most two cells more), `mirr_head`,
  `mirr_head10`; `vall`: strong induction on `mu`, for every number of clean blocks at once.
- `vbase`: the blank frontier's left class is 10 after any number of clean blocks
  (`classL_cm`, `fC 10 = 10` by `decide`), and `(10, D, 0, blank)` is in the closed set.
- `exempt_reaches`: the exempt classes are `D`, `0`, and the 8 left classes of half-tapes that
  start with a 0 or are blank; a blank left list is `Q []` by `g_same`.

No nested-bouncer relation was needed: the sweep is a function of the left list, so a plain
structural recursion (`sweep`) carries it.

## 14. T3: both passes in closed form (t16 lane, 2026-12-29) [hand, ran]

T3 `---0LB_1RC0LC_1RD1LD_1LA0RB`: `A0` halts, `A1 0LB`, `B0 1RC`, `B1 0LC`, `C0 1RD`, `C1 1LD`,
`D0 1LA`, `D1 0RB`.

**Exemption: the left turn `A:.*0[1].*`** (`A` on a 1 with a 0 or the blank to its left) ranks,
29 levels, 1.6 s. (Also `A:.*[1].*` 6 levels, `B:.*[0]0.*` 4; `B:.*[0]00.*`, the right turn, does
not, 58 levels in 20 s.) `A[0 [1] r]` goes in three steps (`A1 B0 C0`) to `Z l r`: `D` on the
first cell of `r` with `1 1` behind it and `l` beyond.

**Left pass** [hand], `Al1 l r` = `A` on a 1, lists nearest first:

- `Al1 (0 :: l) r <- Z l r` (the turn; `Al1 [] r <- Z [] r`);
- `Al1 (1 :: 0 :: l) r <- Al1 l (1 :: 0 :: r)` (`A1 B1 C0 D0`);
- `Al1 (1 :: 1 :: 1 :: l) r <- Al1 l (1 :: 0 :: 0 :: r)` (`A1 B1 C1 D1 B1 C0 D0`);
- `Al1 (1 :: 1 :: 0 :: 1 :: l) r <- Al1 l (1 :: 1 :: 0 :: 0 :: r)` (`A1 B1 C1 D0`);
- `Al1 (1 :: 1 :: 0 :: 0 :: _) r`, `Al1 [1, 1, 0] r`, `Al1 [1, 1] r` halt.

On a left list of runs of 1s separated by single 0s this is a counter mod 3: with `c` the 1s left
in the current run, each 3 emits `1 0 0`; then `c = 0` turns, `c = 1` emits `1 0` and moves to
the next run, `c = 2` emits `1 1 0 0` and takes one 1 of the next run (halting if it is empty).

**Right pass** [hand], `P l w` = `B` on the first cell of `w` with `0 1 1` behind it:

- `Z l (1 :: w) <- P l w` (`D1`), `Z l (0 :: w) <- Al1 (1 :: l) (1 :: w)` (`D0`, `A` on the 1);
- `P l (0 :: 0 :: 1 :: w) <- P (0 :: 1 :: 1 :: l) w` (`B0 C0 D1`);
- `P l (0 :: 1 :: w) <- P (1 :: 1 :: l) w` (`B0 C1 D1 B1 C0 D0`, then the turn `A1 B0 C0` and
  `D1`: the zigzag passes through an exempt configuration, which is harmless since the proof
  chains through it);
- `P l (1 :: w) <- Al1 (1 :: 1 :: l) (1 :: w)` (a wall: `B1 C0 D0`);
- `P l (0 :: 0 :: 0 :: w) <- Al1 (1 :: 1 :: l) (1 :: 0 :: 1 :: w)`, and so for `[]`, `[0]`, `[0, 0]`
  (the turn: `B0 C0 D0 A1 B1 C0 D0`).

So the right pass reads the gaps between the 1s of `w`: gaps 1 and 2 are tokens, a gap of 0 (two
adjacent 1s) is a wall it turns at, and a gap of 3 or more is the turn, which leaves `1 0 1` in
place of `0 0 0`. Behind it are runs of `2 + 2 n` 1s, `n` the gap-1 tokens since the last gap-2
one, separated by single 0s. The left pass then reads those runs back with the mod-3 counter; its
outputs `1 0`, `1 0 0`, `1 1 0 0` are gaps 1, 2 and a wall for the next right pass. A wall stops the
next pass once and is gone after it. Model checked against the machine on 3,000 random starts
(`t3macro.py`); `t3absorb.py` prints tapes at each left turn.

**Orbits** [ran]. The clean bouncer is `1 1 D (1 0 1 0 0)^k 1 0 1` (gaps `(1 2)^k 1`), one block
a bounce. Every configuration to 14 cells halts or becomes it, and the most bounces it takes grows
about linearly: 10, 18, 11, 17, 18, 19, 21, 24, 23, 29, 28, 34, 33 for 2 to 14 cells. The slow
ones have two phases: a run of 1s on the right is eaten one 1 every two bounces while the clean
region grows on the left. After that, walls and early left turns appear, and the machine halts
several bounces later. Nothing Collatz-like: the counter is mod 3 over runs whose length the
previous pass fixed, and no orbit grows without bound except the clean one.

## 15. T3: the bounce on runs and gaps, and what is open [hand, ran, open]

**The better reduction.** `A:.*[1].*` ranks with 6 levels in 0.06 s over 14 x 18 classes, and
every left class is exempt on `A1`, so `hE` is exactly `forall l r, Al1 l r` (`G 0 <l, 1, r>`).
Since the left pass from any `A` on a 1 ends at a left turn or halts (structural recursion on
`l`), this is the left-turn statement `forall l w, Z l w` and nothing more. The emitted part is
17.7 KB and checks in 4 s and 1.3 GB (`A:.*0[1].*` is 61 KB, 29 levels).

**Junk.** The left pass never crosses a `0 0` in its left list (at `0 0`, remainder 0 or 1 turns,
2 halts), and the right pass never crosses a gap of 3 or more: it turns there and leaves
`1 0 1` for `0 0 0`, so a gap `z` becomes gaps `1, z - 3`. So cells beyond the first `0 0` on the
left and the first long gap on the right are touched only at the frontier, a few cells a bounce,
as in T16. A turn at remainder 0 or 1 at a `0 0` on the left breaks it (one or both 0s become 1s),
which is how the left junk gets eaten.

**The interior bounce** [ran]: state `(rho, gam)` at a left turn `Z`. `rho` is the left runs of
1s, nearest first, separated by single 0s, blank beyond. `gam` is the gaps of the right word
`1 0^g1 1 0^g2 1 ...`, each 0, 1 or 2, blank beyond. One bounce:

1. The right pass reads `gam` up to its first 0 (a wall) or its end:
   `tau = 1^n0 2 1^n1 2 ... 2 1^nm`.
2. It leaves runs `R0 = rho_1 + 2 + 2 n0` (the `1 1` behind `D` joins the first left run) and
   `Rj = 2 + 2 nj`. The left list is then `Rm, ..., R0, rho_2, ...`.
3. The left pass starts with `c = Rm`. Each run gives `2^(c div 3)` and:
   - `c mod 3 = 0` turns at the 0 left of the run; the runs beyond are the new `rho`;
   - `1` puts a gap 1 in front, and `c` becomes the next run;
   - `2` puts gaps `0 2` in front (a wall), and `c` becomes the next run minus 1, halting if
     there is no next run.

   At the end of the list a remainder 1 turns at the blank, giving `rho = []`.
4. The new `gam` is the runs' gaps, left to right. After them come `[1]` if the right pass reached
   the end, or `gam` past the wall if it stopped there. The wall is gone: the left pass's last
   gap takes its place.

`t3rg.py` checks this against the macro model on 20,000 random interior states. With blank sides
(`rho = []`, `gam` over 1, 2) exactly one word of each odd length becomes clean, `(1 2)^k 1`
(the clean bouncer: runs of 4, `c = 4` gives `1 2`). All the others halt, the slowest in
`2n + 7` bounces (`t3interior.py`, every word to 14 gaps; slowest `111 2^j 1122`).

**Open: a measure for the interior.** The orbits are linear, but no single statistic falls every
bounce. Left runs are eaten one per bounce while the right pass is stopped by a wall the previous
left pass made, and the right word grows by `2` a bounce meanwhile (`t3gaps.py 1 11111111 30`;
`111222221122` in `t3interior.py`). A measure probably needs the walls and the left runs
lexicographically before the gap word, with the clean prefix riding as T16's `C` blocks did. The
Lean side, once there is one, is T16's shape:

- step lemmas and views;
- the left pass as structural recursion on the left list (rules of section 14);
- the right pass in continuation form over gaps;
- the run/gap abstraction as a relation;
- the junk inductions;
- the interior measure, with the clean bouncer's classes closed by `decide`.

## 16. T3: the bounce as one pass on a virtual word (t3 lane, 2026-12-29) [hand, ran]

Scripts: `decidability/docket4x2/blocks/t3/` (`rg.py` is §15's `(rho, gam)` map on its own,
`vmodel.py` the one-pass form below, `cps.py`/`sweeps.py`/`tab.py` orbit displays).

**The virtual word.** Write the left runs back in gap form: a run `2 + 2n` (and the first run
`rho_1` together with the `1 1` behind `D`, i.e. `rho_1 + 2`) is the segment `2 1^n`, the
right pass's own reading. Then a left turn is one word `V` over `{0, 1, 2}` (0 = wall) with a
head index `h`: `V[:h]` is the left part (no walls, starts with `2`), `V[h:]` is `gam`. The
right pass changes nothing in `V`; it only moves the head to the first wall at or after `h`.
The whole bounce is then one right-to-left pass (`vmodel.vbounce`, checked against §15's map
on 20,000 random states with even runs, no mismatch):

- take the first wall `w >= h` (or the end); delete it (no wall: append `1`, the right frontier);
- parse `V[:w]` into segments `2 1^n` and process them right to left with a carry (0 at the
  start): `c = 2 + 2n - carry`, `(q, s) = divmod(c, 3)`;
  - `s = 1`: write `1 2^q`, carry 0; on the leftmost segment, write a fresh `2` in front
    (the left frontier grows);
  - `s = 2`: write `0 2^(q+1)` (a wall), carry 1; on the leftmost segment, **halt**;
  - `s = 0`: the turn. Write `2^q`; the segment to its left gains one `1` (the separator
    becomes part of the `1 1` behind `D`); the head goes there. On the leftmost segment the
    left neighbour is the blank, which becomes a `2`.

As an automaton on `n mod 3`: in carry 0, `n = 1` (the clean block `2 1`) keeps carry 0,
`n = 0` (a lone `2`) switches to carry 1, `n = 2` turns; in carry 1, `n = 2` keeps carry 1,
`n = 0` switches back, `n = 1` turns. So a carry-0 pass crosses clean blocks; a carry-1 pass
turns at the first clean block and damages its left neighbour to `2 1 1`. The left end halts on
(carry 0, `n = 0`) and (carry 1, `n = 2`), grows on (0, 1) and (1, 0), turns on the others.

**The clean suffix is inert.** With `V = (2 1)^a X (2 1)^b`, the number of bounces to halt does
not depend on `b` (`tab.py`, `X` in `2, 22, 211`, `a, b <= 6`). For a lone `2`
(`X = 2`) it is `a / 2` for even `a` (the damage eats two prefix blocks a bounce) and
`(a + 11) / 2` for odd `a` (the damage reaches the left end in carry 0, which leaves junk that
the left-frontier bounces rebuild into `(2 1)^2 2 ...`, a lone `2` at even distance).

**The macro-cycle** (`cps.py`): (i) a sweep, the right pass reaching the right end; the left
pass turns early and leaves most of `V` as left runs; (ii) the rho phase, the particle
`1 | 2 0` moving left through lone `2`s one letter a bounce (§15's "left runs eaten one per
bounce"); (iii) the left-frontier phase, `h = 1`, walls eaten near the head while the prefix
grows. Halts come from the left end, after damage reaches it.

**No linear measure in local features** [ran, dead]. LPs over sampled pairs (consecutive
left turns from 300 random states, 1,512-1,744 pairs; scratch `lexlp*.py`, `vlp*.py`) with
non-negative weights on counts and free weights on one-hots: letter, bigram and trigram counts
of `V`, split at the head and at the first wall, of `V` minus its clean suffix, and of the middle
between the clean prefix and suffix, with the prefix length, its parity, and the head's
neighbours. Every version lowers 90-241 pairs at stage 0 and nothing at stage 1. The dual
certificate of the stuck LP is a pumping combination in feature space: three kinds of step
whose contexts close a cycle while counts rise, e.g. `(2 1) 0 (2 1)^3 -> (2 1) 2 (2 1)^3`
(left-frontier: a wall becomes a lone 2), `(2 1) 2 (2 1) -> 2 2 0 (2 1)^2` (a sweep destroys
the prefix block) and `2 | 2 0 2 1 2 2 2 2 -> 2 1 0 2 2 1 2 2 2 2` (the prefix comes back). So
any measure has to see something global, e.g. the distance of a defect from the left end
with its parity, not just counts.

## 17. T3: every interior orbit settles (t3 lane, 2026-12-29) [hand, ran]

The proof below came out of a consult with Gemini (neon), given §16's model; the checks are
ours. Scripts: `decidability/docket4x2/blocks/t3/` (`res.py`, `runmodel.py`, `chkneon.py`).

**The head does not matter.** `V[:h]` never contains a wall, so "the first wall at or after
`h`" is the first wall of `V`. The bounce is a rewrite of the maximal wall-free prefix: for
`V = X 0 R` it is `F(X) R`, and for wall-free `V` it is `F(V) 1`, where `F` is §16's carry pass
(or a halt). `R` is not read. `chkneon.py` confirms the classification below does not depend on
`h` at all.

**The run model**, the form for Lean (`runmodel.py`; equal to §15's map on 23,459 random
non-halting states, odd runs included). A left turn is `(L, R)`: `L` the left runs nearest
first, the head run carrying the `1 1` behind `D` (`rho_1 + 2`), `R` the gaps as `w o t`
(0, 1, 2).

- right pass `rp`: `o` adds 2 to the head run, `t` pushes a run 2, `w` (or the end) stops;
- left pass `lp c L acc`, from carry 0 and `acc` = the gaps past the wall (`[o]` if there was
  none): a run `r` gives `v = r - c`, `(q, s) = divmod(v, 3)`; `s = 0` stops with
  `(bump L, t^q ++ acc)`, `s = 1` continues with carry 0 and `o t^q ++ acc`, `s = 2` with carry 1
  and `w t^(q+1) ++ acc`; at the end of `L`, carry 0 gives `([2], acc)` and carry 1 halts.
  `bump [] = [2]`, `bump (r :: L) = (r + 2) :: L`.

Every run the passes make is even, so odd runs come only from the start, and a pass that
reaches one consumes it. §16's `V` is the even-run case (run `2 + 2n` is the segment `2 1^n`).

**Theorem** [ran]. A state reaches the clean bouncer exactly when `V` is in `21 (21 | 01)*`;
every other state halts, and its orbit reaches the right frontier at most 5 times (tight:
`211 (21)^b`). Checked on all 261,625 states `(V, h)` with `|V| <= 11` and 20,000 random ones
to length 80 (`chkneon.py`), and in the run model with odd runs on 1.16 M small states and 40,000
random ones (`runmodel.py`): no exceptions.

**The proof**, in tokens `.` = `2 1`, `T` = `2`, `D` = `2 1 1`, `|` a wall, `S` an arbitrary
tail that is never read. Every statement is for all `S`.

1. *Shape of a pass* (Lemma 0). The output of a pass has no `1 1`, ends in `2`, and each wall in
   it is followed by a `2`. In tokens a pass is: `.` in carry 0 stays `.`; `T` flips the carry,
   emitting a wall when it starts in carry 0; `.` in carry 1 is a turn, which bumps its left
   neighbour (`.` becomes `D`, `T` becomes `.`). So a pass turns at the first `.` (from the right)
   whose right-hand `T`-run is odd, and at the left end it halts if the leftmost `T`-run is odd.
   If a pass turns at `j > 0` and emits a wall, the stretch from the new head to that wall is a
   `{., T}` word whose first `T`-run is odd and the others even; so the next pass enters the old
   prefix in carry 1, and the turn point moves strictly left until a halt or the left end.
2. *Damage eats the clean prefix* (H1, H2, H4): `.^k D T | S` becomes `.^(k-2) D T | T T | T S`
   in one bounce and halts at `k <= 1`; `.^c T .^b | S` (`c >= 2`) and `.^k | T T | S` (`k >= 2`)
   reduce to it.
3. *One wall at the left end* (Theorems 1 to 3, with H3, H3' and a sweep lemma, each a strong
   induction on the prefix left of the damage). For `B` in `{., T}+`, `B | S` either halts
   without reading `S` or becomes `P S` with `P` in `{., T}+`, starting with `.` and ending in
   `T`. The escaping `B` are the regular set `.+ | ..+TT.* | .T.* | .TT.* | .T.*TT.* | TT.* |
   TT.*TT.* | T+.T.* | T.T.*TT.* | T.T*.T.*` (checked against the model on all 32,766 words of
   1 to 14 tokens, images included).
4. *One wall anywhere* (Theorem 4): for wall-free `X`, `X | S` halts without reading `S`, or
   becomes `X* S` with `X*` wall-free: by 1 the turn point descends to the left end, where every
   block is in `{., T}+`, and 3 removes the walls one at a time.
5. *All walls, then the frontier* (Theorem 5): 4 removes the walls of `V` one by one; on a
   wall-free word the frontier bounce `P -> F(P) 1` either makes it clean (`P = .^m`) or, by the
   escape shapes of 3, halts within five frontier hits.

**Why no measure turned up.** The recursion in 4 is not on length: resolving one wall calls
resolutions of prefixes up to 5 letters longer than the original, and the result can be 6
longer (`res.py`, all `X` to 18 letters). No `n`-gram weighted length (`n <= 3`) is even
non-increasing on the wall-consuming bounces (LP infeasible on 1,359 pairs). One order does fall
at every such bounce: compare words from the right, with the wall as the largest letter; the
consumed wall becomes the `2` that ends the pass's output and everything to its right is
untouched. But it is well-founded only with a bound on the length, which is the content of 4.

**The junk** (§15) needs no measure on the interior either. Fix the junk `J`; let `P_J (L, R)`
say the configuration with interior `(L, R)` and junk `J` settles. A bounce that touches the
junk is a frontier bounce of the interior, and there the junk shrinks, so by induction on the
junk `P_J` holds outright at every state whose next bounce is a frontier one; at the other states
the machine does exactly what the interior map says. So `P_J` is closed backward under the
interior map, holds at its halts and at the clean states, and the theorem above, stated for
any such predicate, gives `P_J` everywhere.

**Lean plan.** Two modules: the run model with the theorem above for an abstract predicate
(proof by the five steps, each a structural induction on nearest-first lists), and the machine
side in T16's shape (§14's pass rules as view lemmas, the abstraction to `(L, R)`, the junk
induction), joined in `hE`.

## 18. T3: the machine side (t3 machine lane, 2026-12-29) [lean]

`lean/Decidability/M4N2/Blocks/T3.lean` in `BlocksBatch` (the module checks in about 4 s), with a
row in `decidability/data/4x2-blocks-proved.tsv`. It uses `T3Model.settles` as a black box, so
`#print axioms T3.decided` is `[propext, sorryAx, Quot.sound]` until `settles` is proved, and
`[propext, Quot.sound]` after (no `Classical.choice`: an `omega` on a goal with `∧` of
implications, and well-founded recursion in place of structural, each brought it in and were
rewritten).

- **Rank.** `utmost rank ... --exempt 'A:.*[1].*' --lean machine` emits 17.7 KB, found in 0.06 s
  (6 levels, dimensions `[1,2,1,2,1,3]`); `machineExempt_spec` says the exempt classes are
  exactly `A` on a 1.
- **Section 14 holds on the machine.** Every rule is a chain of step lemmas: `turn`, `lp1`,
  `lp3`, `lp2`, `lp2h` (left pass), `rw0`, `rw1`, `rw2`, `rw3` (right pass). Nothing in sections
  14 and 15 needed changing.
- **Encoding.** `Zc L R Xl Xr = Dr (cL L (0 :: Xl)) (wpre R (1 :: 0 :: 0 :: 0 :: Xr))`: left of
  `D` the runs, each followed by one 0, then a second 0 and the left junk; `D` on the first 1 of
  the gap blocks (`1`, `1 0`, `1 0 0`), then the last 1, a gap of at least 3 and the right junk.
  The head run counts the `1 1` behind `D`, as in `T3Model`. The junk measure is
  `cells Xl + cells Xr` (cells up to the last 1, so blank junk counts 0).
- **The passes are the model's.** `rpm`: the right pass on `Zc` is `rp` and hands the left pass
  `acc0`'s gaps (past the wall, or `[o]` and the junk past `0 0 0` at the frontier). `lpm`: the
  left pass is `lpX`, which is `lp` with the turn's left list in place of the runs; `lpX_some`
  says they agree except where the pass reaches the left junk (turn at the last run, or past it),
  and there the runs are `[2]` and the left list is the junk with one 0 or none in front.
- **One bounce** (`zbounce`): a left turn's bounce goes to `next`'s left turn with the same junk,
  unless a pass reaches junk that is not blank; then the left turn it reaches, read again
  (`pL`, `pR`: any left list and right word parse into runs or gaps and junk), has junk with
  strictly fewer cells. `L ≠ []` matters: the right pass's `bump []` would read the left junk,
  so `P L R := Pos L → L ≠ [] → Zc L R Xl Xr` (and `lp` never returns `[]`, `lp_ne`).
- **Clean bouncer.** With blank junk, `D` on the first 1 of `(1 0 1 0 0)^k 1 0 1` with `1 1`
  behind is in the closed set for every `k`: the right class is the fixed point 2 of reading
  `1 0 1 0 0` from the far end, the left class of `1 1` is 3 (`clean_base`). With junk that is
  not blank, the clean bounce reaches both ends, so the induction covers it (`tL_clean`,
  `tR_clean`).
- **Joined** (`zc_all`): strong induction on the junk's cells; for fixed junk `settles` gives
  every `(L, R)`. Then `main_Z` (every `D` on a 1 with `1 1` behind), `z0` (`D` on a 0 or blank:
  `D0` starts a left pass whose output starts with a 1), and `a_all` (every `A` on a 1, by the
  left pass from any left list).
- **What it takes from `T3Model`:** `Gp`, `bump`, `rp`, `lp`, `acc0`, `next` (unfolded:
  `next L R = lp 0 (rp L R).1 (acc0 (rp L R).2)`), `cleanR` (its two equations), `Pos`,
  `pos_rp`, `pos_lp`, `pos_next`, and `settles` with its current statement.

## 19. T3 closed: `T3Model.settles` (t3 lane, 2026-12-29) [lean]

`lean/Decidability/M4N2/Blocks/T3Model.lean` proves `settles` with the statement §18 uses, with
no `sorry` (the module checks in about 1.5 s). `lake build BlocksBatch` builds (21 jobs), and
`#print axioms T3.decided` is `[propext, Quot.sound]`. `code_eq` is 69905791, row 86 of
`4x2-holes.tsv`, and the T3 row of `4x2-blocks-proved.tsv` stands.

The formal proof follows §17 with five changes.

1. **The predicate carries the head irrelevance.** `E P L R := ∀ L0 R0, rp L0 R0 = rp L R →
   P L0 R0`. A bounce depends only on `rp L R`, so `E` is invariant under the right pass for free
   (`e_t`, `e_o`, `e_rp`). Every lemma is stated at a wall, `E P L (w :: S)`, or just past one,
   `E' P L S` (the left pass from carry 0 over `L` with tail `S`), for all `S`; `e_w` and `e_nil`
   connect the two.
2. **No `T`-start words.** §17's Theorem 3 covers `B | S` for every `B`, but the proof only needs
   `B` whose far end is `.`:
   - every escape image of T1/T2 has a `.` at its far end (`EscD`, four families);
   - the merge only meets such words;
   - the frontier's turn at the last run is a descent with `Y = [2]`.
   So Theorem 3 and its sweep are never used for `T`-start words.
3. **Dot-ended words**, in tokens (`List Bool`): H1 to H4, H3', T1, T2, `t12`, and `wf`.
   - `t12` gives `E' P (enc (u ++ [true])) Tail` from `E` at every `EscD` image.
   - `wf` is the frontier for dot-ended words, within five hits.
4. **General even runs.** `glob : ∀ R L, EvenPos L → E P L R`, by structural induction on `R`.
   - A bounce from `L (w :: S)` never reads `S`, and the lemmas below handle everything the passes
     do left of that wall until it is consumed. So the outer measure is the suffix past the first
     wall.
   - The pieces:
     - `gd`, the good gap streams (a regular set);
     - `Inv0`: a carry-0 stretch parses as items, a `.` and `T`s;
     - the merge `ml`: a dot-ended word before a good stream, structural on the stream, with
       `t12` at each wall;
     - the descent `dl`: both carries, any good stream, any `Inv0` stretch, by strong induction on
       the runs left of the turn;
     - the first pass `p1`, structural on the runs, with turn and end escapes as hypotheses;
     - `wallstep` and `front`.
5. **Odd runs by a proxy.** Replace the runs from the first odd one on by one stand-in run `2`.
   The proxy is even, and the real state bounces as the proxy does until a pass reaches the
   stand-in.
   - There the real pass consumes the odd run (`lp_suffix`: the result is
     `bump (drop (j + 1) L)`), so `oddc` falls.
   - The claim at a proxy, `Qp k Lp R := EvenPos Lp → ∀ Lr, Rel k Lp Lr → P Lr R`, is closed
     under bounces (`sim`).
   - It holds at halts and on the clean bouncer, whose bounce reaches the stand-in (`rp_cleanR`,
     `lp_dots`).
   - So `glob` for `Qp` and induction on `oddc` give `settles`.

**Lean notes.**
- `apply` on a lemma whose `P` no argument fixes unfolds `E` and unifies `?P := E P`;
  `refine` with the lists given explicitly works.
- `omega` on a goal `2 ≤ r ∧ r % 2 = 0` brought `Classical.choice` into `T3.decided`; two
  `omega`s, one for each conjunct, don't.
- `split_ifs` on `lp`'s nested `if`s left goals that `by_cases` with `if_pos`/`if_neg` handles
  cleanly.

**Tool feedback** for `4x2-termination.md`. Graphs: `decidability/docket4x2/blocks/t3/t3coarse.ltg`
and `t3hits.ltg`.

- **Counts lose what the proof uses.** The bounce map doesn't fit an LTG on counts. Where a pass
  turns is a regular property of the word (the first `.` whose right `T`-run is odd, §17
  step 1), and the shape of the result decides the next bounce.
- **The coarse graph diverges.** `t3coarse.ltg` is §17's five steps on counts: the frontier writes
  at most `l` walls, each is resolved with growth up to 6, then back to the frontier. It has the
  run `Fr(l) → Fr(7l + 1)`, and `utmost ltg` leaves its 3 edges unranked.
- **Indexing by frontier hits ranks it.** `t3hits.ltg` does that, and `utmost ltg` ranks it at
  once (weights powers of 7). But the bound of five hits is the theorem's content, which the
  escape regex proves.
- **`lasso.py` misses that divergence.** It reports no pumpable cycle in `t3coarse.ltg` (bound 4,
  depth 12), although runs diverge. The inner loop runs `l` times, then `7l + 1`, so no fixed edge
  sequence repeats. A pumped fixed path only catches divergence with a fixed period; nested growth
  like this needs another certificate, such as a family of runs whose edge counts are affine in a
  parameter.
- **What T3 needed instead** (synthesis):
  - nodes that are word shapes with an unread tail (`.^k D T | S`, `X | S` for `X` in a regular
    set);
  - edges that are rewrites or calls to proved summaries ("`X | S` halts without reading `S` or
    becomes `X* S` with `X*` in a regular set");
  - termination by size change over the call graph, under the suffix order on tails and the
    length of the part read.

  Every induction in `T3Model` has that form:
  - structural on a tail: `glob` on `R`, `ml` on the stream, `p1` on the runs;
  - or on a length: `dl`.

  Whether a tool on (shape, tail) nodes with summary edges would have found this skeleton
  unaided is speculation; linear ranks on counts can't express it.

Scripts: `runmodel.py` here is fixed. It applied `o` to an empty `L` and accepted `[]` as clean;
it is now `bump [] = [2]` and requires `L` nonempty.
