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
Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/blk/`.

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
all four machines, in seconds (`exsurvey.sh`, 20 s a try; e.g. T25 with `B0` exempt: 2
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
