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
