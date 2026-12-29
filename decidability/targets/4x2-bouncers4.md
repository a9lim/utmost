# (4, 2): the last two "no evtc closed set" bouncers (bouncers4 lane, 2026-12-29)

The sibling `0LA1LB_1RC0LA_0LA0RD_1RB---` (`4x2-bouncers3.md` §3) and S3
`---1LB_1RC1LC_0LA1RD_1RB0RB` (`4x2-seas3.md` §4-6). Both have an exempt rank and a
termination measure checked by simulation; what is open is the nested rescan inside one bounce.
Targets: `lean/Decidability/M4N2/Bouncers/B2.lean` (the sibling) and
`lean/Decidability/M4N2/Seas/S3.lean`.

Marks: [ran], [hand], [read], [lean], [open], [dead].
Scratch: `/private/tmp/claude-501/s/108434598446/scratchpad/b4/`.

## Collatz watch

Nothing yet.

## 1. The sibling: sweeps as tokens [hand]

`A`: 0 → 0LA, 1 → 1LB. `B`: 0 → 1RC, 1 → 0LA. `C`: 0 → 0LA, 1 → 0RD. `D`: 0 → 1RB, 1 halts.

- **Right sweep.** `B` moving right always has the buffer `0 1` behind it (tape order). It reads
  tokens: `1` (a slip, `01·1 → 1·01`), `010` (`01·010 → 011·01`), `011` (halt), `00` (turn:
  `01·00 → 0010`, and `A` starts left of the buffer). So in tape order the sweep's output is a
  word over `1` and `011`, then the buffer.
- **Left sweep.** `A` reads leftward: `0` passes, `11` becomes `01` (tape order), and `0 1`
  (nearest first `1 0`) launches: `010 → 1·01` with `B` two cells right of the kept 1, in the
  right-sweep form again (`D` reads the next cell, always a 0 here, since the left sweep's
  output is over `0` and `01`).
- **The frontier.** `A` reaching the blank end is marked; `B` reaching it (an unpaired 1 as the
  last cell) is the next frontier visit.
