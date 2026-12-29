# A halting `3x+1` machine below the `C` frontier, in a positional encoding

Lane notes of 2026-12-28 (Claude). Target: a halting exact `3x+1` machine at
`(6, 2)`, `(2, 6)`, `(5, 2)` or `(3, 3)` whose input is the number in a
positional (non-unary) code. The unary designs were searched by
`collatz-below.md`, `collatz-symbols.md` and `free-halt.md`; the earlier
positional machines at `(5, 3)`, `(4, 4)`, `(3, 7)`, `(2, 8)` and their dead
ends are in `collatz-small.md`. Scripts in `decidability/collatz-positional/`.
Marks: [ran], [hand], [read], [lean], [open], [dead]. Newest at the bottom.

## Log

- Start. Read `free-halt.md`, `collatz-below.md`, `collatz-symbols.md`,
  `collatz-small.md`. Gemini prior-art search running in the background.
