# Where the halt entry comes from

Lane notes of 2026-12-28 (Claude). The question: what does a design need so
that some `(state, symbol)` pair is read only when the computation ends?
Several of today's lanes came out exactly one entry short of a halt
(`decidability/collatz-below.md` at `(6, 2)`, `sep12` in
`12x2-2x12-design.md`, `FH73`/`T37PQ` in `near-miss.md`). Scripts in
`scripts/freehalt/`. Marks: [ran], [hand], [read], [lean], [open], [dead].
Newest at the bottom.

## Log

- Start. Read `collatz-below.md`, `collatz-7x2.md`, `collatz-unary.md`,
  `12x2-2x12-design.md`, `near-miss.md`.
