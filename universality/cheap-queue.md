# A queue system the register drives more cheaply than the parity queue

Started 2026-12-28 (the "cheap queue" lane). The question, upstream of any
table: is there a provably universal system whose operations cost fewer
entries off ais523's prefix-XOR register than upstream's parity queue, so
that a table fits `(12, 2)`, `(7, 3)`, `(3, 7)` or `(4, 4)`?

Earlier accounting: [`12x2-2x12-design.md`](12x2-2x12-design.md) section 4
(the family's 26 entries), [`12x2-2x12-ideas.md`](12x2-2x12-ideas.md),
[`4x4-design.md`](4x4-design.md), [`near-miss.md`](near-miss.md),
[`13x2.md`](13x2.md). Scripts: [`scripts/cheapq/`](scripts/cheapq/).

Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**
(with the point where it broke).

## Log
