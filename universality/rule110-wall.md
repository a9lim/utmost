# Rule 110's right wall and the table stream

Started 2026-12-28. Lane: on a finite configuration over a 0 background,
Rule 110's rightmost 1 never moves, so the right edge is a fixed wall.
Cook's construction needs a periodic stream of left-moving table gliders
from the right. This lane asks what the wall does next to ether, what it
does to gliders that hit it, and whether a finite structure next to it can
emit the table stream forever (a gun, several guns, or wall plus gun).

Siblings (read, not edited): Cook spec and bench at
`agent-a67b798d89ce383d2/universality/rule110-cook.md`, left front at
`agent-a30c59d9948882894/universality/rule110-left.md`, halting and TM side
at `agent-a6cdbd171a64f97b2/universality/rule110-halt.md`.

Scripts: [`scripts/rule110/wall/`](scripts/rule110/wall/).
Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## Log (appended as work proceeds)

- Read `no-shuttle.md` (whole) and its probe scripts.
- Read Cook 2004 §3–4 and Cook 2009 §1–2 (from PDFs already in the session
  scratch) **[read]**. What the right side has to be: leaders (raw `K`,
  short `L`) and components (primary `H`, standard `I`, `J`), every one a
  cluster of `E`-family gliders (`Ē` period `(30, -8)`, `E^n` period
  `(15, -4)`, so all at speed `-4/15`). Cook 2009: appendant `Y -> II`,
  `N -> IJ`, first `I` of an appendant -> `KH`, empty appendant -> `L`, the
  first `K` moved to the end; the block word repeats. So the table stream is
  a periodic sequence of `E`-family gliders only, all at one speed (they
  never meet each other in flight). Glider periods in `(A, B)` units
  (Cook Fig. 5): `A (1,0)`, `B (0,1)`, `C (1,1)`, `D (2,1)`, `E^n (1,3)`,
  `Ē (2,6)`, `F (4,6)`, `G (2,9)`, `H (8,17)`. The only right-movers are
  `A^n` (`2/3`) and `D1`, `D2` (`1/5`); `C`s are stationary.
- **Count of wall collisions [hand].** The wall is stationary with period
  `(7, 0)` (it inherits the ether's period at a fixed cell), `(1, 1)` in
  `(A, B)` units. Cook's cross-product count `|p_a q_b - p_b q_a|` gives one
  collision for `A` against a given wall type (`|1·1 - 0·1|`) and one for
  `D` (`|2·1 - 1·1|`). So for each wall type the whole wall-collision table
  is one outcome per right-moving glider, no phases to choose.
