# Zigzag 4: `---1LB_1LC0LB_1RD0LA_0RD1RC`

Started 2026-12-27. Machine 4 of "The zigzags" in [`4x2-docket.md`](4x2-docket.md).
Probes in [`../docket4x2/zigzag4.py`](../docket4x2/zigzag4.py). Marks as
there: **[ran]**, **[hand]**, **[lean]**, **[open]**.

`A`: 0 halts, 1 → 1LB. `B`: 0 → 1LC, 1 → 0LB. `C`: 0 → 1RD, 1 → 0LA.
`D`: 0 → 0RD, 1 → 1RC.

## 1. Everything is a visit to the left [hand]

Call a *visit* the run from the moment the head steps left onto a cell
until it steps right off that cell again, or halts. Only `D` and `C` (on a
0) move right, and only `A` (on a 1), `B` and `C` (on a 1) move left, so a
visit is entered in `A`, `B` or `C` and comes back in `C` or `D`.

Write the word left of the entry cell nearest first, `x :: v`, blanks
beyond. The run on `x` is short, and makes at most two visits to `v`, the
second always in `A`:

| on `x` | does |
|---|---|
| `A`, 0 | halts |
| `A`, 1 | visit `v` in `B`; back in `D`: return `C`; back in `C`: `x := 0`, visit `v` in `A`, return `D` (`x := 1` if that came back in `C`) |
| `B`, 0 | `x := 1`, visit `v` in `C`; back in `D`: return `C`; back in `C`: `x := 0`, visit in `A`, return `D` |
| `B`, 1 | `x := 0`, visit `v` in `B`, return `D` (`x := 1` if that came back in `C`) |
| `C`, 0 | `x := 1`, return `D` |
| `C`, 1 | `x := 0`, visit `v` in `A`, return `D` (`x := 1` if that came back in `C`) |

A visit in `C` always comes back in `D` (both rows), so `B` on a 0 never
makes the second visit. A visit in `B` comes back in `C` exactly when its
word starts with 0, and a visit in `A` comes back in `C` exactly when its
word starts with `1 1` (in `D` when `1 0`, halts on `0`). As equations, with
`[c]` the bit "came back in `C`":

    V_C(0 v)   = D, 1 v
    V_C(1 v)   = D, [c] w          where (c, w) = V_A(v)
    V_B(0 v)   = C, 1 w            where w = V_C(v)
    V_B(1 v)   = D, [c] w          where (c, w) = V_B(v)
    V_A(0 v)   = halt
    V_A(1 1 v) = C, 1 w            where w = V_B(1 v)
    V_A(1 0 v) = D, [c] w          where (c, w) = V_A(1 V_C(v))

The only call made on a word an earlier call changed is the last line's.

## 2. The run is a walk to the right [hand]

The head arrives at a cell it has not visited from the left, in `C` or
`D`; on it, `D` on 0, `D` on 1 and `C` on 0 move right, and `C` on 1 makes
one visit in `A` to everything left and then moves right. The start cell,
in any state, makes at most two visits and moves right. So if every visit
ends, every run either halts or moves right one cell at a time through the
finite support, and then runs right over blanks in `D` for ever, the closed
set of the docket.

**So the machine is decided by plain simulation (halt, or `D` on a blank
with blanks to its right) once every visit is known to end, on every word,
not only the words a run leaves.** No invariant on the left half-tape is
needed. [ran]: every visit in `A`, `B`, `C` to every word of up to 16 cells
ends, the longest in 451 steps (`V_A` on `1011011001110 11`); from a blank
left half-tape, every start up to span 14 halts or escapes, the longest in
611 steps.

## 3. Why visits end [open]

Not by length: a visit can leave a longer word (`V_A(1) = 11111`,
`V_C(11011)` adds six cells), and the last equation calls `V_A` on what
`V_C` left. Every call is one cell deeper than its caller, and a visit to
blanks ends at once (`V_A` halts, `V_B` and `V_C` write one or two 1s and
come back), so a visit that runs for ever is an infinite chain of calls,
each one cell deeper, with the far end of the word kept ahead of it by the
calls that returned. The nested case is `V_A(1 0 1 1 0 u)`: it computes
`x = V_A(1 0 u)` three cells deeper and then calls `V_A(1 0 x)` one cell
deeper. A measure for that nesting is the missing piece.

## 4. The equations in one function [ran]

Let `G(v)` be the word a visit in `A` to `1 v` leaves, with its own cell's
new value in front (1 if it came back in `C`): `G(v)` occupies the two cells
before `v` and `v`'s cells. It comes back in `C` exactly when `v` starts
with 1, so the first symbol of `G(v)` is the first symbol of `v` (blank
counts as 0). With `[a]` for the block `1^a 0 1 1`:

    G([a] v)          = 1 1 0^(a-1) 1 1  G(v)            a >= 1
    G([0] v)          = 0  G(G(v))
    G(0 0 1^j 0 v)    = 0 1 1 0^j 1 1  VC(v)
    G(1^a 0 0 v)      = 1 1 0^(a-1) 1 1 1  v              a >= 1
    G(1^a 0 1 0 v)    = halt
    VC(0 v) = 1 v,   VC(1 0 v) = halt,   VC(1 1 v) = G(v)

and the visits are `V_A(1 v) = G(v)` less its first symbol, `V_A(0 v)`
halts, `V_B` and `V_C` are `G` and `VC` on suffixes. Checked against
simulation on every word up to 12 cells in all three states, no
disagreement (`zigzag4rec.py`).

Every call is on a strict suffix except the second `G` in `G([0] v)`. So
the whole question is that nested call, the shape of McCarthy's 91
function: `G(v)` can be longer than `[0] v` (by up to 16 cells for 14-cell
words, growth that comes from the blank end).

## 5. What was tried for the measure [ran]

- Length, number of 0s, number of 0-runs, occurrences of `0 1 1`: each
  goes up on some nested call (`G(v)` against `0 1 1 v`, all words to 14
  cells).
- Nesting is unbounded: the number of nested calls on one path of the
  recursion grows with the length (up to 9 at 14 cells), also for `G` on
  its own outputs, so no bounded-nesting class of outputs.
- The cost of `G` on its own outputs is not linear in their length.
- Long words: random words of 20 to 320 cells all end (most halt early on
  a `1 0 1 0`); worst cases seen grow about quadratically (451 steps at 16
  cells); families `(011)^k`, `(110)^k`, `(1011)^k` are linear.
- A non-ending visit would have to go infinitely deep: the visit at each
  depth makes at most two calls one cell deeper, so one that does not end
  has a call that does not end, and so on. There are no cycles to rule out,
  only unbounded depth.

Read off traces (hand, not checked): a visit works from a front that moves
deeper one cell per round, leaving 0s behind it, while the far end moves
deeper by about the same; it ends when the stretch between them has no
`1 1` left for the ascent to turn at. What is being used up is not yet
named.

## 6. Two more facts [ran]

- **A visit raises its word.** Comparing `G(v)` with `1 v` cell by cell,
  the deepest cell that changes always changes 0 → 1 (every word to 12
  cells). So a visit increases the word as a binary number with the
  deepest cell most significant; when `G` stops at a terminator inside the
  word the increase depends only on the prefix (+12 for `1 0 0`, +30 for
  `0 0 0 0`, +22 for `1 1 0 0`, ...). In a visit that does not end, the
  tape at the start of each call of the chain therefore only goes up in
  that order. That alone is no contradiction, since the word gets longer.
- **How far past the word a visit runs** (`../docket4x2/zigzag4over.c`,
  every word to 22 cells, all three states): 3, 3, 3, 5, 5, 5, 7, 7, 7, 11,
  11, 11, 11, 11, 15, 15, 15, 15, 17, 17, 17, 17 cells for words of 1 to 22
  cells; the longest visit at 22 cells takes 902 steps. A bound on that
  overshoot, any function of the length, would finish the proof (a visit
  that stays within bounded depth ends, by the chain argument), but it
  grows. On families like `([0][2])^k` and `([0]^k [2]^k)` it stops at 11
  to 15 cells for every k tried up to 16.

## 7. The visit as a walk the other way [ran]

Seen from the other side, a visit to the left is a walk to the left inside a
region whose right end is an exit: the visit ends when the head steps off its
entry cell. Visits to the right inside the region end by length induction
(the exit plays the part of the blank end, and their cell process has no
cycle), and so does the walk over the cells of the word. So a visit to the
left ends if the walk over fresh cells (a map on region words, nearest cell
first, with the exit somewhere beyond) can't go on for ever. With the
prefix abstraction of [`4x2-walk.md`](4x2-walk.md) and the exit seeded at
the unknown tail, [`regionterm.py`](../docket4x2/regionterm.py) finds a
cycle at every K tried (4 to 12): `B:0000`, `C:101010`, `B:000000001010`.

This could not have worked. A visit ends when a visit back into the region
reaches its far end, so the number of walk steps grows with the region (the
overshoot of section 6 grows), and a finite acyclic graph bounds it. Any
proof that visits end has to carry a growing quantity. Zigzag 5 fails
earlier: inside the region, the cell process of a visit has a cycle.
