# Near-miss tables and their one- and two-edit neighbours

Started 2026-12-28. The question: does a one- or two-entry edit of a table
that came close at an open cell (`(12, 2)`, `(7, 3)`, `(4, 4)`, `(3, 7)`,
`(2, 12)`) run a known universal system on some encoding? The lesson behind
it is the `(4, 5)`: `T45a'` of [`grill/system-4x5.md`](grill/system-4x5.md)
was one digit swap from haskallcurry's machine ([`4x5-machine.md`](4x5-machine.md)).

Marks: **[ran]** run here (scripts under
[`scripts/nearmiss/`](scripts/nearmiss/)), **[hand]** argued by hand,
**[open]** not settled, **[dead]** tried and closed, with where it broke.

## Log

### 0. The bench **[ran]**

Scripts in [`scripts/nearmiss/`](scripts/nearmiss/):

- `tmcore.c` (through `tm.py`, ctypes): a run loop that stops at the turn,
  at a given cell (the arrival of the command at the queue), at a halt, or
  at a step budget.
- `layouts.py`: the two layouts of the `(7, 3)` and `(3, 7)` near misses
  (`FOLD`'s, and the `(3, 8)`'s without `W`), as an encoder from a program
  and a raw queue word and a decoder at every turn. The command is not taken
  from the register but read off the machine: the state that first stands
  on the separator (`(7, 3)`) or the gate (`(3, 7)`). So an edit to the
  register's entries shows up as a changed command stream, not as a
  mismatch.
- `infer.py`: reads the queue system off the records `(command, queue,
  queue at the next turn)` as a local rule table, `key -> (drop j, new
  front W, append V)` with `q' = W + q[j:] + V`. Keys from coarse to fine:
  `(command, first cell)`, `(command, first two cells)`, and both with the
  parity of the count of every symbol (which the parity queue needs). The
  first key under which every key has one consistent rule is used. Halts
  and runaways are keyed the same way.
- `refs.py`: reference systems on raw cells, the parents' rule tables and
  three written down (`BQ`, `PQ`, `GT` on the `(7, 3)` cells, `BQfront` on
  the `(3, 7)` letters).
- `nbhd.py PARENT [--two]`: every one-entry edit (each entry to each other
  instruction or the halt; 882 for a 21-entry table), and with `--two` the
  pairs that put a halt in a halt-free table (one entry the halt, another
  anything: 17,640) or move the halt of a table that has one (840). Each
  neighbour is screened on 40 short instances (any loss of the layout drops
  it), then run on 300 instances of up to 60 commands; neighbours are
  grouped by the rule table they run, and each group is compared with every
  reference, up to swapping the commands and renaming the cells. `show.py`
  prints the groups that are *legit*: one halt entry, commands delivered,
  no runaway on a nonempty queue.

Check on the parents: every parent's rule table comes out as its note says
(`FOLD` and `G37` Grill Tag, `X37` the gated bit queue, `FH73` and `T37PQ`
the half-push parity queue with the parity in the key, `N1 M1 N0 M0` the
table of `after-14x2.md` 3.2, the gate family of `strict-chase.md` 4).
300 instances take 0.04 s a table.

### 1. `FOLD`, one edit **[ran]** **[dead]**

882 neighbours: 474 lose the layout on the screen, 408 survive in 110
groups. 13 groups are legit; every one of them is `FOLD`'s Grill Tag with
the halt on an entry that is in ordinary use: `(E, 2)` is `SF` (strict Grill
Tag), the others halt on every command 0 at a front `0`, or on a register
entry (`(C, 1)`, `(C, 2)`, `(D, 1)`, `(D, 2)`, a halt that depends on the
program and not the queue). As `recut-7x3.md` 4.2 found against Grill Tag,
and now against the bit queue and the parity queue too: no one-edit
neighbour of `FOLD` runs a known universal system with the halt on a rare
event.
