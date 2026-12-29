# T12a's halt trick at `(7, 3)` and `(3, 7)`

Started 2026-12-28 (the "T12a trick" lane). The question: the cheap-queue
lane fitted a halt into a 12-state register table by an encoding whose front
cell is non-blank exactly when the queue is non-empty, with the return walk
finishing multi-cell letters ([`cheap-queue.md`](cheap-queue.md) sections 1
and 2). On two symbols that changed the system (T12a runs CQ, not the parity
queue). With three or more symbols a letter can carry its length and its
parity independently, so can the same mechanism free one entry in a
21-entry `(7, 3)` or `(3, 7)` table (`FH73`, `T37PQ`, and the Grill Tag and
bit queue recuts `FOLD`, `G37`, `X37`) while keeping its system exact?

Scripts: [`scripts/t12atrick/`](scripts/t12atrick/) (`trace.py`, a step
printer; `contexts.py`, where on the tape each entry is read). The bench is
the near-miss lane's ([`near-miss.md`](near-miss.md) section 0); its C core
`scripts/nearmiss/tmcore.c` had not been committed (only `tmcore.so` is
ignored), so it is added here from the near-miss worktree, byte for byte
the copy on jobe.

Marks: **[ran]**, **[hand]**, **[read]**, **[open]**, **[dead]**.

## 1. What T12a's trick saves, in entries [read, hand]

In the `(13, 2)` the pop's front reader `J` cannot tell a front `0` (the
first cell of a letter `0 1`) from the blank of the empty queue, since on
two symbols both are `0`. So `J0 = 0RP` keeps the `0` as the marker and
`P` looks one cell further: `P1 = 1LL` returns, `P0` is the halt. T12a's
code `(1 | 1 0)*` makes the front `1` whenever the queue is non-empty, so
`J0` is the halt itself, `J1 = 0RL` hands the lookahead to the return walk,
and the walk's existing double-zero repair (`M0 = 1LF`, `F1 = 1LL`)
finishes a two-cell letter. The saving is the state `P`: an emptiness test
that two symbols make expensive.

With three symbols the blank is its own symbol, so that test costs nothing.
Both parents already have it:

- `FH73`: the pop is `D` at the separator (`(D,_) = 1RF`, the separator
  becomes a popped zero), then `F` on the first bit (`(F,0) = (F,1) = 0LA`,
  the bit becomes the new separator). `F` on a blank is exactly the empty
  queue's front. No lookahead state exists to remove.
- `T37PQ`: the pop of a gate `S` is `(C,S) = 5RA`, and `A`, the return
  walk, raises the next cell into the new gate. That is T12a's move already
  (the return walk does the pop's lookahead); `A` on a blank there is
  exactly the pop that empties the queue.

So the trick's saving is built into both tables, and their missing entry is
a different one. Section 2 says which.

## 2. Where the empty queue's entry is already spent [ran, hand]

`contexts.py` runs 300 random instances of a parent on its layout and
sorts every read of every entry by the region of the tape it happens in
(taken at the start of the command). Commands that start on an empty queue,
fail to come back to the turn, or break the layout are counted apart
("empty queue" below). Under a second a parent. The blank entries:

| table | entry | ordinary reads | the empty queue |
|---|---|---|---|
| `FH73` | `(C,_) = 0RE` | separator 87%, end 13% | |
| | `(D,_) = 1RF` | end 68%, separator 32% | separator |
| | `(E,_) = 0LF` | one past the end 100% | |
| | `(F,_) = 2LG` | one past the end 84%, end 16% | one past the separator |
| | `(G,_) = 0LA` | separator 100% | |
| `T37PQ` | `(A,_) = 0RB` | left end 100% | one past the last gate |
| | `(B,_) = 3LA` | end 100% | |
| | `(C,_) = 4LA` | end 100% | |

and every non-blank entry of both is read on short and long queues alike
(as `near-miss.md` section 2 found with `rare.py`). `FOLD`, `G37` and `X37` show
the same pattern for their blank columns: at `(7, 3)` the carriers' blank
entries are read at the separator and at the end, the follow-up states'
blank entries one past the end; at `(3, 7)` `(A,_)` is the turn and `(B,_)`,
`(C,_)` are the two appends.

**`(7, 3)`: the separator and the end are the same event [hand].** On
`FOLD`'s layout the states that carry the command over the register (`C`,
`D`) are also the half push's parity walk over the queue; that sharing is
what lets the table fit seven states. So the command state `X` that pops
reads the separator blank, and it also reads the blank after the queue
whenever the parity walk ends in `X`'s parity, which a parity queue has to
allow. Its blank entry `(X,_)` then moves somewhere, and as long as the
head stays right of the separator the empty separator and the end of the
queue look the same (a blank, then blanks). The pop's front reader is the
state `(X,_)` moves right into, so its blank entry is read at every append
of `X`'s parity: in `FH73`, `(D,_) = 1RF` writes the `0` of `0 1` and
`(F,_) = 2LG` writes the `1`, and the empty pop does the same thing one
cell to the left. Moving `(X,_)` left first does not help: the two cases
then differ only in the cell to the left (a popped zero against the queue's
last cell), and splitting the two paths there and bringing the pop back to
the front costs states the table doesn't have. The other ways out cost
more than one entry: with two states of its own for the queue walk, the
table comes to about 27 entries (register 10, separator 2, walk 4, appends
3, front change 2, pop and halt 3, return 3).

This doesn't depend on how the letters are encoded, which is why a
re-encoding can't help. Whatever the code, the queue ends in a blank, the
separator is a blank, and one state reads both.

**`(3, 7)`: the turn and the last pop are the same entry [hand].** This
is `3x8.md` section 7 and `after-2x13.md` section 2 again, from the side of
the trick. `A` is the only state that moves left, so `(A,_)` is the turn.
The lookahead after a pop has to be `A`'s, because `B` and `C` on a
not-yet-raised cell are the half push's walk, and they would carry on to
the end and append. `(B,_)` and `(C,_)` are the two appends, since the
walk ends in either parity. Turn sharing in the manner of the `(4, 5)`
(`(A,_)` hands over to a state that reads the register's first cell at the
left end and a blank only after the last pop) needs `(B,_)` or `(C,_)` to
be idle, and they are not. Every one of the 18 non-blank entries is a job:
register 6, case flips 4, walk 4, gate 4.

## 3. Re-encoding the letters with the third symbol [hand] [dead]

The brief's hope is that with three symbols a letter can carry its length
and its parity independently, so the odd path's extra cell need not change
the system. That obstruction (cheap-queue section 3) is about a parity walk
with one end entry on two symbols. The three-symbol parents don't have it:
`FH73` appends `1` or `0 1` whole and `T37PQ` appends `s` or `t`, and both
run the parity queue exactly. What blocks the halt is section 2, and what
re-encoding does to it:

- **`(7, 3)`, one cell a letter** (the cell `1` for the letter `1` and the
  cell `0` for the letter `0 1`, as `T37PQ` has them at `(3, 7)`; cells
  named as in the table's columns `_ 0 1`). Each append is then one cell, but `(C,_)`/`(D,_)` are still
  read at the separator and the end, so section 2's argument stands. The
  pop also stops being one cell: a front `c` becomes `o` in place, a front
  `o` goes. `FH73`'s carriers count every popped zero they cross, which is
  how the command at the separator stays independent of the data ("each
  pop leaves one zero whatever it popped", `13x2.md` 6.3). Here only an
  `o`-pop would leave one, so the delivered command would carry the parity
  of the popped ones. Garbage of `1`s would avoid the count, but `A`/`B`
  read a `1` as a register `1` and fold it into the register on the way
  back. So the bit-per-cell code and `FH73`'s `(1 | 0 1)*` are forced
  by the register.
- **`(7, 3)`, T12a's code** (front cell always `1`: the bit 1 as `1`, the
  bit 0 as `1 0`). This frees `(E,0)` and `(F,0)`, but neither can take
  over `(F,_)`'s job, which is read one past the end, where the cell is
  always blank. The half push's front change becomes a length change
  (`1` ↔ `1 0` is an insertion), and pops of one or two cells break the
  same garbage parity.
- **`(3, 7)`, a front letter that is always `S`** (T12a's idea on the
  gate: bit 1 = `s`, bit 0 = `s t`). This would free `(B,T)` and `(C,T)`,
  but the parity queue's half push changes the front (`S` ↔ `T`), and in
  this code that is an insertion. T12a's own system escapes this only
  because its push changes the last letter, not the front, and that is
  why it runs CQ. Garbage would be fine at `(3, 7)`, since popped cells
  can be left as `s` of any length (the walk counts only `t`). The front
  change is what breaks.
- **`(3, 7)`, an end sentinel** (a cell after the queue that becomes the
  gate when the queue empties, so the next pop reads it and halts). It
  needs a gate symbol other than `S`/`T` and appends before it, which is
  the `(3, 8)`'s `W` (`3x8.md` sections 3 and 7). That is an eighth
  symbol.

## Summary

- **T12a's trick saves a lookahead state that two symbols force**: on two
  symbols a front `0` and the empty queue look alike. On three symbols the
  blank is its own symbol, and both one-short parents already get the
  emptiness test for free: `FH73`'s `F` reads the empty front directly, and
  `T37PQ`'s return walk `A` already does the pop's lookahead, which is
  T12a's move. **[read, hand]**
- **Their missing entry is somewhere else [ran, hand].** `contexts.py` shows
  where each blank entry is read. At `(7, 3)` the command states are also
  the queue walk, so the separator and the end of the queue are read by
  the same blank entries, and the state after the pop reads the blank one
  past the end at every append of the pop's parity. The empty pop is that
  append, one cell to the left. At `(3, 7)` the look after the last pop is
  the return walk's blank entry, which is the turn, and the two right-moving
  states' blank entries are the two appends. All of this holds under any
  encoding of the letters.
- **Re-encodings with the third symbol make it worse [hand] [dead].** At
  `(7, 3)` one-cell letters make the popped garbage depend on the data,
  and `FH73`'s carriers count it into the command. T12a's code with a
  constant front cell frees two entries, but neither is the one needed, and
  it turns the half push's front change into an insertion. At `(3, 7)` a
  constant gate letter has the same insertion problem. T12a's own system
  avoids it by changing the last letter, which is why it is CQ and not the
  parity queue.
- **What does buy the entry**, as already known: a fourth symbol at
  `(7, 3)` to tell the separator from the end (`SEP74` at `(7, 4)`,
  `13x2.md` 6.4), or an eighth at `(3, 7)` as an end mark (`W` of the
  `(3, 8)`). Both of those cells are already settled. Untouched here, and
  still open: layouts where the command states are not the queue walk at
  `(7, 3)` (they need about 27 entries as costed above, but a cleverer
  sharing might exist), and the 6.6 search's other open items (sweeps more
  than two steps longer, commands that are not one sweep for a pop and two
  for a push). **[open]**
