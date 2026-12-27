# After `(2, 13)` and the `(7, 2)` `3x+1` machine: what carries over

Notes of 2026-12-26, started on a9's question: can the techniques of the two
machines of that day ([`2x13.md`](2x13.md),
[`../decidability/collatz-7x2.md`](../decidability/collatz-7x2.md)) move
other cells. Marks: **[hand]** reasoned, **[ran]** run here, **[open]** not
settled.

## 1. What the techniques are

From the `(2, 13)`:

- **T1, the blank as a working symbol at an end that creeps.** The blank is
  the register's `q`. The entry that pays an owed `P` then also turns the
  head at the left end, and the end moves out by a cell at each visit. It
  costs nothing because the cells that pile up there are leading zeros of a
  prefix XOR. What it removed was a symbol whose only job was the turn.
- **T2, dead entries given jobs.** `(B, e)` and `(B, q)` were dead in the
  `(2, 14)`; they are the halt and the far end of a word being extended.

From the `(7, 2)`:

- **T3, a unary value held as a left block plus twice a right block**, with
  the parity read off by an erase-and-refill sweep. 14 entries for an exact
  `3x+1` map with a halt, where Michel's binary machine has 26.
- **T4, how it was found**: a solver asked to shrink a machine that already
  worked (nine states to seven, as the post reports it).

A third thing turned up while reading the source repository of the
`(2, 13)`, section 3.

## 2. T1 and T2 against the cells that fell short [hand]

T1 pays where a design has a symbol that is only an end mark, or a blank
column that is partly idle. T2 pays where a table has dead entries.

| cell | closest table here | blank column | dead entries | verdict |
|---|---|---|---|---|
| `(3, 7)` | `G38` without `W`: 21 of 21, no halt (`3x8.md` §7) | `(L,_)` turn, `(R0,_)` append 1, `(R1,_)` append 0 | none | no slot |
| `(7, 3)` | `INV`: 24 entries; section 3 below: 21 of 21, no halt | all seven used | none | no slot |
| `(4, 5)` | `T45b`: 20 of 20, lacks the appended 0 | all four used | none | no slot |
| `(5, 4)` | none on the bench; `S55` at `(5, 5)` has 3 dead | | 3, needs 5 | no slot |
| `(2, 12)` | the `(2, 13)` itself, 26 of 26; `D6` | | none | section 4 |

Why `(3, 7)` has no slot. The three-state design never had an end mark: the
blank is already its left end. What is missing is at the other end, where
the blank is reached in three ways (append a 1, append a 0, and the dequeue
that finds no cell) and the third arrives in state `L`, whose blank entry
is the left turn. For an existing entry to make the left turn in its place,
`L` would need an entry on a working symbol that moves right; all six move
left. Identifying the blank with any of `0 1 s t S T` sends `L` off to the
left for ever.

A creeping left end is available at `(3, 7)` and frees nothing: `(L, _)`
may write a register `0` or an `s` and the cells that pile up are harmless,
but the entry is still spent. Followed through at the right end (the
dequeue on an empty queue), the machine goes on with all 21 entries live,
so there is still no pair for the halt.

## 3. `(7, 3)`: one entry short, not three [ran]

The repository `haskallcurry/UTMs` had, for five minutes on 2026-12-27
(+0200), a commit `ce066ef` that announced a seven-state three-symbol table
as a preliminary result and was then reverted by its author. It adapts the
`(8, 3)` of this repository (`8x3.md`), and says so. **It is not a machine
for our cell and does not claim to be**: all 21 entries are instructions,
there is no halt, and the claim is that the source halts exactly when the
target enters a cycle of period four. It is their result, unfinished and
withdrawn; what follows is only what was run here.

In our names for the states of `INV` (`L0 L1 R0 R1 E0 E1 W`, their
`A` to `G`), symbols `_ 0 1`:

    0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_0LF1RD2LG_2LG0RC0LA_0LA1LG2LG

Three entries differ from `INV`, and state `A` (cross the queue and append
the late 0, three entries) is gone:

- `(E1, 0)`: `_ R R0` in place of `_ R A`. `R0` crosses the queue.
- `(E0, _)`: `_ L E1` in place of the halt. `R0` leaves the queue over the
  far blank as it leaves the register over the separator, `E0` steps back,
  and `(E1, _)`, which already writes the second cell of a pair, writes the
  late 0.
- `(E1, 1)`: `_ L L0` in place of `_ R W`. The move no longer looks at the
  next cell, so an empty queue is not noticed.

`scratchpad/h73/probe.py` (not kept), written from the table and our
encoder: 600 random systems of weight `2^e`, `e ≤ 5`, words of up to six
cells. The queue is Grill Tag's word and one more 0 after every run, on
every system (347 run until the word empties, 253 to the cap); no
mismatch. All 21 entries are used before the word empties, and no entry is
used only after it. So on this layout **`(7, 3)` is short by exactly the
halt**, where `8x3.md` §7 counted three entries.

Why the halt does not come back by itself [hand]. The far end and the
separator now look the same to `E0`: a blank with a blank behind it. `INV`
told the empty queue apart by `E0` reading a blank, and that entry is the
step back. Spaced words (every 1 followed by a 0), the one restriction
`INV` does not use, constrain which cell follows which and not which
`(state, symbol)` pairs occur, and every state that reads the cell after a
1 is also a carrier.

## 4. `(2, 12)` [hand, open]

The `(2, 13)` uses 26 of 26. Our own two changes at two states (skip tag,
no padding) gave `D1` at 14 symbols and `D6` at 13 with no halt
(`grill/recut-2-states.md`).

- **`D1` with T1** is a second 13-symbol machine, not a 12: register 5,
  far end 5 (`e`, `o`, `(B, q)`), marks and three letter pairs 16.
- **`D6` with T1**: the blank can no longer be the far end (its state-0
  entry is the register's), so the far end is an explicit mark with two
  appends and `(1, q)` to write the mark again. `D6` already used `(1, q)`
  as its reflector. Count on 12 symbols: 24 entries, 26 jobs with the
  reflector and the halt. Two short.
- **One device nobody has run**: with the blank as `q` and no far-end mark,
  the far end runs through the register's own entries. State 1 arriving
  reads `(1, q)`, free. State 0 arriving is forced: `(0, q)` writes `P` and
  steps right, `(1, q)` acts on the next blank, and if that entry goes left
  in state 0 the `P` is lowered on the way back. So one free entry gives
  two different appends, `Y` and `p Y`, which is the shape of a raw grill
  (`n` pairs and one single). The price is a register symbol standing in
  the word, where its entries are fixed: state 0 passes left and toggles
  it, state 1 passes `P` and bounces on `p`.
- **Run since** (`grill/recut-2x12.md`): the device fails. The arrival in
  state 0 leaves a register cell `p` in the word, `(0, p)` turns back every
  later crossing in state 0, and making that cell a letter costs the entry
  that crosses every resting cell. The lane's count for every design it
  built is 26 jobs for 24 entries: one symbol short.

## 5. T3 and T4 [hand]

- **For the universal frontier: nothing seen.** T3 is arithmetic for one
  modulus and two multipliers; a universal machine of that kind would need
  the multipliers on the tape, which is a tag system again.
- **For the flags.** `C!` is at `(7, 2)`, `(6, 3)`, `(5, 4)`; no machine
  with two, three or four states has it. A `C!` machine at `(m, n)` gives
  the flag to every cell above it, so the targets are low: `(3, 4)` or
  `(3, 5)` (would cover the three-state row and `(4, 4)`, `(4, 5)`),
  `(2, 8)` or `(2, 9)` (the two-state row), `(5, 3)` or `(4, 3)`, and
  `(6, 2)` or `(5, 2)`. Michel's never-halting machines sit at `(3, 4)`,
  `(2, 8)`, `(5, 3)`; what a halt costs in unary with more symbols is not
  known here.
- **Done the same day for the flags**: halting machines at `(5, 3)`,
  `(4, 4)`, `(3, 7)` and `(2, 8)`, found by a design lane and proved
  (`../decidability/collatz-small.md`). They do not use T3: they hold
  `n - 1` in binary or ternary. What they take from the `(7, 2)` is that
  the halt can be cheap.
- **T4** applies to the same targets and to nothing on the universal side
  that was thought through: a universal machine has no small behaviour to
  hold a solver to.

## 6. Where that leaves the frontier

Two cells are one entry from a table, and the entry is the halt each
time: `(3, 7)` and `(7, 3)` (by the table of section 3). `(2, 12)` is two
entries, one symbol, short. The lanes that looked for the missing entry at
`(7, 3)` and `(2, 12)` the same day found none (`grill/recut-7x3.md`,
`grill/recut-2x12.md`). `(2, 13)` was in that list on 2026-12-25 and left it by T1. None of
the other three has the idle symbol that T1 used.

## 7. What others have posted (through Grok, not opened here)

A search of X on 2026-12-26 (posts up to 2026-12-27 03:06 GMT): nothing
claims a `3x+1` machine with six or five states, a solver result that six
is impossible, a machine at `(2, 12)`, or one at `(7, 3)`. John
(@haskallcurry) wrote that `(14, 2)` is within reach and that a model of
his has two candidate machines whose universality is not decided; no table
was posted.
