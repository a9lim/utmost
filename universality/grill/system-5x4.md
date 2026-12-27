# `(5, 4)`: change the system, not the machine

Started 2026-12-26. Fourth lane on `(5, 4)` (20 entries, one of them the
halt), after `recut-4-5-states.md`, `recut-4-5-skip.md` and
`recut-4-5-inv.md`, which recut the Grill Tag machine and ended at 22
entries or more, with no `(5, 4)` table ever run. This lane takes their
common lead: look for a pair (system `S`, table `T`) where `T` fills
`(5, 4)` and `S` is universal by a reduction from something proved in
`lean/Utmost/`.

Scripts: `../scripts/grill/sys-54/`.
Marks: **[ran]** run on the bench here, **[hand]** argued by hand,
**[open]** not settled, **[dead]** a design that broke, with the point where.

**Status (2026-12-26, final): no machine at `(5, 4)`, and no system found
that would give one.** Three tables ran. `G74` is Grill Tag on four
symbols with seven states, 23 instructions and the halt (section 3): the
count on `_ 0 1 x` is 24, the same as on three symbols. `Z18` is the part
of it that fits `(5, 4)`: reading, moving on and the halt, 18 entries, no
append (section 4). `PF20` fills the cell with the one crosser there is
room for and runs a counter (section 4). Section 5 is the account: a
universal system needs two kinds of append, each is a blank entry of a
state that has crossed the queue, and in this cell every way of having two
leaves nothing to read the current cell with. By hand; no search.

## 0. Bench [ran]

`bench.py` loads the harness of `recut-45` (the `Design` class, the Grill
Tag reference, the register encoder) and `INV` from `recut-few/inv.py`.
`python3 bench.py`: `INV` `(8, 3)`, 24 entries, 12 small cases agree with
Grill Tag at every move.

## 1. First hand pass: budgets and what is cheap [hand]

Symbols `_ 0 1 x`. Two registers, same count:

- reversed (`L0 L1 R0 R1`, garbage is leading zeros): 10 entries; free are
  `(L0,x) (L1,x) (R0,x) (R1,x) (R0,_) (R1,_)` and a fifth state `Q` (4).
- standard (`L R0 R1`, sweep toward the word): 7, plus 3 for garbage as `x`
  (`L R0 R1` pass it); free are `(R0,_) (R1,_)` and two states (8). `L` is
  then a free returner over `0 1 x`, but the `R` states XOR any `0 1` cell.

So about 10 entries for all the word logic, the halt included. `INV` spends
14 there, `P55` 13.

**The cheapest crossing found.** Reversed layout, queue in `{0, x}`:
`R0 R1` cross it for two entries (`(R0,x) (R1,x)` pass), `L0` returns for
one (`(L0,x)` pass, and walks on into the sweep), and the two blank entries
`(R0,_) (R1,_)` are two different appends at the far end. Crossing, return
and both appends: 5 entries. What is left is `(L1,x)` and `Q`: 5 entries for
reading the current cell, moving on and the halt. The trouble is that the
`R` states then cannot stop anywhere but a blank.

**Front forms.** The four cases (command, current cell) can only be `R`
entries on `x` and `_`. Tried by hand, each ending at a named entry:

- closed `c` = `_`, open `c` = `x` in place, unread 1 = `x`, unread 0 = `0`
  (`Q` converts on moving on: `(Q,0) -> _`, `(Q,x)` stays, `(Q,_)` halt).
  Commands at a closed cell are `(R0,_)` nothing and `(R1,_) -> 0 R Q`.
  Open, command 0 has to cross a queue that holds `x`, and the only
  states that pass `x` rightward are `R1` (whose `x` entry is command 1 at
  the open cell) and `Q` (whose entries are the conversion). One crosser
  short. [dead]
- closed `c` = `x`, open `c` = `_`: `L0` returning from an append cannot
  pass a blank (it is the register's turn). [dead]
- unread in `0 1`, fronts `x _`: nothing converts a `0 1` cell and nothing
  returns over one but `Q` (lane 3's case, confirmed). [dead]

**Systems the cheap tables run, and why they are not universal.** If the
`R` states pass `0`, leading zeros of the queue are garbage: a 0 consumes no
run. A token `x` that walks through its zeros one step a command 1, with
every command 0 appending, replaces each gap `a` by one window sum of the
program, `S(p, a + 1)`; the pair-only tables give `k -> sum of n over k
runs`. Both are maps `k -> (N / L) k + c(k mod L, p)` with one multiplier
for every residue, so the numbers all grow or all shrink together. No
compile target. [hand]

**The register is a writable delay line.** For a register of `N = 2^e`
cells, a sweep that starts with carry 1 flips the command it puts out and
the command `N` sweeps later, and so on: `(T^k 1)_N = C(N + k - 1, k) mod 2`
is 1 only at `k = 0, N, ...` (Lucas). So a `1` standing in the garbage is
not noise but a write into the program, at the slot of the current sweep.
Noted because nothing in the earlier lanes uses it. [hand]

## 2. Second hand pass: which jobs want the same four entries [hand]

In the four register states only `x` and `_` have free entries, so every
job of the word side that a register state does is one of `(R0,x) (R1,x)
(R0,_) (R1,_)` (and `(L0,x) (L1,x)`). Two jobs want those four:

- **reading**: the four cases (command, current cell) cost nothing if the
  current cell stands as `x` or `_` in front of the `R` states;
- **crossing and appending**: `R0 R1` pass `x`, and their blank entries are
  the two appends.

Each job alone is nearly free. Together they need the four entries twice.
`INV` shares one of them by polarity (`(R1,_)` is an exit and an append)
and pays for the rest with `E0 E1 A W`. With one spare state the sharing
would have to cover all four. Ways tried, all by hand, each to the entry
that breaks it:

- **Queue in `0 1`** (crossed free by `R0 R1`): nothing returns over it
  but `Q`, and nothing converts a cell to a front form but `Q`. One state,
  two jobs of 3 entries each. [dead]
- **Queue in `{0, x}`, zeros as tape `0`**: a 0 at the front is garbage (no
  run consumed) unless `Q` turns it into a closed marker `_` on moving on
  (`(R1,_) -> 0 R Q`, `(Q,0) (Q,x) (Q,_)`). With `(R0,_)` nothing,
  `(R0,x) (R1,x)` the open cases and `(L0,x)` the return, that is 18
  entries and no crosser; `(L1,x)` and `(Q,1)` are left and neither state
  can cross. [dead; `Z18` below is this table]
- **Zeros as holes** (unread 0 = `_`, unread 1 = `x`): all four cases free
  and moving on is `(R1,_) -> 0 L L0`, no conversion at all. But a hole
  stops `L0` (the register's turn) and `R0`, so both crossing and return
  need a state with entries on `x` and `_` in each direction, and the far
  end is not marked. [dead]
- **Far-end gate** (a marker at the append end says open or closed, as the
  `o` of the `(2, 14)`): the four cases are free there too, but moving on
  is then a trip back to the front, and "return" and "return and move on"
  are two returners. [dead]
- **Reversed queue** (read at the far end, tape end recedes, no garbage):
  the cell is read by stepping back from the blank, and the only state that
  can step back without acting is `L0`, which has to pass `x` on every
  sweep. Both commands would go through `Q`. [dead]
- **The carry as a reader** (front cell in `0 1`, garbage `x`, the sweep
  starts on it): the command comes out as program bit xor cell, for no
  entry. But the slot is rewritten with that value, so the program is
  inverted wherever a 1 was current. A different system, with no reduction
  in sight. [open as a system; dead as a recut]
- **`L1` as a detector** (unread 1 = tape `1`, zeros holes, garbage `x`):
  the `R` state stops at the hole of a pair `1 _`, and on the way back
  `L0` becomes `L1` on the `1` and `(L1,x)` knows the cell was open. One
  entry, but the command has gone by then, and holes block the return as
  above. [dead]

Systems that would need one kind of append only were looked at and are all
counters or drains: pairs only; pairs with zeros free; a 1 whose open time
is one command; Grill Tag on pairs with even appendants (which is cyclic tag
with appendants `1^n 0` and needs the same two crossers). The single 0 of a
grill is what moves a 1 from one parity of runs to the other, and every
system found that keeps that has two things to append under two conditions.

## 3. `G74`: Grill Tag on four symbols, as a measure [ran]

`../scripts/grill/sys-54/g74.py`. Seven states, four symbols, 23
instructions and the halt, four entries of 28 unused. Not a candidate for
anything; `(6, 4)` is universal already. It is what the design of section 2
(second item) costs when the two crossers are added.

    0RC1LA2LB3LA_0RD2LB1LA---_0LA1RC2RC3RF_1RE1RD2RD0LA_---0LA---3RG_3LA1RF---3RF_1LA1RG---3RG

Symbols `_ 0 1 x`, states `L0 L1 R0 R1 Q C D`. Tape `_ GER 0^k F unread _`.
Queue in skip coding (`x` is the pair `1 0`, `0` is a 0). The current cell
is `_` when it is a 0 and stays `x` when it is a pair. Run `n` is `0^n 1`.

| entries | job |
|---|---|
| 10 | register, reversed |
| `(L0,x)` | return over the queue into the sweep |
| `(R0,_)`, `(R1,_) -> 0 R Q` | closed: nothing; move on |
| `(Q,0) -> _`, `(Q,x) -> x R D`, `(Q,_)` halt | convert the next cell; a pair gets its grill's 0 at once |
| `(R0,x) -> x R C`, `(R1,x) -> _ L L0` | open: append a pair; the pair's 0 becomes the current cell |
| `C` on `0 x _` | cross, append `x` |
| `D` on `0 x _` | cross, append `0` |

One thing here is new against the other lanes: **the grill is appended in
Grill Tag's own order**, its 0 first, by the state that has just read the
cell. So there is no lag cell, and the halt is the plain one (`Q` finds no
next cell).

Test: 9 edge cases and 391 random programs of weight `2^e` (1 to 9 runs)
on spaced words of 0 to 11 cells; 270 halt in both, 130 run on for 120
Grill Tag steps and agree at every run; 17,972 runs compared. Passed on the
first run.

Count: 24, the same as `INV` on three symbols. The fourth symbol removes
`E0 E1 W` (9 entries) and costs the conversion (3), the return (1), the two
open cases (2) and a crosser of its own for each append (6 where `INV` has
`A` and half of `E1`). `(5, 4)` has 20.

## 4. Two `(5, 4)` tables on the bench: `Z18` and `PF20` [ran]

`../scripts/grill/sys-54/z54.py`, with a runner of its own that compares
the queue on the tape with a model of the system at every command (at each
turn of the sweep). Queue as in `G74` but one tape cell a bit (`x` a 1, `0`
a 0); the current cell is `_` (closed) or `x` (open).

**`Z18`**, 17 instructions and the halt, two entries undefined:

    0RC1LA2LB3LA_0RD2LB1LA---_0LA1RC2RC3LA_1RE1RD2RD1RE_---0LA---3LA

(in this string `---` is the halt at `(Q,_)` and the two undefined entries
`(L1,x)`, `(Q,1)`). It is `G74` without `C` and `D`: it reads, moves on at
every command 1 and halts when no cell is left, and appends nothing. 300
random systems (command strings of 1 to 16, words of 1 to 9 cells): 254
halt where the model does, 46 agree for 60 commands. So reading, moving on
and the halt fit `(5, 4)` with two entries over, `(L1,x)` and `(Q,1)`, and
neither of those states can cross a queue.

**`PF20`**, all 20 entries placed, 18 reached, no halt:

    0RC1LA2LB3LA_0RD2LB1LA3LB_0LA1RC2RC1RE_1RE1RD2RD3RD_3LA0LA---3LA

The one crosser the cell has room for is `R1` itself: `(R1,x)` passes, so
`R1` flies from the register to the far end, where `(R1,_) -> 0 R Q` and
`(Q,_) -> x L L0` append the pair `0 1`. The price is that `R1` no longer
stops at an open cell, so the open cell is ended by command 0 instead
(`(R0,x) -> 0 R Q`). A closed cell waits for a 1 and moves on; an open cell
appends `0 1` at every 1 and moves on at a 0: the two kinds of cell read
the command string the opposite way round. 300 random systems agree with
that model for 60 commands each. It is a counter: every append is the same
block.

## 5. Why not: the account

**The count.** Reversed register 10; return over the queue 1; the closed
cell's two cases 2; converting the next cell and the halt 3; the open
cell's two cases 2; a crosser for each of the two appends 3 + 3. That is
24 (`G74`, seven states), and the same on three symbols (`INV`). `(5, 4)`
holds 20. `Z18` is the 18 that fit; what is missing is both crossers, six
entries, against two free ones in states that cannot cross.

**Why a change of system does not close it.** Three facts, the first one
about systems and the other two about this cell.

1. *One kind of append is a counter, unless crossings rewrite the queue.*
   If every append writes the same block `U` and a crossing leaves the
   queue as it is, the queue is `U^K` once the start word has gone, and
   the table is a finite control (program phase, offset in `U`, open or
   closed) with one counter `K` that it changes by bounded steps and tests
   for zero. Halting of such a machine is decidable. This covers every
   table in an open cell so far: `T45a`, `T45b`, `D45`, `PF20`. The
   `(2, 14)` has one append and is universal because its crossings invert
   the word; that needs a crosser with free entries on both queue symbols,
   and here the register states have them on `x` alone. What they can do
   to an `x` in passing is one-way: erase it, or flip their own state.
   Erasing every second `x` halves a count and the flip reads its parity;
   with appends of at most two cells a trip, both stay counters. So in
   this cell a universal system has two tape-level appends. [hand]
2. *Each append is a blank entry of a state that has crossed the queue.*
   In `(5, 4)` the states that can arrive at the far end are `R0`, `R1`
   and `Q` (an `L` state arriving there is the register's turn, which is
   `R` one cell on). [hand]
3. *`L0` cannot pass a blank*, and it is the only cheap returner. So a
   blank marker in front of the queue rules out every append while it
   stands. [hand]

The cases, each to its end:

- **`R0` and `R1` both append.** Then no `R` state stops at a blank for
  anything else, so the current cell can only stop them as `x`, and the
  unread cells must be passed free: `0 1`. Nothing returns over `0 1` but
  `Q` (3 entries), and then nothing converts a cell or moves on. [dead]
- **`R1` and `Q` append** (`Q` crossing on two entries of its own, queue in
  `{0, x}`, `(R1,x)` a pass). Then `R1` never stops: command 1 appends
  whatever the cell. What is left, `(R0,x) (R0,_) (L1,x) (Q,1)`, gives
  command 0 one stop at the first `x`. No dependence on the data. [dead]
- **`(R1,_)` does two jobs**, as in `INV`: move on at a closed marker, and
  at the far end the first cell of an append that `Q` completes. The other
  blank entry `(R0,_)` is "nothing" at the marker, so `R0` appends nothing,
  and the second kind of append would have to be `Q` arriving alone. `Q`
  can cross on one symbol and convert on the other (`(Q,x)` pass,
  `(Q,0) -> _`), which makes the queue blocks `x^a 0` with the marker at
  the end of the current block; but then the open cells stand left of a
  blank marker and fact 3 stops every return. With `R1` as the only
  appender it is `PF20`. [dead]

Two mechanisms were found that read for nothing, and both give two
outcomes where a cell needs three (nothing, append, move on):

- **the carry**: a front cell in `0 1` on which the sweep starts makes the
  command "program bit xor cell" (`delay.py` [ran]: `out(t) = out(t - N)
  xor carry(t)` at 25,400 sweeps, `N` = 1 to 64). The slot keeps the new
  value.
- **parity crossing**: `(R0,x) -> x R R1`, `(R1,x) -> x R R0`. The state
  that arrives at the far end is the command xor the parity of the `x` in
  the queue, and with the queue in difference coding (`d_i = w_i xor
  w_(i+1)`, last cell 0) that parity is the first cell of the word. Two
  entries for crossing and reading together. But the two arrivals are
  (command = cell) and (command /= cell), and Grill Tag needs "append" and
  "move on" apart inside the second. [hand]

**What this does not show.** The cases are about the XOR register with
this cell's ten remaining entries, argued by hand; no search was run. They
say nothing about a machine whose program is not a register.

## 5a. One more layout: the register that walks onto the queue [hand] [dead]

Looked at after the account, recorded so that it is not redone. Standard
layout (three register states, sweep toward the queue) with lane 3's
walking sweep turned round: each cell gets the XOR so far *before* it, so
the register moves one cell right a sweep, leaves a leading 0 behind and
ends on the cell after its right end, which is the queue's first cell. The
state there is the command and the symbol is the cell: all four cases for
no entry, no garbage, no carry-back, seven register entries.

Two things break it. The sweep cannot tell a `0 1` queue cell from a
register cell, so the queue has to be in `x` and blank, and then zeros are
holes: nothing crosses or returns (section 2, third item). And it consumes
one cell a command, which is not Grill Tag but cyclic tag with one command
a cell, where a 1 appends one of two fixed blocks. That system does have a
reading: with the blocks `0^m` and `1^m` and each bit written `m` times it
is cyclic tag with every appendant of length exactly `m`. Whether that is
universal, and by what reduction, was not looked at. [open]

## 6. Leads

- **For this cell [speculation].** The carry is the only reader found
  that costs no entry, and it is a different system: the program is a
  delay line that the data writes into. With the whole tape as one
  register (queue in `0 1`, swept from the far end) the machine is the ten
  register entries and the two blank entries, and eight entries are free;
  the state is a polynomial `S` over GF(2), a sweep is `S / (1 + z)`, an
  append is `b + z S`, the command is `S(1)`. Whether a tag system
  compiles into that is not known and would be a research question of its
  own, not a recut.
- **For the other lanes.** `G74` appends the grill in Grill Tag's own
  order: the 0 is written by the state that has just read the cell, before
  the run, so there is no lag cell and the halt is "no next cell". Not
  tried on the `(4, 5)` tables, where the missing pieces are the 0 and the
  halt.
- **`(6, 4)`** is `U` by Neary and Woods. `G74` is seven states. Folding
  `C` and `D` would give a second, kernel-checkable `(6, 4)`; no way was
  found (they differ in one written symbol, and nothing at the far end
  can carry it).

**Ran:** `bench.py` (`INV` reproduced), `g74.py` (400 systems against Grill
Tag), `z54.py` (`Z18` and `PF20`, 300 systems each against their models),
`delay.py`. All under ten seconds. `utmost parse` reads the three strings
as `(7, 4)` with 23 instructions and a halt, `(5, 4)` with 19 and `(5, 4)`
with 17 (it takes an undefined entry for a halt). **By hand only:** sections 1, 2, the
three facts and the cases of section 5, and section 6.
