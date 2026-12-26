# `INV`'s devices at `(4, 5)` and `(5, 4)`

Started 2026-12-25. Third lane on these two cells (20 entries each), after
`recut-4-5-states.md` and `recut-4-5-skip.md`, both of which ended at 22.
This one tries the four devices of `INV` (`recut-few-symbols.md`, sections
4, 5, 7): one tape cell per Grill Tag cell with the late 0; the reversed
layout; polarity chosen so that an exit is an append; halt for nothing.
Scripts: `../scripts/grill/recut-45-inv/`.

Marks: **[ran]** run on the bench here, **[hand]** argued by hand,
**[open]** not settled, **[dead]** a design that broke, with the point where.

**Status (2026-12-25, final): no machine at `(4, 5)` or `(5, 4)`, and no
design under 22 entries.** `INV`'s devices give a new five-state machine,
`P55`, `(5, 5)`, 23 instructions and a halt, which agrees with Grill Tag on
615 systems (section 5); that is two more than the skip lane's `S55`, in a
cell that is already universal. Without its fifth state the same table
fills `(4, 5)` exactly (`D45`, section 6) and is not Grill Tag: it has one
crosser, so every append is the same pair, and it has no halt. Sections 3
and 4 argue by hand that neither cell can be reached on the reversed
layout; section 8 is the account. Stopped after about 40 minutes, when the
structural arguments had closed both cells and the bench had confirmed the
two tables they predict.

## 0. Bench

`bench.py` loads `INV`, its reference trace `want` and the `Design` class.
`python3 bench.py`: `INV` (8, 3), 24 entries, 12 small cases agree [ran].
The comparison for every design below is `INV`'s: at each "move on" the
cells from the current cell to the end are `Q ++ [0]` (current cell a 0) or
`Q ++ [0] ++ (1 0)^n` (a 1), at every Grill Tag step in order.

## 1. First hand pass: what the two cells leave after the register [hand]

Reversed layout, register `L0 L1 R0 R1` on `_ 0 1`: 10 entries in either
cell, so 10 are left for everything else.

- `(4, 5)`, symbols `_ 0 1 a b`: free entries are `(L0,a) (L0,b) (L1,a)
  (L1,b) (R0,_) (R0,a) (R0,b) (R1,_) (R1,a) (R1,b)`.
- `(5, 4)`, symbols `_ 0 1 x`, fifth state `Q`: free are `(L0,x) (L1,x)
  (R0,_) (R0,x) (R1,_) (R1,x)` and `Q`'s four.

`INV` spends 14 beyond the register (exits 2, `E0` 3, `E1` 3, `A` 3, `W` 3).
Four have to go.

Observations so far (none run):

- **"Move on first" makes command 1 independent of the old `c`.** With
  `T = Q` (no lag) and run `n` = `1 0^n`, command 1 is "old `c` becomes
  garbage, the next cell `n` becomes `c`, and if it is a 1 append `0`";
  command 0 is "if `c` is a 1 append `1 0`". That is Grill Tag as it stands.
  The crossings then happen only while `c` is a 1, so the return state
  always meets the same symbol at `c`.
- If `c` is written in symbols the `R` states act on directly (no
  separator, no `E` states), the unread cells must be in other symbols for
  `R0 R1` to cross, and then the next cell has to be converted when it
  becomes `c`: a state `M` with three entries (`0`, `1`, blank = halt).
- If the unread cells are `0 1`, the only left-movers on them are `L0 L1`,
  which XOR: the return needs its own state (`W`, 3). If they are `a b`,
  `L0` returns for 2 but `R0 R1` cannot cross (their `a b` entries are the
  actions at `c`); `L1` can cross (2 free entries) but ends on the turn
  `(L1,_) -> _ R R1` and leaves a hole.
- A `c` that is transparent to `R0` when it is a 1 (so "go and cross" costs
  no entry) leads to a queue in `{0, x}` whose leading cells of one kind are
  invisible; zeros then consume no run. Would need a fact about programs.
  [open, next: read what the translated programs look like]

## 2. Second hand pass: the direct design and what it lacks [hand]

**`D45` (not a machine; a budget).** `(4, 5)`, symbols `_ 0 1 a b`, states
`L0 L1 R0 R1`, tape `_ GER 0^k c unread _`, queue in `a b` (`a` = 0,
`b` = 1), no separator, `INV`'s semantics (run `n` = `0^n 1`, `T = Q ++ [0]`).

| entries | job |
|---|---|
| 10 | register, reversed |
| `(L0,a) (L0,b)` pass left | return; the hand-over is free, `L0` walks on into the sweep |
| `(R0,a) -> a L L0` | command 0, `c` a 0: nothing |
| `(R0,b) -> b R X` | command 0, `c` a 1: cross and append the pair |
| `(R1,a) -> 0 L L0` | command 1, `c` a 0: move on (the next cell is `c` as it stands) |
| `(R1,b) -> 0 R Y` | command 1, `c` a 1: move on, cross, append the late 0 |

That is 16, and the four slots left are `(L1,a) (L1,b) (R0,_) (R1,_)`. They
would have to hold two crossers (`X`, `Y`) and the halt.

**A pair for four entries: `L1` as crosser, with the hole filled from the
right.** `(L1,a) (L1,b)` pass right; at the far blank `p` the register's own
turn `(L1,_) -> _ R R1` steps over it; `(R1,_) -> y L R0` writes at `p+1`;
`(R0,_) -> z L L0` fills `p`; `L0` returns. So `X = L1` appends two cells
`z y` and uses exactly the four free slots. Nothing is left for the single
late 0 or the halt. [hand]

Why the single cell is the problem, as in the skip lane (its obstacle 1) but
now with a sharper form: in `(4, 5)` on this layout **the only state that
can move right over `a b` without acting is `L1`, and `L1` at a blank is the
register's turn, so every append is the same two cells.** Appends that are
all the same carry no information unless the crossing rewrites the queue
(inversion, as in the `(2, 14)` itself).

Ideas looked at and dropped by hand:
- `c` open as a blank (so `R0` "passes" via `(R0,_)`, as an `INV` exit):
  works for `R0`, costs a conversion state `M` (3) for the next cell and a
  return state. 7 states x 4 symbols, 23 entries. [dead for five states]
- unread cells in `{0, x}` so that `L0` returns for one entry and the `R`
  states pass `0` free: then the `R` states cannot stop at a closed `c`
  unless it is a third form, and converting to it is `M` again.
- appending left of the register (the sweep's turn as the append): the
  appended cells are trailing register cells, which integrate the stream.
- standard layout (sweep toward the word, 7 entries): garbage lies between
  register and `c`; as register cells it integrates, as blanks it stops `L`.

Next: inversion on the `L1` crossing (every trip inverts the old queue and
appends a constant), on the bench.

## 3. `(4, 5)` on the reversed layout: a structural dead end [hand] [dead]

With four states all of them are register states, and their entries on
`0 1` are fixed (`L0 L1` XOR leftward, `R0 R1` pass rightward). So:

1. No state can read a `0` or `1` and do anything else. A queue cell that
   has to be read (converted when it becomes `c`, or acted on) is `a` or
   `b`. So the whole queue is in `a b` and `c` is in the same form.
2. `R0` at a closed `c` has to end in `L0` moving left (the sweep must start
   with XOR 0), and so does the end of every trip. So the one state that
   moves left over `a b` is `L0`, and the one state left that can move right
   over `a b` without acting is `L1`.
3. `L1` at the far blank is the register's turn: `_ R R1`, then `(R1,_)`
   writes at `p+1` and some blank entry fills `p`. Every trip appends the
   same two cells.
4. A system whose appends are all one block is a counter: the word is a
   count of blocks. It cannot be Grill Tag, where a grill has odd length
   and the single `0` is what shifts the alignment of ones against runs.
5. Letting the crossing rewrite the queue (inversion, as the `(2, 14)`
   does) gives alternating pairs `aa bb aa` (a doubled grill) at best; the
   old part of the queue is then inverted an odd number of times per grill
   and nothing can do the extra inversion without appending.

So the brief's question (how the carry-back state can tell `c` from the
rest and still cross) has, in `(4, 5)`, the answer "it cannot, and nothing
else can append one cell". Not run; the argument is about which entries
exist.

## 4. `(5, 4)` on the reversed layout: case analysis [hand] [dead]

Symbols `_ 0 1 x`, fifth state `Q` (4 entries), plus `(L0,x) (L1,x) (R0,x)
(R1,x) (R0,_) (R1,_)`. By the form of the unread cells:

- **Unread in `0 1`.** `R0 R1` cross free, but the return over `1` needs
  `Q` (3 entries). Then nothing can read a `0`/`1` cell, so the next cell
  cannot be converted to a form the `R` states stop at, and reading `c` as
  it stands needs `INV`'s separator and `E` states.
- **Unread in `{0, x}`.** `L0` returns for one entry. If `c` has the same
  form, a `c` that is `0` does not stop the `R` states, so a blank separator
  and a reader on `0` are needed; the reader can only be `Q`, which has two
  entries on `0 x` for four cases of (command, `c`). If `R0` stays `R0`
  past the separator (open `c` = `0` is the free "go and cross") it bounces
  on the first unread `x`, which under spacing is the next cell.
  If `c` has another form, `Q` is the converter (`0`, `x`, blank) and the
  crossers must be `R0 R1`, whose `x` entries then cannot be the stop at
  `c`.
- **Unread in `{1, x}`**: `L0` cannot pass `1`, `Q` returns, no reader.

What all cases share: the alphabet is too small for "stop at `c`", "pass
the unread cells" and "be read when it becomes `c`" to be three different
properties of two cell values, and one spare state cannot be both the
return and the reader.

## 5. `P55`: the direct design with five states [ran]

`../scripts/grill/recut-45-inv/p55.py`. `(5, 5)`, 23 instructions and one
halt, `(Q,1)` unused. Already a universal cell; built to see the devices
run outside three symbols and to have a five-state count.

    0RC1LA2LB3LA4LA_0RD2LB1LA3RB4RB_0LA1RC2RC3LA4RB_4LE1RD2RD1LA1RE_3LA------3RE4RE

Symbols `_ 0 1 a b` (`a` = 0, `b` = 1), states `L0 L1 R0 R1 Q`. Tape
`_ GER 0^k c unread _`, no separator, **no lag** (the tape queue is Grill
Tag's queue). Run `n` = `0^n 1`; a 1 gets `(0 1)^n 0`, which is the grill
`0 (1 0)^n` bracketed the other way, so no late cell is needed.

| entries | job |
|---|---|
| 10 | register |
| `(L0,a) (L0,b)` | return; walks on into the sweep |
| `(R0,a) -> a L L0` | command 0, closed: nothing |
| `(R0,b) -> b R L1` | command 0, open: cross as `L1`, append `0 1` |
| `(R1,a) -> 0 L L0` | command 1, closed: move on |
| `(R1,b) -> 0 R Q` | command 1, open: move on, cross as `Q`, append `0` |
| `(L1,a) (L1,b)` pass right | the pair's crosser: `L1`'s two spare entries |
| `(R1,_) -> b L Q` | after the turn `(L1,_)` stepped over the far blank: the 1 of the pair |
| `(Q,_) -> a L L0` | fills the hole (the 0 of the pair); also `Q`'s own append |
| `(Q,a) (Q,b)` pass right | crosser for the single 0 |
| `(R0,_) -> _ L L0` | queue empty, command 0: wait for a command 1 |
| `(Q,0)` halt | queue empty, command 1: `R1` wrote past the garbage and `Q` lands on it |

14 small cases agree with Grill Tag at every move, halting and not, two of
them on words that are not spaced; it passed on the first run. The encoder
puts one garbage `0` in front of the queue so that the halt is always
`(Q,0)`.

**What carried over from `INV` and what did not.**
- Device 1 (the current cell is its own gate, command 1 is always "move
  on") and device 2 (reversed layout, free garbage) carry over whole, and
  with the queue in its own symbols the separator and both `E` states go:
  the four cases of (command, `c`) are four entries of `R0 R1`.
- Device 3 (an exit that doubles as an append) has no counterpart: with no
  separator there is no exit. Its place is taken by `L1`'s spare entries
  and the register's turn at the far blank, which give the pair for four
  entries, two of them (`(R1,_)`, `(Q,_)`) blank entries that would be
  needed anyway.
- Device 4 (halt for nothing) carries over in another form: `(Q,0)` is
  reached only when `R1` finds no cell. But `(R0,_)` then has to be spent
  on "nothing", so the halt costs two slots.

Count against the skip lane's `S55` (21 instructions and the halt): `P55`
is two more. The direct design is not cheaper in five states; it is a
different way to the same place.

**Test of `P55` [ran].** `../scripts/grill/recut-45-inv/test.py`, 2.5 s, with
an interpreter of its own that runs the string. `cargo run --release -q --
parse` accepts it: `states=5 symbols=5 active_instructions=23
has_halt=true`, canonical form equal. 15 edge cases (empty word, weight 1,
16 runs, words that are not spaced): all agree, 7 halt. 300 random programs
of 1 to 9 runs on spaced words of 0 to 11 cells: 157 halt in both, 143 run
on for 120 Grill Tag steps, 18,602 moves compared. 300 more on arbitrary
words: 132 halt, 168 run on, 21,949 moves. Weights 1 to 32. Three long
programs (30, 100, 400 runs). Every halt is at `(Q, 0)`. It takes every
word and every program whose weight `sum (n_i + 1)` is a power of two; it
needs no other fact about programs (a command 1 always comes, since every
run ends in one).

## 6. `D45`: `P55` without `Q`, all 20 entries of `(4, 5)` [ran] [dead]

`../scripts/grill/recut-45-inv/d45.py`.

    0RC1LA2LB3LA4LA_0RD2LB1LA3RB4RB_3LA1RC2RC3LA4RB_4LC1RD2RD1LA1LA

`parse`: 4 states, 5 symbols, 20 instructions, **no halt**. `(R0,_)` fills
the hole, `(R1,b)` only moves on. On 7 small cases it agrees move for move
with the system "a 1 read at run `n` appends `(0 1)^n`, a 0 appends
nothing", which is a counter and not Grill Tag (section 3, point 4). It is
here as the measure of the gap: what `(4, 5)` lacks on this design is the
single `0` (a second crosser, three entries) and the halt (one or two),
against no slot to spare. The skip lane's `T45b` lacks one crosser against
one spare slot, so this design is further from the cell than that one.

## 7. Other things looked at [hand, one probe run]

- **Holes.** A 1 as a blank inside the queue (spaced words never have two
  together, so two blanks are the end). `L1` steps over a hole by the
  register's turn for nothing, but lands as `R1` on the next cell, where
  `R1`'s entry is the action at `c`; `L0` does the same into `R0`'s
  "nothing" and loops. [dead]
- **Mode at the far end** (as the `(2, 14)`'s trailing `o`): `R0` always
  crosses and the far end says whether to append. The `R` states cannot
  tell a `0` from a `1` there, and a marker in `a b` is a queue cell. [dead]
- **Inversion with the pair** (section 3, point 5), worked a little
  further: if every 1 read inverts the unread part an odd number of times,
  the tape holds the queue in integral coding and a grill is "a copy of the
  last cell, then `n` doubled cells that alternate". The doubled cells are
  what `L1` writes; the copy is again a single cell by a second kind of
  trip, and the count of trips has to be odd whatever `n` is. [dead]
- **Queue reversed** (read at the far end, append next to the register, no
  garbage at all): the far cell is read by `L0 L1` after `(R,_)` steps
  back, which uses up the only left-movers on `a b`; nothing returns.
  [dead]
- **A register that walks.** `walk.py` [ran]: if each sweep entry writes
  the XOR so far before the cell instead of after, and the turn writes the
  last bit on the blank, the register moves one cell left a sweep, keeps
  its contents and its command stream (checked for 1 to 16 commands, three
  periods each), and leaves a `0` behind. Same six entries. On this layout
  it walks away from the queue, so it changes nothing here; walking toward
  the queue would absorb consumed cells, but it moves once a command and
  the queue's front moves once a run. Recorded because it is free and I
  have not seen it in the other notes.
- **`(3, 7)`** (`3x8.md`, section 7: one entry short, the halt). The pair
  trick does not help there (the appends are already one entry each under
  `mu`), and "halt for nothing" needs an entry that only an empty queue
  reaches; in the 21-entry table the empty dequeue lands `L` on a blank,
  the register's turn, and every other entry is in ordinary use. Not
  pursued. [open]

## 8. Why not: the account

**Smallest machines that pass a bench.**

| states | machine | cell | entries | where |
|---|---|---|---|---|
| 4 | `M46`, `RV46` | `(4, 6)` | 22 instructions + halt | first lane (`recut-4-5-states.md`, 6 and 9); none new here |
| 5 | `S55` | `(5, 5)` | 21 + halt | skip lane (`recut-4-5-skip.md`, 6) |
| 5 | `P55` | `(5, 5)` | 23 + halt | here, section 5 |

Tables in the open cell that are not Grill Tag: `T45b` (skip lane) and
`D45` (here), both `(4, 5)` with all 20 slots.

A remark on the first row: `M46` and `RV46` take programs whose command
string `sum (2 n_i + 2)` has length `2^m`, which is the same condition as
weight `sum (n_i + 1)` a power of two. That is what `SpacedGrillWitness`
now supplies, so the "change to the bridge" the first lane was waiting for
exists. `(4, 6)` is `U` by Rogozhin and not kernel-checked; either machine
is a candidate for it. Not checked here beyond the arithmetic.

**Which jobs could not share entries.**

1. **Stopping at `c`, passing the unread cells, and being readable when a
   cell becomes `c`.** `INV` buys the first two with a separator and two
   `E` states, and the third by reading `c` as it stands. With five symbols
   the queue can have its own pair of symbols and the `R` states act at `c`
   directly: the separator, the exits and both `E` states go (8 entries
   become 4). But then the `R` states are no longer crossers, which was
   the point of `INV`'s device 3. With four symbols there is one spare
   symbol for two cell values, and every way of using it fails one of the
   three properties (section 4).
2. **The two appends.** In four states the only state that moves right over
   the queue without acting is `L1`, on its two spare entries, and it ends
   on the register's turn, which fixes what it appends: one pair. The pair
   costs four entries and no state, which is the one saving found here. The
   single `0` that ends a grill needs a second crosser, and a second
   crosser is a fifth state (three entries). This is the skip lane's first
   obstacle again; `INV` gets round it only because its queue is in the
   register's symbols.
3. **The return.** A queue in `0 1` is crossed free by `R0 R1` but can be
   walked leftward only by `L0 L1`, which XOR it. So with four states the
   queue cannot be in `0 1`, and with five the spare state is the return
   and nothing else.
4. **Halt and "nothing".** With no separator, an empty queue shows as a
   blank where `c` should be, and both commands can arrive there. One of
   `(R0,_)`, `(R1,_)` is an append entry, so the halt is one step later
   (`(Q,0)` in `P55`) and the other blank entry is spent on waiting: two
   slots where `INV` spends one.

In entries: register 10, return 2, the four cases at `c` 4, pair 4, single
`0` 3, empty queue 2: 25 slots, 24 used in `P55`. `(4, 5)` and `(5, 4)`
hold 20. The reversed register is half the cell by itself; the standard
register (7) was the skip lane's ground and ends at 22.

**What would change this.** A second kind of append that needs no second
crosser. The only candidates seen: a universal system whose appends are
all one block (then `D45`'s 20 entries would be nearly enough, with one
slot still to find for the halt), or a way to make the far end of the
queue tell the two apart that the four register states can read.

**Ran:** `bench.py` (`INV` reproduced), `p55.py` (14 small cases),
`test.py` (615 systems and three long programs, 2.5 s; `cargo parse` on
the string), `d45.py` (7 cases against the pairs-only system; `cargo
parse`), `walk.py`. **By hand only:** sections 1 to 4, 7 (but `walk.py`)
and the four points above; in particular the two impossibility arguments
were not checked by any search, and they are about this layout, not about
the cells.
