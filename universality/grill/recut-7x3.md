# Recut for `(7, 3)`: design lane, 2026-12-26

Notes of a design lane, appended as it goes. Goal: a standard universal
machine with 7 states and 3 symbols (20 instructions and a reachable halt),
or the exact reason the last entry cannot be saved.

Marks: **[hand]** reasoned, **[ran]** run here, **[open]** not settled.

**Status at the end of the lane: no machine.** The lowest count reached is
`FOLD`'s own: 21 instructions and no halt, one entry short. What the lane
adds:

- The halt needs no look and no machinery (3.3, 4.1): nothing in normal
  operation reads the cells left of the register, and once the word is
  empty `W` runs out past the register's left blank. So the missing thing
  is one entry not used before the word empties, anywhere in the table.
- That entry is not there (3.1, 3.2, 6.4, by hand): every system that is
  not a counter needs two events at the far end, each a blank entry of
  `E0` or `E1`; the cell needs the other four; the way back three; the
  register and its exits twelve. 21.
- Probes (4.2, 4.3): no table within one change of `FOLD` (any entry
  taken out), or two changes among the 11 free entries, agrees with
  Grill Tag while leaving an entry unread. 17,220 and 832,095 tables.
- A front that is one entry cheaper exists (6.2, run), but it forces one
  product, and one product is a counter (6.1).

Later sections correct earlier ones: 6.1 corrects 5.2.

Inputs:

- `INV`, the `(8, 3)` of `../8x3.md`.
- `FOLD`: the 21-entry table with no halt of `../after-2x13.md` section 3,
  which is the fold of haskallcurry/UTMs commit ce066ef (reverted). Theirs,
  unfinished; used here as an input. (These notes were committed at a9's
  word on 2026-12-26.)

      0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_0LF1RD2LG_2LG0RC0LA_0LA1LG2LG

Scripts: `../scripts/grill/recut-7x3/`.

## 0. Log

- (start) Read `AGENTS.md`, `8x3.md`, `after-2x13.md`, the search log
  `recut-few-symbols.md`.
- **Bench [ran].** `bench.py`: a table string against Grill Tag at every
  run boundary (the rest after each command 1), with the set of entries
  used. `python3 bench.py`, 3 s, 600 random systems of weight up to 32,
  half on spaced words and half on any word:
  - `INV`: 422 halt with the reference and 178 run on, all agree, 24 of 24
    entries used.
  - `FOLD`: agrees on all 600 up to the run that empties the word, all 21
    entries used before that; then runs on (no halt entry).

## 1. First pass over the brief's leads [hand, nothing run yet]

Reading `FOLD` entry by entry. The register takes 10 entries that no
design on this layout can touch (`L0 L1` on all three symbols, `R0 R1` on
`0 1`). The other 11 are free in form: the two exits `(R0,_)`, `(R1,_)` and
the nine entries of `E0 E1 W`. `FOLD` uses all 11; a machine needs 10 and
the halt.

- **Where a look can go.** For the empty queue to be noticed, some state
  must read the cell after `c` when `E1` moves on. `(E1,1) = _ R Q`:
  `Q = W` is `INV`'s look (no side effect on a cell that is there).
  `Q = E0` appends a pair when the next cell is open (a 1 would then
  always append at least one pair, so no 1 can die: not Grill Tag for any
  program). `Q = R0, R1, L0, L1` append at every move. So the look is
  `W`'s.
- **What the look does in `FOLD`** with `(E1,1) = _ R W` and an empty
  queue: `(W,_)` one cell early, `(L0,_)` turns on the new separator,
  `(R0,_)`, `(E0,_)` steps back, `(E1,_)` writes a `1`, `(W,_)`: the late 0
  is written again and the machine is at rest on the queue `[0]`. Five
  entries in the chain, all with a job elsewhere. In `INV` the chain ended
  at `(E0,_)` because `R0` never crossed the queue.
- **Inversion at each crossing (ais523).** The only crosser that can
  invert for nothing is `W` (the `R` entries are the register's carry and
  must leave garbage alone). `W` passes `c` on every return, so the gate
  flips with each append; a gate that survives needs a mark outside the
  queue, which is what the 10 word symbols of the `(2, 14)` are. Not
  followed further.
- **One cell for `1 0` (mu), close in place.** New observation: with `X`
  (the pair) as tape `1` and `Y` as tape `0`, `(E1,1) = 0 L E1` and
  `(E1,0) = _ L L0` close an open cell in place and put the separator
  back, and the second entry is also the move from a closed cell. But
  closing and appending the late `Y` are then one command and two trips.
  [dead as it stands]

## 2. Second pass: where an entry could come from [hand]

Written after about an hour of hand analysis with no machine. Each line is
a variant followed to the entry that breaks it. None was run: each breaks
before a table exists.

**The far end.** Every crossing is by `R0` or `R1` (their pass entries are
the register's), so it ends with the exit entry on the first blank `h` and
`E0` or `E1` on the blank `h+1`. `R1` leaves the garbage symbol on `h`;
`R0` leaves a hole. A hole has to be filled before `W` passes it, and the
only way in from `h+1` is a step back into a state whose blank entry
writes and goes left. So two kinds of far-end trip cost both `(E0,_)` and
`(E1,_)`, which is `FOLD`. Tried and dead: `(E0,_) = 1 L Z` for every `Z`
(with `Z = R1` the hole is filled but `E1` then reads the written cell as
a current cell; `Z = L0, L1` turn on the hole and run right); a guard cell
one past the hole (a pair trip would have to rewrite the guard two cells
on and come back over a hole); the single written on `h+1` with the hole
left for the next trip.

**One kind of trip is not enough.** Pair trips only give `(0 1)^k`: no odd
shift, the unary system. A grill has an odd cell in every lag
(`(0 1)^n 1`, `1 (0 1)^n`, `1 (1 0)^n`).

**The first step of the return.** `(E1,_) = 1 L V` with `V` a state that
passes a cell and halts on a blank would tell the empty queue apart: the
cell left of `E1`'s write is `0` on a pair trip, `1` on a single trip and
blank when the queue was empty. `V = E0` passes the closed symbol only
(`(E0,1) = 1 L W`), and the pair trip shows it the open symbol that `R1`
has just written, which is the garbage symbol by `INV`'s own device. `V`
cannot be `E0`, and no other state passes anything leftward but `W`.

**Looks that cost nothing.** `(E1,1) = _ R L0`: `L0` reads the next cell
without changing it, turns on the new separator and crosses as `R0` or
`R1` according to the cell. A look that carries the bit to the far end
for no entry. But both trips then happen on every move: with closed `1`
the move onto a closed cell appends a pair; with closed `0` (plain bits)
the `R0` trip has to be a no-op, which takes `(E0,_)` and a non-writing
`(E1,_)`, and nothing is left that writes a `1`. Difference coding
(`recut-few-symbols.md` section 5) dies at the same place.
`(E0,1) = 1 R W`: a bounce that looks at the next cell with `W`; on a
blank it turns `L0` onto `c` and makes a fake command 1.

**The separator as the gate** (no blank before an open cell, so that
commands fly to the far end and `(E0,o)`, `(E1,o)` are never read: two
entries saved). `W` then has nowhere to stop on the way back, and a sweep
started from the far end writes the queue's parity into the garbage.

**`E0` and `W` in one state** (they agree on the closed symbol and on
nothing else needed): the return meets an open cell inside the queue and
crosses again, for ever.

**Closed current cell as a blank** (then `(E0,1)`, `(E1,1)` are never read
at `c`): the blank entries of `E0 E1` become cell entries, and they are
the far-end entries.

**Other layouts.** Register swept toward the word (9 entries, not 12):
the 3 entries saved go on garbage and on crossers that are no longer free
(`recut-few-symbols.md` section 2, recounted: 15 and the halt against
14). Append end next to the register with a creeping register (the
shifting sweep `L_s` on `v`: write `s`, go to `L_(s xor v)`, turn writes
`s`: same six entries, the register moves one cell away a command and
leaves a zero): appending needs no trip, but the gate is then at the far
end and a move has to bring one bit back, which takes two return states.
The two-state register (blank as `q`): the queue cannot be crossed by
register states and garbage is not free.

**Inversion by a crosser of its own** (ais523, with `INV`'s `A` inverting
and launched from the cell after `c` so that the gate is spared):
`2n + 1` trips give the grill exactly and leave the old queue inverted an
odd number of times; `2n + 2` give pairs. The even count needs "invert
and do not append", a second kind of far end again, and `A` costs three
entries where the `R` crossers cost none.

So far: on this layout the 11 free entries are 2 exits, 4 cell entries,
2 far-end entries, 3 of `W`, and the halt would be a twelfth.

## 3. Third pass: the far end counted out, and two things that are new [hand]

A long stretch of hand analysis, written down at its end (too late by the
rule of this file; the content of section 2 and this one is what it
produced).

**3.1 Every product of a crossing.** With the crossers `R0 R1` the far
end is four entries: the two exits and `(E0,_)`, `(E1,_)`. `R1` writes
the garbage symbol `0` on the first blank `h`; `R0` leaves `h` blank.
What each choice appends (polarity of `INV`: `0` open, `1` closed,
`(E0,1) = 1 L W`):

| `(E1,_)` | `(E0,_)` | `R1` trip | `R0` trip |
|---|---|---|---|
| `1 L W` | `_ L E1` | `0 1` | `1` (this is `FOLD`) |
| `1 L W` | `0 L E1` | `0 1` | `1 0` |
| `1 L W` | `1 L E0` | `0 1` | `1 1` (see below) |
| `1 L W` | `_ L E0` | `0 1` | nothing, and it comes back |
| `0 L W` | `_ L E1` | `0 0` | `0` |
| `0 L W` | `1 L E1` | `0 0` | `0 1` |
| `_ L W` | `1 L E0` | `0` | `1 1` |
| `_ L W` | `_ L E0` or `_ L E1` | `0` | nothing |

`(E0,_) = a L E0` is a device not in the earlier logs: `E0` walks back
over the blanks writing `a`, and leaves the far end by its own bounce
entry on the last cell of the queue, which is always a closed `1`. It
gives a crossing that does nothing for one entry, or a double cell.

A grill needs a product of odd length next to the pair, and the only odd
products are single cells. A single of the garbage symbol (`_ L W`)
leaves no entry that writes the other symbol. A single of the other
symbol needs the head on `h` from the right, which is the step back. So
two kinds of trip take both blank entries of `E0 E1` whatever the
polarity. With `R1` alone crossing, `(E0,_)` is free and there is one
kind of trip (`INV` without its `A`: 20 instructions and a halt, running
the pairs-only system, whose halting is decidable: once the first zeros
are gone the word is `X^k` and the pointer does not depend on the data).

`R0` trip `1 1` with the pair `0 1` (third row) is the system "a 1
appends `0 0 (1 0)^n`". Every unit then takes two runs, so only every
second run counts, and it is cyclic tag with appendants `0 1^n` and one
step a cell: the BIX subset the wiki leaves open (`system-4x5.md`
section 1). Not a way round.

**3.2 The count.** The 11 free entries of this layout, for Grill Tag:

| job | entries | why it cannot share |
|---|---|---|
| exits | 2 | the state after an exit has to know the command |
| cell entries `(E0,o) (E0,k) (E1,o) (E1,k)` | 4 | four actions; each pair `(command, cell)` occurs on translated programs (zeros are read at live runs, ones at runs of 0) |
| far end `(E0,_) (E1,_)` | 2 | 3.1 |
| return `W` | 3 | it passes both symbols and stops on the separator; no other state goes left without changing cells |

That is 11, all instructions, which is `FOLD`. The halt is a twelfth.
This is an argument by cases over the designs I could think of, not a
proof.

**3.3 The halt need not be looked for (new, and it changes what is
missing).** Two facts:

- The witness asks only for "halts if and only if" (`UniformUTMWitness`),
  so what the machine does after the word is empty is free as long as it
  ends in the halt.
- In normal operation nothing ever reads a cell left of the register's
  left blank: `L0 L1` turn on it. Those cells can hold anything.

In `FOLD` as it stands (no look), after the queue empties the next
command writes on the new separator and `W` runs left over garbage and
register, passes the left blank and puts `L0` on the cell beyond it. From
there the machine is driven by whatever was put on those cells. With the
tape blank there it is the cycle of period four that the reverted commit
describes: `(W,_) (L0,_) (R0,_) (E0,r)` with `r` the register's top cell.
So a table needs no look and no dedicated chain: it needs **one entry
that is not used before the word empties**, and a pattern left of the
register that steers the run into it. `FOLD` uses all 21 before the word
empties, so the missing thing is exactly one entry of saving anywhere in
the table, register included. Not run, because no table with 20 used
entries exists to try it on.

**3.4 More dead variants** (each to its breaking entry):

- `R0`'s exit into an `L` state (`(R0,_) = _ R L0`: the `L` state reads
  `c` for nothing and its turn on the separator launches the crosser
  `R_c`, so `E0` would not be needed at all). At the far end the same
  exit puts `L0` on a blank, which turns right, for ever.
- `R1`'s exit or `R0`'s exit to the left (`E` then lands on the garbage
  cell at the separator and on the last cell at the far end, so it can
  tell the two apart without a blank entry): `E` no longer sees `c`.
- Closed current cell as a blank, open as a blank, a two-cell separator:
  the blank entries of `E0 E1` are far-end entries (3.1).
- `W`'s exit writing garbage (`(W,_) = 0 L L0`, exits both keeping the
  separator): a return to an open cell eats the separator.
- The shifting sweep's turn (`(L0,_) = 0 R R0`) as the maker of garbage
  on a move: it launches a command 0 on the next cell, an extra pair on
  every arrival at an open cell.
- One cell for `1 0` with the close in place (`(E1,1) = 0 L E1`,
  `(E1,0) = _ L L0`, plain bits): `E1` has no trip left, so an open cell
  has one kind of trip.
- Runs of one parity: the grill is odd for every `n`. Even runs with a
  cell that toggles between two forms at each command need a blank form,
  which collides with the far end again.
- Halving the program (even runs are all 0 in a translated program, so a
  command 1 could stand for two cells): the second cell needs two more
  looking states.
- `W` inverting on the way back: the gate is the first cell it passes.
- The queue turned round (append end at the register): either the
  carriers stop at the append end and something has to cross to `c` in a
  state of its own, or there is no blank there and nothing finds the
  append point.

## 4. Probes [ran]

`scripts/grill/recut-7x3/probe.py` (2 s) and `probe2.py`.

**4.1 After the word empties.** 400 random small systems, 233 with a
reference that halts. `FOLD` run to the run that empties the word, then
4,000 steps more, tape blank outside the layout. In all 233 the head
passes the register's left blank, in `L0` (that is `W` arriving there).
107 then cycle with period four through `(W,_) (L0,_) (R0,_) (E0,1)`, as
3.3 says; 126 do not cycle in 4,000 steps and the tape grows (top
register cell `0`: `E0` launches a pair trip from inside the register).
So the claim of 3.3 holds: after the last command the machine is in the
hands of whatever is left of the register.

**4.2 One change does not free an entry.** For every entry `h` of `FOLD`
(21) and every single other entry (20) set to each of its 41 other
values: 17,220 tables, each run in `INV`'s layout on 14 small systems.
A table passes if it agrees with Grill Tag at every run up to the one
that empties the word and never reads `h`. Two observers: rests
(`probe.py`) and turns at the left blank with the late 0 optional
(`probe2.py single`). **None passes**, and no entry of `FOLD` is unused
before the word empties on these 14 systems. This checks the hand claim
for this tape code, this register and one change; it is not a search for
a machine and says nothing about other layouts.

## 5. Fourth pass: other systems on the same tape [hand]

With 3.3 the question became "which system runs in 20 entries", so I
went through the systems this tape can run, not only Grill Tag.

**5.1 One product is a counter.** With one crosser the far end costs one
entry and `(E0,_)` is free. The products are `0 1`, `0 0`, `0`. Every
table of this kind I can write has the same defect: every cell and every
product is a whole number of the same unit of runs, so the run at which
a cell is read does not depend on the data. Checked by hand for: pairs
only; pairs with the cell closed in place (`(010)^n`, a multiple of
three runs); the cell opened in place; consume and launch; and two
cascades that cost nothing, which are new here:

- `(E1,o) = _ L E0`: `E0` lands on the old separator, which `R1` has just
  made `0`, takes it for an open cell and launches `R1`, which exits at
  once on the blank `c` and puts `E1` on the next cell. Command 1 on an
  open cell then consumes it and the cell after it. On spaced words that
  is "a unit takes one run"; no lone zero is ever made.
- `(E1,k) = _ L E0`, the same on a closed cell: a closed cell eats the
  open cell after it, so after the first run every 1 is dead.

This agrees with `system-4x5.md` section 2 (one kind of trip is one
counter) and with the wiki's list: nothing with one kind of append is
known universal.

**5.2 A system with one product that is not a counter, and what it
costs.** Let a closed cell be consumed by every command and an open cell
stay through the zeros of its run:

    (open, 0): append 1 0, stay      (open, 1): consume
    (closed, 0): consume             (closed, 1): consume

A closed cell costs one command and an open cell costs the rest of its
run, so an open cell read `j` commands into a run of `n` appends `n - j`
pairs: the count depends on the zeros in front of it. I do not know
whether this is universal. It does not matter here, because its table is
21 instructions as well: consuming at command 0 has to turn the blank
separator into garbage and `c` into the separator, and the only free
blank entry for that is `(E0,_)`. Every other way to do it (`_ L L0`,
`_ L L1`, `_ R E0`) leaves two blanks in a row and the next crosser
stops one cell short.

**5.3 Two products that are not Grill Tag.** From the table in 3.1:

- `0` and `1 1` (`(E1,_) = _ L W`, `(E0,_) = 1 L E0`), open `1`: "a 1
  appends `0 (1 1)^n`". The walk back needs the last cell closed, so
  two pair trips in a row loop; runs of 0 and 1 only. And the second
  cell of a pair is open: it appends too. A different system, unproved,
  and 21 instructions anyway.
- Both far-end entries are used in every row of that table. A system
  with two products is 21 instructions on this tape whatever it is.

**5.4 Every command consumes** (Echo Tag's shape; the register could
then creep and need no crossers). One command gives one product, so the
productions are two fixed short words: cyclic tag with productions from
`{0 1, 1}` and the like, in which the ones do not multiply, or 2-Echo
(`0 0`, `1 1`), which this far end cannot write (`R1` gives `0 x`, `R0`
gives `x y`) and which is unproved (`echo2.md`).

**5.5 The register.** Twelve entries with its exits, and I found no
cheaper one that does the same work:

- sweeping toward the word with `W` as the leftward leg would be nine,
  but the garbage is then at the end of the sweep, where a state that
  writes `1` on `0` corrupts it, and a map that leaves `0` alone in both
  states cannot make ones;
- a literal program rotated by a shifting crosser needs the bit carried
  back (two returners, 12 again);
- a register that creeps needs a cell from the word at every command,
  and Grill Tag's command 0 frees none.

No orbit of the suffix-XOR register avoids one of its entries: without
`(L1,1)` or `(L1,0)` the number of ones is monotone, and `R0` crossing
only zeros means the register is zero.

**5.6 No restriction on the program frees the bounce.** "No 0 read at a
run above 0" cannot be arranged: appendants have odd length, so the
zeros of successive appendants fall on both parities, and the zeros of
one appendant with `n >= 2` fill a whole class modulo 4. The commands of
a translated program do come as `0^n 1 1` (every live run is followed by
a run of 0), and I found no entry that this frees: the second `1` does
the same two things as the first.

**4.3 Two changes among the free entries do not either [ran].**
`probe2.py double`: `h` one of the 11 free entries (2 exits, 9 of
`E0 E1 W`) and every pair of the other ten set to every other value:
832,095 tables, 6 min 25 s, same 14 systems and the turn observer.
**None passes.** Same scope as 4.2: this tape code, this register, this
observer.

## 6. Fifth pass: corrections and two more routes [hand]

**6.1 Correction to 5.2: one product is always a counter.** The system
of 5.2 is not a candidate. If only one word `P` is ever appended, the
queue after the start word is a piece of `P P P ...`, so the whole
configuration is the pointer, a length and a phase: one counter, and
its halting is decidable. That holds whatever the cells cost to read.
So "one product" is dead as a class, for a reason that does not depend
on the table; what gives ais523's machine its second product is the
inversion (6.3), not a second symbol.

**6.2 A front that is one entry cheaper, and the system it runs.** Let
both exits write garbage on the separator. Then every consume is
`_ L L0`, and a stay re-makes the separator by going back to it:

    (E0,o) = 0 L E1        E1 lands on the old separator, now 0
    (E1,0) = _ R R1        at the separator: blank it again, launch across c
                           at c (open, command 1): consume and launch
    (E0,k) = _ L L0   (E1,k) = _ L L0   (E1,_) = 1 L W   W as in FOLD

20 instructions, `(E0,_)` free and read exactly when the queue is empty
at a command 0. The entry `(E1,0)` does two jobs because the garbage
symbol is the open symbol. But both launches are then the same crosser,
so there is one product, and by 6.1 it is a counter ("an open cell read
`j` commands into a run of `n` appends `n - j + 1` pairs; a closed cell
costs one command"). With two crossers the trick is lost: the entry at
the old separator would launch the single where the pair is wanted.

**6.3 Inversion on the way back (lead 2), done properly this time.** Let
`W` flip every cell it passes: `(W,0) = 1 L W`, `(W,1) = 0 L W`, same
three entries. A trip of `R1` with `(E1,_) = _ L W` is then "invert the
queue and append 1", ais523's command. His count: `2n + 1` of these and
one inversion without append give `0 (1 0)^n`, and `2n + 2` inversions
leave the old queue as it was. On this tape:

- with the one trip only, cells appended and inversions are equal in
  number, and Grill Tag needs an odd number of cells with an even number
  of inversions. So the inversion without append is needed; it is `R0`
  with `(E0,_) = _ L E1` and `E1` not writing: the second blank entry
  again.
- difference codes do not absorb an odd number of inversions: with the
  running XOR from the front the first appended bit is the parity of the
  old queue; with the running XOR from the back, "invert and append 1"
  is "append a true 1" but the front cell shows the parity of the whole
  word.
- the current cell is flipped by every trip, so consecutive commands 0
  read the two entries of `E0` in turn, and a closed cell is an open
  cell one command later: the dispatch needs the commands to alternate
  and then all four cell entries launch or flip, and none consumes.

21 again at best, with a harder front. Not built.

**6.4 The count once more.** Every system I can find that is not a
counter has two far-end events (two products, or a product and an
inversion). On a tape whose queue ends at the first blank each event is
one blank entry of `E0` or `E1`, the cell under the head needs the four
others, the way back needs a state of its own with three entries, and
the register with its exits is twelve. 12 + 2 + 4 + 3 = 21. The halt is
the 22nd entry, and 3.3 says it needs no machinery of its own, only the
entry.

**6.2, run.** `scripts/grill/recut-7x3/front20.py`: the table of 6.2 is

    0RC1LA2LB_0RD2LB1LA_1RE1RC2RC_1RF1RD2RD_---1LF0LA_2LG0RD0LA_0LA1LG2LG

(`utmost parse`: 7 states, 3 symbols, 20 instructions, a halt). On 600
random systems it agrees with the counter system of 6.2 at every
command: 528 still running at 120 commands, 47 halt at `(E0,_)` at the
command where the reference queue is empty at a command 0, and in 25 the
reference empties at a command 1 and the head leaves the register to the
left, as 3.3 expects. So the front is real and the halt is reached at no
other time; the system is a counter and the table proves nothing about
(7, 3).

## 7. What I would try next

1. **A second far-end event that is not a blank entry.** The count falls
   only if one of the two events costs nothing. The one free write on
   this tape is `R1`'s exit (`0` on the first blank); everything after it
   is paid for by the return from the cell beyond. An exit that turns
   back by itself (`(R1,_) = 0 L W`) would append a single for nothing,
   but the same entry is the exit at the separator. So: a tape on which
   the crosser that appends is not a crosser that delivers a command.
   That is a different register, not a different word code.
2. **A returner that is not a state.** `W` is three entries that only
   carry the head back. `L0` passes `0` for nothing; a queue code that
   `L0` can cross (information in something other than `0` and `1` cells
   between the far end and the separator) would free them. I found no
   such code with three symbols.
3. **2-Echo, if `echo2.md` gets its proof.** Every command consumes, so
   the register can creep and the crossers go; but the far end here
   writes `0 x` and `x y`, not `0 0` and `1 1`, so it needs its own
   count.
4. **Not worth more time, in my view:** more changes around `FOLD` on
   this tape code. The probe of 4.3 covers two changes among the free
   entries; three would be about 10^7 tables and the hand argument says
   why they fail.

The trap of 3.3 is the part to keep whatever comes next: any table with
one entry unused before the word empties can halt on it, with a pattern
left of the register chosen to steer there. It has not been run, because
no such table exists yet.
