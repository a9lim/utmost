# `(4, 4)` by design: a 16-entry machine built for the cell

Started 2026-12-28. Lane: design a universal system around the `(4, 4)`
cell rather than recut an older table, and ask the same of `(6, 3)` and
`(3, 6)` (18 entries). Three questions from the brief:

1. Where do the four entries go when 20 is squeezed to 16? Jobs of each
   entry of `PQ54` and of the `(4, 5)`, which jobs could share an entry if a
   symbol carried the state.
2. Universal systems whose round is one sweep with a bounded rewrite per
   cell plus growth at one end.
3. 18-entry designs at `(6, 3)` and `(3, 6)`.

Scripts: [`scripts/design44/`](scripts/design44/).
Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**
(with the point where).

## Summary (end of lane)

No cell moves. What the lane found:

1. **Where the four entries go (section 1).** `PQ54`'s system takes 19
   jobs (20 with upstream's tokens) and the `(4, 5)`'s 20, none spare; the
   only freeing either table allows is `PQ54`'s trailing `x` (section 1.3).
2. **The `(4, 4)` register families (sections 2, 3).** A middle-of-tape
   delete is either a shift (the difference pair, `PQ54`) or a neutral cell
   (`x`). With `x`, fourteen entries are forced (register read 4, gap 2,
   delete 4, return 4), and the two chain entries are all that's left, so
   every such table runs `IPQ44`'s integrating queue. The shift family
   can't delete at all (bit cells are permanent), the toggle needs five
   symbols, and a walking register needs five states. `x` walls in the
   tokens give counters with no residue read. **[hand]**
3. **`R110T35` (section 4) [ran].** Rule 110 at `(3, 5)`: `R110F`'s return
   folded into `A` by phase symbols, 11 entries for the simulation and 3 for
   `R110H6`'s `1 0 1` test, `0RA3RA4RB1LA2LA_2LC4RA4RC1LA---_2LA4RA3RC---2LB`,
   exact against Rule 110 for 68,000 rounds. The event turned out to be
   vacuous the same afternoon (every row with a wall ends `1 0 1`,
   `rule110-engine.md` 1), so there is no conditional result; the layout
   and its four free `b` entries went to the detector lane.
4. **One-sweep rounds (section 5).** At `(4, 4)` they are a three-state
   transducer plus a plain return. The cell's three candidate tables,
   `IPQ44`, `R110H4` and `M4N4`, are all of this shape. Binary tag still
   needs a third command kind here, and universal Collatz maps need far more
   carry states.
5. **`(6, 3)`, `(3, 6)` (section 6).** Both are four entries short of the
   best known three-symbol and three-state tables (which are one short of
   a halt at 21), and the parity queue's 19 jobs rule out any recut. The
   phase fold carries `IPQ44` only to `(3, 7)`.

Open: `IPQ44`'s system (`4x4-3x5.md`'s open core); a system cheaper than
the parity queue for a register; a halting event that a sweep can read on
an ether-class Rule 110 wall within the free entries of `R110T35`'s layout.

## Log

- Read `5x4-architectures.md`, `4x4-3x5.md`, `register-transfer.md`,
  `no-shuttle.md`, `binary-tag.md`, `near-miss.md`, `4x5-machine.md`, the
  head of `R110.lean`.

## 1. Where the twenty entries go [hand, from the tables]

### 1.1 `PQ54`, entry by entry

States `A B` integrate leftward, `R E` differentiate rightward, `Z`
deletes. Layout at rest `_ queue x^j register x _`, queue front next to the
gap, back at the far (left) blank.

| job | entries | count |
|---|---|---:|
| integrate register and queue (prefix XOR) | `A0 A1 B0 B1` | 4 |
| differentiate both (the shift that pops) | `R0 R1 E0 E1` | 4 |
| push passes the gap | `Ax` (also starts the sweep on the trailing `x`) | 1 |
| delete diverts at the gap | `Bx` | 1 |
| reset at the gap and at the trailing `x` | `Rx = Ex` | 2 |
| chains at the far end | `A_` (parity 0), `B_` (parity 1) | 2 |
| turn at the far end, last chain cell | `E_` | 1 |
| turn at the register end | `R_` | 1 |
| delete: cross the popped cells, pop, halt on empty | `Zx Z0 Z1 Z_` | 4 |

The trailing `x` is a symbol carrying a state: it forces the return into
`R`, so `E_` is not needed at the register end and can be the far-end turn.
`E_` is the one entry `PQ54` spends for upstream's exact tokens (`3` and `4`
cells); `IDQ1`'s tokens (`2` and `1` plus the shift) leave it unread. So the
job count of the fused parity queue on this register is **19 plus nothing
spare for the turn's chain, 20 with upstream's tokens**.

### 1.2 The `(4, 5)`, entry by entry

`0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA`; symbols
`1 2` low 0 and 1, `3 4` high 0 and 1; `A` the one left-mover.

| job | entries | count |
|---|---|---:|
| toggle on the way back | `A1 A2 A3 A4` | 4 |
| turn at the left end, and the empty-queue route to the halt | `A0` | 1 |
| register: prefix XOR with carry `B` (0) / `C` (1), high in, low out | `B3 B4 C3 C4` | 4 |
| gate read by an append (it is one more register cell to `B`) | (shared with `B3 B4`) | 0 |
| cross low digits (gap and data), raising them | `B1 B2 C1 C2 D1 D2` | 6 |
| append at a closed gate (`2`), at an open gate (`1`) | `B0 D0` | 2 |
| delete at a closed gate: step over as `A`, which raises the next digit into the new gate | `D3` | 1 |
| delete at an open gate: close it | `D4` | 1 |
| halt: an append or a delete past the end | `C0` | 1 |

Twenty, none spare. Its sharing is already extreme: the gate costs no
entry for the append (it is read as a register cell), and the delete's test
of the new front digit costs no entry (it is `A`'s toggle).

### 1.3 What could share if a symbol carried the state

- `PQ54`: every state reads all four symbols, so a fifth job needs an entry
  freed elsewhere. The trailing `x` frees one (`E_`), and that is the only
  freeing I can find: the gap's four entries are four different jobs (pass,
  divert, two resets that the trailing `x` already merges), the four blank
  entries are four (two chains, two turns), and the eight bit entries are
  the two transducers. `Z` needs at least three (`Z0`/`Z1` as one pop
  instruction but two entries, the halt), four with a growing gap.
- The `(4, 5)`: the toggle is the reason three right-movers can share the
  register's entries with the queue's, and it needs every digit in both
  phases: two digits times two phases, four non-blank symbols. Three
  non-blank symbols leave one digit self-paired (`4x4-3x5.md` section 7).

So neither table loses its four entries by a recut. The next subsection
turns this into a statement about a family.

## 2. The families at `(4, 4)`, and what forces each [hand]

A register read by a parity pair costs two states on two symbols, and the
pair's final state is the command. What is left at `(4, 4)` is two states
and one non-blank symbol `x`. Three ways to spend them have been tried; this
section says why each is closed or forced, in one place.

### 2.1 The shift family (`PQ54` without `Z`): no delete exists

Tables whose eight entries on `0 1` are `PQ54`'s (`A B` the leftward prefix
XOR, `R E` the rightward difference), the other eight free.

- **Bit cells are permanent.** Every entry on `0` or `1` writes `0` or `1`,
  so a cell that holds a bit holds one for ever, and the number of bit
  cells never falls. A delete has to turn a bit into `x` or `_`, so no table
  in the family deletes. The shift pops the front every round, but the
  difference pass writes a bit on the old back cell every round too, so the
  queue's length changes by the number of chain cells, which is `>= 0`. The
  halt on an empty queue is impossible, whatever the eight free entries are.
- **A pattern halt has one entry and it fires on ordinary pushes.** With a
  trailing `x` (`Rx = Ex`), the free entries are spent as `Ax`, `Bx`,
  `Rx`, `Ex`, `A_`, `B_`, `R_` and leave `E_`. `E` reaches a blank only at the
  register end, where the trailing `x` sends it to `R`, or at the far end
  through a chain that moves left into `E`, which is read on every push
  whose parity selects that chain. A halt there forces the other parity on
  every non-halting push, so only one token is ever appended, the queue's
  tail is one token repeated, and halting is decided by a finite search.
  Without a trailing `x`, `R_` and `E_` are both turns and nothing is free.
- **What the free entries can make.** I went through the gap's options by
  hand. `Bx` (command 1 at the gap) can pass (`xLB`: every command pushes,
  with the far end seeing `c xor parity`), turn (`xRR`: a no-op delete;
  `xRE`: the register's new cell becomes `0` on every command and the
  program drains), write a bit (merges the gap into the register), or write
  `_` (cuts the queue off). With both commands passing, the difference pass
  reaches the gap holding `c xor front`, which looks like a gate for free.
  I first wrote it down as a system (`Ex = b R R`: keep the front as `b`
  when command and front differ). It is not one: writing `b` on the gap
  moves the queue's front one cell toward the register, nothing ever writes
  an `x` back, and after as many such rounds as the gap has cells the queue
  touches the register. **[dead, hand]** The general point is the same as
  permanence: in this family only `x` entries can make or move a separator,
  and every one of them is already a job.
  `register-transfer.md` 4.1 ran every `Bx` with a halt in each other entry
  and found every choice decidable; the permanence of bit cells is the
  reason.

### 2.2 The integrator family (`IPQ44`): the integrating queue is forced

`A B` integrate, `C` returns, `D` deletes (`register-transfer.md` 4.2). Only
`A B` move toward the far end on bits, so they are the only states that can
carry a data-dependent bit to the chains, and on bits they integrate. The
queue's symbols cannot avoid `0 1` (the gap symbol has to be one `D` can
cross to find the front, so it is not a data symbol, and one data symbol is
a counter). So every table here runs `IPQ44`'s system with some choice of
chains, possibly with `x` in the tokens.

- **The fifth job is the delete, and it is already in.** `D` is `Dx`
  (cross the popped cells), `D0 D1` (pop), `D_` (halt): with `A B C` on
  twelve entries, `IPQ44` has no slack, and its system is the price.
- **Moving the delete into `C` or the chains fails:** the far end sees one
  bit and must tell three outcomes apart (delete, token 0, token 1); with
  `c xor parity` there, `T(0)` would have to be both empty (a delete with odd
  queue) and token 0, so both tokens would be empty.
- **A blank gap** (popped cells written `_`) needs an `x` at the far end, so
  the chains would write on blanks, which are then the gap's entries. Dead.

### 2.3 The toggle family (the `(4, 5)`): needs five symbols

Covered in 1.3 and `4x4-3x5.md` section 7: two digits in two phases.

### 2.4 A walking register

The register can also be the moving LFSR of `R110S` (`no-shuttle.md` 7):
pop the inner cell, carry the parity outward *without writing* (two states
that leave the cells alone), append it at the outer blank. Its attraction
here is that the same carriers can cross the queue without scrambling it, so
the far end of the queue sees a clean parity. The cost comes back
elsewhere. The command is the register's inner cell (or its parity), the
queue's parity is known after crossing the queue, and the two meet only at
the gap; a state there that knows both is one of four cases (`pi`, `c`),
which is two more states on two symbols, and the return is a fifth. Folding
the act into the carriers' entries on `x` gives them only `pi`. Five states,
the same as `PQ54`.

So in every register family I can write down, `(4, 4)` is either short a
job or runs `IPQ44`'s integrating queue. The `(4, 4)` question for register
machines is IPQ44's system and its relatives with walls (section 3).

## 3. Where a delete can go, and `IPQ44`'s walls [hand]

Section 2's families all put the delete at the queue's front, next to the
register. Stated without the families, the choice is narrower than it looks:

- **A sweep can't contract the middle of the word.** A one-sweep round
  rewrites cells in place, grows at the far end by its chain, and can erase
  cells only at an end (writing `_`, as the `(4, 4)` `3x+1` machine
  `Decidability/Collatz/M4N4.lean` erases at the start of its sweep). A
  delete in the middle either shifts everything beyond it by a cell, which
  is the integrate-then-difference pair (`PQ54`'s eight bit entries and two
  turns), or leaves a neutral cell that every later crossing reads, which
  is `x` (`IPQ44`'s growing gap).
- **An end is the wrong place for a queue's front.** The far end is the
  queue's back (the chains write there), so erasing there is a stack, and
  a periodic program on a stack is a pushdown system with a decidable
  halt. The start end is where the register is read. Putting the queue's
  front at the start and the register at the far end means the command
  is known only at the far end, so the return has to carry it (two return
  states, eight entries) and the erase has to be done by a state the next
  sweep starts in: five states. I tried the arrangements with the gap
  feeding pushes as well (`_ r x q _`, back at the gap); the gap's `x`s are
  then consumed by pushes and nothing makes new ones. **[dead]**
- **So at `(4, 4)` the delete is `x`, and the count closes.** Register read
  `A0 A1 B0 B1` (4), gap `Ax Bx` (2), delete `Dx D0 D1 D_` (4), return
  `C0 C1 Cx C_` (4): fourteen entries forced, two left for the chains, and
  only `A B` cross the queue toward its back on bits. That is
  `register-transfer.md` 4.2's conclusion, reached from the other side.

**Walls.** What the two chain entries can still do is write `x` into a
token. `4x4-3x5.md` section 7 describes the result (a push integrates
segments from the front until one is odd, then `D` deletes the front of the
next segment; even segments alternate, so runs of them count in binary).
Two observations on top of that one:

- A segment survives integration unchanged exactly when it is `0^k b`
  (front first): `T w = w` forces every proper prefix to have parity `0`. An
  all-zero segment is passed by `A` and carries nothing; with only those
  segments every push reads `π = 0` and the queue is one counter (pushes
  add a fixed number of cells, deletes take the first bit past the gap),
  decidable. A segment `0^k 1` stops every push at the wall behind it, so
  the first odd segment is a barrier that turns pushes into deletes from
  the segment behind it until that one empties.
- The data read is then "where is the first odd segment", a position in a
  run of counters, not a parity of the queue. A periodic program on
  counters read only by zero tests and that position is a piecewise
  translation, and the walls give it no residue tests. I didn't find a way
  to make it compute and didn't run it further. **[open, not promising]**

A variant that seemed worth a look and isn't: let the delete continue the
sweep (`D0 = x L A`, `D1 = x L B`) so the queue is integrated on every round
and a delete also pushes. Then no round shrinks the queue unless a token is
empty (`A_ = _ R C`), and with an empty token the deletes are pushes of
`tok(π')`, a data-dependent append, not a delete. Neither is upstream's
`A`/`D` pair. **[dead, hand]**

## 4. Rule 110 at `(3, 5)`: `R110T35`, 13 instructions and a halt [ran]

Found while working out question 2 (what a one-sweep round can carry):
`R110F`'s return state `D` does nothing but walk home, and a phase on the
symbols can do that job inside `A`. The pass reads a cell as `a0 = 1`,
`a1 = 2` and writes `b0 = 3`, `b1 = 4`; `A` on a `b` cell restores the `a`
form and walks left; on the left blank `A` turns into the next pass. `B`
and `C` never meet a `b` cell on the plain return, so their `b` entries are
free, and three of them make `R110H6`'s halting test:

    R110T35 = 0RA3RA4RB1LA2LA_2LC4RA4RC1LA---_2LA4RA3RC---2LB

| | `_` | `a0` | `a1` | `b0` | `b1` |
|---|---|---|---|---|---|
| `A` | `_ R A` (left end) | `b0 R A` | `b1 R B` | `a0 L A` | `a1 L A` |
| `B` | `a1 L C` | `b1 R A` | `b1 R C` | `a0 L A` | halt |
| `C` | `a1 L A` | `b1 R A` | `b0 R C` | (never read) | `a1 L B` |

- **The pass** is `R110F`'s (`A B C` = previous cell `0`; previous `1` after
  a `0`; previous `1` after a `1`), writing new `x_{i-1}` into the cell of
  old `x_i`, so the row stays in place and grows one cell to the right a
  round.
- **The ends.** On a word with a wall (ending in `1`) the pass reaches the
  right blank in `B` or `C`, never `A`, so `(A, _)` is free for the left-end
  turn, which is what lets `A` be the return. The new last cell is written
  directly in the `a` form, since the walk home starts left of it.
- **The halt.** A pass that ends in `B` saw an old row ending `0 1`. The
  new cell `N - 1` is then always `1` (`F(·, 0, 1) = 1`), and the new cell
  `N - 2` equals old cell `N - 3` (`F(·, c, 0) = c`). `B_` steps left into
  `C`, `C b1` steps over cell `N - 1` into `B`, and `B` halts on `b1`
  (the old row ended `1 0 1`) or restores `b0` and hands the walk to `A`.
  So it halts in the round whose row ends `1 0 1`, `R110H6`'s event
  (`ends101`), and otherwise does what `R110F` does.

Bench (`scripts/design44/r110t35.py` and a P3-wall run, seconds): against
Rule 110 itself (`next`, cells `-1 .. n - 1`) at every round. 3,000 random
words with a wall: 10,576 rounds equal, every halt in the first round whose
row ends `1 0 1`. 252 words cut from `(001111011)^k` (the background that
holds a `P3` wall, `rule110-halt.md`): 57,512 rounds equal, runs up to 626
rounds, every halt on time. All entries read except `(C, b0)`.
`utmost parse`: 3 states, 5 symbols, 13 instructions, halt.

**What it means: nothing, for `ends101`. [dead]** The engine lane showed
(main, `rule110-engine.md` section 1, re-checked by main) that no finite
row keeps its wall in `P3` for ever, so every row with a wall eventually
ends `1 0 1`, `R110.Universal ends101` has no inhabitant, and `R110H6`,
`R110H4` and `R110T35` all halt on every valid word. My runs say the same
thing from the other side: every one of the 3,252 words halted, the `P3`
strips after about `2.3 n` rounds. A witness built on `R110T35` with this
event would be vacuous, so the Lean proof was not written.

What survives is the layout. Rule 110's pass takes 11 entries at
`(3, 5)` (pass 6, walk home 2, three turns), with `R110F`'s return folded
into `A` by phases, and leaves `B` and `C` free on the four `b` cells. Those
four entries make a two-state reader that walks left over the *new* row
from the wall, entered with one bit about the old row (the pass ended in
`B` or `C`); each entry halts, hands the walk to `A`, or moves to the other
reader state. Without a loop it reads two cells past the wall, which is
below the depth 5 at which an ether-class wall's halt shows
(`rule110-halt.md`: `00001`, `00011`), and with a loop it reads a regular
pattern of unbounded depth, which the left front's runs set off. So I don't
see an ether-class detector in it; the detector lane has it now.

The fold itself costs two symbols for every symbol the return crosses, so
it pays only when the return crosses few kinds. Rule 110 crosses two.
`IPQ44`'s return crosses `0 1 x`, so folding `C` into `A` needs seven
symbols, `(3, 7)` (21 entries), and runs `IPQ44`'s open system there, which
is no better than the 20-instruction `(3, 7)` tables already known. `PQ54`'s
returns differentiate, so they can't be folded at all. **[hand]**

## 5. Question 2: one sweep a round [hand, read]

At `(4, 4)` a round of one sweep and a plain return is a fixed shape. The
return costs four entries (two bit passes, one `x` pass or the halt, the
turn), and the other twelve are a three-state sequential transducer that
can stop early (turn into the return mid-word), grow the far end by a chain
of at most three cells, and erase only at an end. Three `(4, 4)` tables
here have exactly this shape, and they are the three candidates the cell
has:

| table | transducer | system | status |
|---|---|---|---|
| `IPQ44` | `A B` prefix XOR, `D` delete mode | integrating parity queue on ais523's register | open (`4x4-3x5.md`) |
| `R110H4` | `A B C` Rule 110 pass | Rule 110, halt on `1 0 1` | vacuous: every row ends `1 0 1` (`rule110-engine.md` 1) |
| `M4N4` (`Decidability/Collatz/M4N4.lean`) | ternary halving, erasing at the start | `3x+1` | Collatz-hard |

What the shape allows, system by system:

- **Cyclic tag or a parity queue with a register.** Section 2: the delete
  is `x`, fourteen entries are forced, and the system is `IPQ44`'s.
- **Neary's binary tag.** Under a register the deletion is free, but a
  period needs three command kinds (`binary-tag.md` 3.1). Here the command
  is the transducer's state at the gap, two states, so a third kind is a
  third state at the gap, and the delete then has no state. The costs that
  retired it apply at `(4, 4)` unchanged.
- **Generalized Collatz maps.** A sequential transducer multiplies by `a`
  in base `k` with about `a` carry states, so three states give maps
  `n ↦ (a_i n + b_i)/k` with `a_i <= 3` or so. Conway's and Kurtz–Simon's
  universal maps need many distinct multipliers (one prime per register),
  far past three carry states. No universal map in reach, though `M4N4`
  shows the class is not decidable by anything known.
- **Cellular automata.** Rule 110's pass is the cheapest (three states),
  and on finite rows it now needs a halting event read on an ether-class
  wall, which costs `(8, 3)` in the cheapest detector known. Small CAs
  proved universal on a quiescent background have 9 or more states
  (`no-shuttle.md` 0), far past three symbols.
- **Growth.** The no-shuttle lane's point that growth is bounded per round
  holds here as a count: at most three cells a round from the chains, and
  shrinking only by a neutral cell or at an end. A system whose round grows
  by a data-dependent word of unbounded length (a tag system's appendant)
  has to be spread over rounds by a program, and the program is the
  register, which brings back section 2.

## 6. Question 3: 18 entries at `(6, 3)` and `(3, 6)` [hand]

- **`(6, 3)`.** Three symbols leave no `x`, so the gap, end mark and popped
  cells are blanks or bits. `register-transfer.md` 2.1 counts `PQ54`'s
  layout in three symbols at nine states, and the best three-symbol
  register table, `FH73` (`(7, 3)`, 21 entries), is one short of a halt.
  `(6, 3)` has 18, four short of the 22 jobs that table needs. The only
  18-entry table that ran something possibly universal was `R110H6`, and its
  event is vacuous now.
- **`(3, 6)`.** The three-state tables at `(3, 7)` that run a known system
  (`T37PQ`, the Grill Tag and bit queue recuts) are 21 entries and one
  short of a halt, so `(3, 6)` is also four short. Merging `PQ54`'s five
  states into three needs a phase on every symbol a merged state crosses
  in both directions, which is seven symbols or more. Merging the `(4, 5)`'s
  four states into three loses `D`'s five jobs (`4x4-3x5.md` 5). The phase
  fold of section 4 is the one merge that worked, and only for a return
  over two symbol kinds.
- **The job count.** `PQ54`'s system needs 19 jobs with `IDQ1`'s tokens
  (section 1.1), so no recut of a known parity-queue table reaches 18 at
  any shape, whatever symbols carry. An 18-entry design needs a system
  cheaper than the parity queue, which section 5 didn't find for one-sweep
  rounds either.
