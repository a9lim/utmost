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
