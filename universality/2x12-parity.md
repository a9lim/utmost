# `(2, 12)` with the parity queue

Started 2026-12-27. Goal: a `(2, 12)` table (two states, twelve symbols, 24
entries, one the halt) that provably runs a system already known to be
universal; first candidate the parity queue of haskallcurry's `(13, 2)`
([`13x2.md`](13x2.md) sections 1 to 3, 6). Fallback: the exact entry count
and the obstruction. Scripts: [`scripts/lab212/`](scripts/lab212/).

Marks: **[ran]** run here, **[hand]** argued by hand, **[open]** not
settled, **[dead]** a design that broke, with the point where it broke.

**Status (end of the lane, 2026-12-27):** no `(2, 12)` table. On the
parity queue the floor is 13 symbols and 25 entries before a token is
written, and 14 symbols with the writer. That is two symbols and four
entries over `(2, 12)`, against Grill Tag's one symbol (section 5). The
architecture the count assumes runs on the bench at 15 symbols, checked
against upstream's queue (section 2b).

## Log

### 0. What is fixed before any design **[hand, ran]**

Bench: [`scripts/lab212/core.py`](scripts/lab212/core.py) (a two-state
machine from readable rules, a tape growing both ways, the register of the
`(2, 13)`, the parity queue as upstream defines it).

- **The register** is ais523's prefix-XOR sweep as the `(2, 13)` uses it,
  blank = `q`: `(0,P) = pL0`, `(1,P) = pR1`, `(0,p) = PL0`, `(1,p) = qR0`,
  `(0,q) = PR1`. Five entries on three symbols; `(1,q)` free. It leaves
  in state `c` for each command `c` of a cyclic string of length `2^m`,
  and every state-0 exit is followed by a spurious state-1 exit (the
  return lands on the `q` the exit left). So the word side sees trips
  `T1` (lone) and `T0 T1`.
- **The command count has to be `L + m`** (pops plus pushes). Upstream's
  `Period.power` is `groups.sum + groups.length = 2^d`, and their scale
  (`Scale.lean`) makes `L + m = 64w(27r+4)` a power of two with
  `L = 2rU`, `U = 14·48w`: `L` alone has the odd factor 21 and never is
  one. A register command is one `T1` trip (lone, or after a `T0`), so
  each of pop and push must spend exactly one `T1`: either
  pop = `T1`, push = `T0 T1`, or pop = `T0 T1`, push = `T1`. The
  tempting map pop = `T1`, push = `T0` with the spurious `T1` as the next
  group's first pop gives `L` commands and is out, unless the program
  family is rebuilt (not a translation).
- **Trailing register cells are not neutral** [ran, `reg1.py`/`reg2.py`
  in the scratchpad, not kept]: one or more `p`/`P` (or a `q`, which a
  state-0 exit turns into `P`) after the register change the exit string
  for good (e.g. `[0,1,1,1]` with one trailing `P`: `1111 0101 0101 ...`).
  So popped cells cannot join the register at its right end; only the
  left end's cells are leading zeros.

### 1. Where the count meets the pop **[hand]**

The hope in the brief: a crossing that flips state on every zero arrives at
the far end in a state that names the token. Followed through:

1. **Both states cross every live cell.** For the arrival state to be the
   parity, the crossing has to be in state 0 after an even number of zeros
   and in state 1 after an odd number, on cells of both bits. So on the
   resting form of a cell (`z`, `o`) all four entries `(0,z) (1,z) (0,o)
   (1,o)` move right. The way back has to cross the same cells leftward, so
   the crossing writes a transit form (`z'`, `o'`) and one state returns
   over it: 4 symbols, 6 entries, `(s̄_ret, z')` and `(s̄_ret, o')` free.
   This part is cheaper than the letters of the `(2, 13)` (12 entries on 6
   symbols), which is what made the parity queue look promising.
2. **The pop cannot find the front.** The pop trip arrives from the left in
   some state `s_p` and must act on the first live cell without crossing
   it. Every state crosses resting cells (point 1), so the first cell
   would have to be in a form of its own.
3. **And a front form cannot be passed on.** After the first cell goes, the
   second has to become the front. Changing it means stepping onto it, and
   every entry on a resting cell is a crossing, which carries the head to
   the far end. So the cell that becomes the front must already be in the
   stop form. Groups pop `k ≥ 1` cells, `k` not bounded by the machine, so
   at the start of a group every cell has to be in the stop form.
4. **So the queue changes form twice a push.** At pop time every cell is in
   a form `s_p` stops at; at push time every cell is in a form both states
   cross. The only trips that reach every cell are crossings, so a push
   needs a crossing that converts stop form to cross form before the
   counting crossing, with a third form for the way back. With the
   register's trips that is forced to: pop = lone `T1` (stops at the stop
   form), push = `T0 T1`, where `T0` crosses the stop form in state 0 and
   returns in state 0 leaving the cross form, and the `T1` counts and
   returns in state 1 leaving the stop form. (pop = `T0 T1` with push =
   lone `T1` fails: one trip cannot both convert and count.) This is the
   `D1` letter scheme of the `(2, 13)` again: 6 symbols, all 12 entries.

The two arrivals that the recut lane found expensive come back too:
`T0` reaches the far end in state 0, and so does a push on a queue with an
odd number of zeros. One needs a turn in state 0, the other an append and a
return in state 1. They share `(0, e)` unless `T0` leaves a second marker
form for the push to find (`e -> e'`), so the far end needs two symbols
before any token cell is written.

### 2. The count on that architecture **[hand]** — `T0`-prep, words

Cells as words `w1 = 1`, `w01 = 0 1` (a pop takes `w1` away and turns
`w01` into `w1`; `S = w1 w01`, `T = w01 w01`; the zero count is the number
of `w01`). Symbols and entries:

| part | symbols | entries |
|---|---|---|
| register | `q p P` | 5 (`(1,q)` free) |
| gap of popped cells, crossed by `T0` and `T1`, back in state 0, state 1 turned to 0 (`(1,h) = gL0`) | `g h` | 4 |
| stop form (pop: `(1,i) = gL0`, `(1,I) = iL0`; `T0`: `(0,·) -> transit R0`) | `i I` | 4 |
| cross form (count: both states, flip on `w01`) | `x X` | 4 |
| transit (`(0,·) -> x/X L0` after `T0`; `(1,·) -> i/I L1` after the push) | `a A` | 4 |
| far end: `(0,e) = fL0` (`T0`), `(1,e)` = halt, `(0,f)` starts `T`, `(1,f)` starts `S` | `e f` | 4 |
| writing the token | | `(1,q)` and more |

That is 13 symbols and 25 entries before the token is written, so at 12
symbols it is short by a symbol before the far end exists. Writing a token
costs more again: from the arrival on `f` three cells have to be written
(two words and the marker), two of them on blanks, and the only blank
entries are `(1,q)` and the register's `(0,q) = PR1`. `(1,q)` cannot move
right (it would meet a blank again in state 1, or in state 0 and write
`P`), so one visit writes one non-`P` cell; and every leftward step lands
on a transit word, whose entries are the returns. So 13 symbols cannot
write a token at all, and the floor is **14 symbols (28 entries)**: four
entries more than `(2, 12)` has, and two more than Grill Tag needed
(`grill/recut-2x12.md`: 26 jobs).

The nearest writer I found at 14, with a helper `Y`: the arrival writes
the first word in cross form and goes on in state 1, `(1,q) = Y L 1`, the
head zigs back over that word on its own counting entry, `(1,Y) = X R 1`
(second word `w01`), `(1,q)` again, the zig over `X` flips to state 0,
`(0,Y) = e L 1` (new end), and the return `(1,A) = F L 1` starts. For `S`
(first word `w1`) this writes `w1 w01 e`, as it should. For `T` the zig over
a first word `w01` already flips to state 0, so it writes `w01 e`, one word
short. The two tokens differ in their first word, and the zig makes the
first word decide how many follow. Not settled **[open]**, but at 14
symbols it would not matter here.

The parity queue does not help at two states; it is worse than Grill Tag,
because its appendant is two words plus a parity-dependent choice, where
Grill Tag's arrivals append one cell each.

Single-cell tokens (`S`, `T` as cells; `T` popped once is exactly `S`)
would make the far end cheap (`(0,f) = T'R1`, `(1,f) = S'R1`,
`(1,q) = eL1`: the return in state 1 starts on the token), but the
partial tokens `0 1` and `1` left at the front by pops need all three forms
too: 4 kinds × 3 forms = 12 letter symbols.

### 2b. The architecture on the bench **[ran]**

[`scripts/lab212/skeleton.py`](scripts/lab212/skeleton.py) puts sections
1 and 2 into one two-state table: the 13 symbols of the floor plus the
token helpers `Y` and `Z` (15 symbols, 28 instructions and the halt, one
entry spare). It is not a candidate, since `(2, 15)` is already implied by
ais523's `(2, 14)`. It shows that the mechanism the count is built on
works as described:

    symbols q p P g h i I x X a A e f Y Z   (q blank, start: state A on the register's last cell)
    2RB2LA1LA4RA3LA9RAaRA9RAaRB7LA8LAcLAeRBbLB???_dLB0RA1RB4RB3LA3LA5LA9RBaRA5LB6LB---7RB8RBaRB

`python3 skeleton.py 400`: 400 random cyclic programs (`2^d` commands,
`d = 2..5`, groups `D^k A`, `k = 1..4`) on random Good queues of 1 to 6
words. At every command boundary the script reads the queue off the tape,
requires every letter to be in stop form and the queue to equal upstream's
`pq_step` reference, and requires the exit state to be the command. When
the reference halts, the table has to halt on that same trip. Result:
105,271 queues compared, 50 halts at the reference's command, 350 runs to
the 300-command limit, all 29 entries read, 15 s. The register is
`core.reg_cells` with pop as `1` and push as `0`. It starts in state 0 on
its last cell, as if a trip had just come home, so the first exit is the
program's first command.

What it confirms in particular: the gap pair `g`/`h` turns the push's
state-1 return into state 0 (`(1,h) = g L 0`); the letters are in stop form
whenever a command starts; and the counting `T1` meets the mark `f` that
`T0` left in state 1 on an even count, state 0 on an odd one.

### 3. Ways around the forced architecture, each dead **[hand]**

Each of these tries to avoid one link of section 1 (stop form at pop time,
cross form at push time, a prep trip between).

- **Pop = `T0 T1`, push = lone `T1`.** If `T0` pops (state 0 stops at the
  front), the spurious `T1` has to leave every cell as it found it, so it
  carries nothing, and the lone push `T1` meets the same cells in the same
  state and does the same thing: it cannot count. If `T0` converts instead,
  the next pop's `T0` meets cross form and crosses. **Dead at** the
  spurious `T1`.
- **The far end keeps a flag that pops of a 0 toggle** (no counting
  crossing at push time). A pop that removes a 0 has to get across the
  queue, and a push still has to. Both arrive in state 0 in some case (pop
  of a 0 by the state that crosses; `T0`), and they need different returns
  (back in cross form or in stop form). Storing the flag at the front
  instead (gap end or front cell) moves the problem: the push then has to
  carry one bit across, which again needs both states to cross every cell.
  **Dead at** the far end's `(0, ·)`.
- **The register's branch on a return in state 1** (`recut-2x12.md`). It
  gives free trips, but every one of them is a `T1` that reaches the front
  in stop form and pops, or a `T0` that converts. Used once per push (the
  push's `T1` coming home in state 1, `L = P`, `(1,P) = pR1`), the free
  `T1` pops the next group's first cell; that makes the register's count
  `m + Σ(k−1) = L`, which is never a power of two (section 0). Telling
  that free `T1` apart by the gap marks it crosses costs the marks a third
  symbol. **Dead at** the count.
- **Popped cells as letters, no gap.** Every letter goes through stop →
  transit → cross → transit → stop on a push (`T0` round trip, then `T1`
  round trip), so a popped cell left as a `w1` letter is back in stop form
  for the next pop and gets popped again. Blank or register symbols as gap
  cells: `(0, q) = PR1` writes a `P` (a trailing register cell, section
  0), and state 0 on `p`/`P` turns left, so `T0` cannot get through.
  **Dead at** `T0` crossing the gap.
- **Register symbols as letters or as the far end** (they cost no entries).
  State 0 on `p`/`P` always turns left, which fits only the transit role
  (`T0`'s return), and then `(1, ·)` on the same symbol goes right where
  `T1`'s return needs left. As the far end: `T0` turns at `P` for free
  (`(0,P) = pL0`), but a push arriving in state 0 on the `p` then turns
  back in state 0 too and leaves every cell in cross form; arriving on `q`
  it runs into the register's own zig-zag and goes right for ever.
  **Dead at** `(0, p) = PL0`.
- **Counting on the way back, prefix parities, queue cells as register
  cells.** Counting leftward delivers the parity to the front. Storing
  prefix parities needs a crossing to keep them current. Register cells in
  the queue (`recut-2x12.md` item 5) make a second prefix-XOR register: a
  state-1 crossing reaches the far end in state 0 exactly when the number
  of `p` is odd, which is a counter for free, but each crossing replaces
  the cells by their prefix XOR and the data is gone. **Dead.**
- **Queue on the register's left** (its left end creeps one cell per
  sweep, so the creep could pop): every sweep reaches the left end in
  state 0 whatever the command, so the left end sees no command and pops
  on every one. **Dead.**
- **Appends near the register, pops far away**: the queue then grows
  towards the register's fixed right end. **Dead.**

### 4. The bit queue of the `(14, 2)` / `(4, 5)` **[hand]**

Pop the first bit (halt on empty); push: keep the first bit, append `1` if
it is 0, `01` if it is 1. Section 1 points 2 and 3 hold unchanged, so pops
need stop form on every cell and a push needs a prep trip. The push then
has to carry the *front* bit to the far end: the crossing has to start in
a state set by the front cell and keep it over every later cell. With the
front in the same form as the rest that is impossible (the first cell's
entries are the same as every cell's), so the front needs a form of its
own, and making one after a pop is the step section 1 point 3 rules out.
So the bit queue needs at least what the parity queue needs, plus a way to
mark the front. It is the same carry that Grill Tag's front-to-far-end
dependence needs, and the recut lane found Grill Tag a symbol short.
Not costed further.

### 5. Where it stops

**No `(2, 12)` table.** On the parity queue the floor is 13 symbols and
25 entries before any token is written (register 5 on `q p P`, gap marks 4
on two symbols, letters 12 on six, far end 4 on two with the halt), and 14
symbols once the token needs two cells and a new end. `(2, 12)` has 12
symbols and 24 entries: short by **two symbols, four entries**. Grill Tag
was short by one symbol, two entries (`grill/recut-2x12.md`), so the
parity queue is the worse system at two states.

The obstruction in one line: a two-state crossing carries a bit only if
both states cross every letter, a pop needs a state that stops at the
front, and the next front cannot be made without stepping on it. So every
letter takes three forms (stop, cross, transit) and twelve entries, and a
push takes a prep trip `T0` and a counting trip `T1`. That is the `D1`
letter scheme of the `(2, 13)` again. What the parity queue adds is a
far end with three arrivals (`T0` in state 0, the push in either state,
the halt) and a token of two words.

Recut lead 3 ("a far end that never meets state 0") does not apply: the
push reaches the far end in a state that carries the parity, so in one
parity it arrives in state 0.
