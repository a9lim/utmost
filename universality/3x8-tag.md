# `(3,8)`: design attempts on 2-tag systems

*The cell was closed on 2026-12-25 on another architecture: see
[`3x8.md`](3x8.md). What follows is the earlier attempt, as it was written.*

Status: **no machine.** Seven designs were worked through by hand against the
tables of `(3,9)` and `(4,6)`; each ends at a definite conflict, listed below.
Nothing here was run or proved, and the list is where the attempt stopped, not
a claim that the cell is empty. The last section says what looks worth trying
next.

`(3,8)` has 24 entries, so at most 23 instructions. `(3,9)` uses 26 and
`(4,6)` uses 22.

## What the instructions of the two nearest machines are for

Both simulate 2-tag systems on a tape `P · filler · word`: count the first
symbol's unary code against the `b`s of `P`, copy the production found there
to the right end, restore. Read as jobs:

| job | `(3,9)` | `(4,6)` |
|---|---|---|
| count, both directions, and its exit | 6 | 6 |
| carry a `1` to the right end and return, with its trigger | 9 | 6 |
| carry a `c` to the right end and return, with its trigger | 8 | 5, plus 2 for restoring `c` from its neighbour |
| restore and walk to the next symbol | 3 | 3 |
| halt | 1 | 2 |

Two facts explain the tables.

1. **Direction lives in the symbols.** A state used in both directions has, for
   each kind of cell it crosses, one form it reads going left and one it reads
   going right; a pass leaves every cell in the form the opposite pass reads.
   What a pass meets in the "wrong" form is where it turns. The count state of
   both machines is exactly this and nothing else: a two-frontier automaton
   that on each round trip converts one cell at its left frontier (a `b`) and
   one at its right (a `1` of the code), and leaves on `c`.
2. **Four right-going passes cross the same cells:** the count's return, carry
   `1`, carry `c`, and the restore. Two of them can share a state only if
   every cell on which they act differently is in a different form when each
   runs, and the forms are fixed by whichever left-going pass came before.
   `(4,6)` gives each its own state. `(3,9)` puts carry `c` in the count state
   and pays for it with a third form of `1` and of `c` (the arrow forms the
   count state can cross without counting) and a separate return pass in `q3`.

In `(3,9)` all 27 entries are exercised in every cycle, and every symbol is
read in every state (the Lean proof uses each). No symbol can simply go.

## Designs and where each stops

**1. Fold `(4,6)`'s `q3` and `q4` into one state, with two more symbols.**
The merged state needs different actions on `1`, `b`, `b→`, `0` and `c`.
A transit form for `c` removes the `0` and `b` conflicts (and the two
neighbour-restoring instructions). The other three are the restore pass
against carry `c`: same cells, same forms (both follow the same return pass),
same action on `1` and `b→`, different stopping place. No assignment of the
one remaining symbol separates them.

**2. Let the count state do the restore.** After the copy every cell is in
the copy state's rest form. The count state must then cross the filler and
the two dead symbols but stop on the first live `1`; both are the same symbol,
because the copy's return pass rewrote them alike. Giving `P` and the word
different unit letters fixes that and costs three forms of each: 11 symbols.

**3. Two forms of `b`, the same two rules in the count and copy states**
(`b→ ↔ b←`, the unmarked form being the one read going right). The copy's own
passes then leave every `b` unmarked and nothing needs restoring. But every
rest-form cell the copy state meets from the right is, to it, the start of a
right-going pass, so it can only start "carry `1`"; there is no entry left on
which to branch to carry `c` or to end the production. A dedicated separator
letter in `P` must be crossed by the count (two more count entries and a
partner symbol) and, once triggered, needs forms the copy passes can cross;
reusing the `c` forms makes it indistinguishable from the word's `c` at
restore time.

**4. Let the count state copy the units as well** (`T2` taken to the limit).
With the word in the forms the count state crosses freely, the same round
trips run to the blank end, and each `b` marked appends one cell: unit
copying costs no instructions beyond the count's eight. Separators then have
to be events on the one spare entry of that state, and the same event fires
when the count crosses the separators of earlier productions. Suppressing it
there needs a bounce off the live word that conflicts with the count's own
exit on `(state, 1)`. The word must also be switched between "live" and
"crossable" by whole-word passes at both ends of the copy. The total comes to
more than 15 instructions in the other two states.

**5. No separators in the word** (alternate two unit letters from symbol to
symbol). The colour a production must start with is the parity of the word's
length when it is appended, which is not a function of the symbol read.
Forcing it would need every production to have even length, and such systems
never change phase.

**6. No restore: leave the marks and address the next production relative to
the last.** The offset a symbol needs depends on which symbol was read before
it, which is fixed only inside one production; and offsets cannot be
negative.

**7. One count over both symbols of a pair** (so that the second symbol needs
no separate skipping pass). The count is then `N(y) + N(y')`, symmetric in the
pair, and the production must depend on the first.

## What is left

- **Structure of the obstruction.** Every 3-state design above fails on the
  same point: the restore pass and one of the carries want the same state. A
  design in which the production's end is signalled at the right end of the
  tape, or in which the last carry *is* the walk to the next symbol, would
  remove the fourth right-going pass. None was found.
- **A ring of numbers instead of a queue of symbols.** `(4,6)` shows the
  machine can append `N(y) + k` for free (the marked `b`s are copied as `1`s).
  A machine that appends exactly two numbers per cycle needs no carry-`c`
  trigger at all: one separator at the count's exit, one at the end. Its word
  has constant length and unbounded entries, which is a counter machine, not a
  tag system. Whether three states and eight symbols can drive one, and a
  reduction from binary Turing machines to it, are both unexplored; the
  reduction would be a new Lean development on the scale of
  `Utmost/CockeMinsky.lean`.
- **Symmetric pair systems** (design 7 with the alphabet arranged so that the
  unordered pair determines the production, as the Cocke–Minsky pairs nearly
  do). Also needs a new reduction.
- The freedom to choose the class of tag systems is not new here: Rogozhin's
  `(4,6)` already depends on his class `T2`. The freedoms that are new are a
  different intermediate system and the fact that only halting has to be
  preserved; the two leads above are the ones that use them.

## Third attempt (2026-12-25)

Started from the obstruction and from a system with no restore, as the last
section asks. Entries are added as each design is examined; **hand** means
argued from the table and not run, **run** names the script.

Vocabulary used below. A *flip pass* is a state that crosses a cell in one of
two forms, the form it reads going left and the form it reads going right, and
leaves the other; it turns wherever it meets the wrong form. A flip shuttle
between two ends therefore grows at both ends by itself: one cell further left
on every left pass and one further right on every right pass. That is the
count of `(3,9)` (state `A`) and its unit carry (state `B`). Anything that has
to *shrink* a range, or stop inside one, costs entries.

**T1. Prefix order with a cursor (hand).** Nested system, prefix form: the
count marks from the data end to the `n`-th marker, the copy then runs from
there back to the data, unmarking, and "the last carry is the walk to the next
symbol", so there is no restore and no search for the data front. Breaks on
the return of each carry: the cursor moves right, so the returning left pass
has to stop one cell to the *right* of where the last one stopped. A flip pass
cannot (it stops one cell further left), so the stop has to be a bounce off
the cell just processed, one entry per letter that can stand there, and the
processed cell needs a form that is neither the crossing form nor the form the
next count reads. With letters `1`, `b`, `c` that is a third form of `1` and
of `b` again, and nine symbols.

**T2. Cyclic tag systems instead of tag systems (hand).** The program is a
ring of productions, each data bit advances the pointer one production and
copies it or skips it; there is no count and no address. What it costs: the
skip is a second left pass (to the next unmarked *marker* instead of the next
unmarked cell), the fetch of the next data bit is a right pass of its own, and
the wrap at the wall is the restore sweep again, only rarer. No entry saved
against `(3,9)`. (A program read back and forth instead of round a ring is
still universal, with each half the mirror image of the other, but the
machine then needs both the forward-order copy and the cursor of T1.)

**T3. Two forms instead of three, suffix form (hand).** If the unit carry is
a pure flip on two forms per letter (`1 ↔ 1<`, `b ↔ b^`, `c ↔ c<`), its last
left pass leaves the whole tape in rest form and nothing has to be restored;
every rest cell it meets on the left is copied as a unit, so markers print a
unit as well. With the count as in `(3,9)` (`A`: `1, 1< → X L`, `X → 1< R`,
`b^ → b L`, `b → b^ R`, exit on `c`) that is 6 + 7 entries on exactly eight
symbols `1, 1<, X, b, b^, c, c<, 0`, and 3 more for the walk from the wall to
the first `c`. Seventeen entries, six left for printing a separator. Breaks
there: in rest form *every* letter is a right-form for the carry state, so no
cell at the pointer can mean anything but "unit"; a separator token would need
a letter that never occurs in the carried range, with two crossing forms of
its own. The walk and a separator carry in the third state want the same
three entries (`1`, `b`, `c` going right) with different actions on `c`.

**T4. The queue on both sides of the program (hand).** With the output
appended at the far *left* and the data read on the right, the copy shuttle
grows towards the data: the cursor of T1 becomes a natural flip, the cells it
crosses are unmarked as it goes, and it ends on the next number. No restore,
no walk, no data front. Two versions, both broken:

- *One side at a time.* When the right side is used up the machine has to turn
  round, so the table must be its own mirror image with the two shuttle states
  exchanged. The crossing entries allow it (count and copy agree on history
  and tokens and are mirror images on markers), but the letters do not fit:
  unit tokens, history and markers in two forms each, a separator for each
  side and the blank are nine symbols, the count still needs a third state for
  its last pass (it must reach the left frontier without unmarking it, three
  crossing entries and a bounce), and the turn at the exhausted end has to
  cross the whole program without counting it.
- *Alternating sides, suffix form* (each side a queue of its own, the copy of
  one ending on the front of the other). Parity kills it: the copy that
  arrives from the far left leaves every cell to its left in the form it reads
  going *left*, and a count can only turn on the other form. So the state that
  counts on one side cannot be the state that copies for the other, and the
  two sides need four shuttle states.

**T5. `(3,9)` read as jobs, and the symbol that cannot go (hand; one trace
run).** After the `(2,17)` result (delete a symbol whose only job is a
restore, repair the encoding) the same question for `(3,9)`. Its 27 entries
by job, from the table and a trace of one cycle
(`scripts/trace39.py`, system `[[1,0],[0]]`, word `[0,1,0]`):

| job | entries |
|---|---|
| count | `A/1`, `A/1<`, `A/c>`, `A/b`, `A/b<`, exit `A/c` |
| unit shuttle | `B/1`, `B/1>`, `B/b>`, `B/c`, `B/c>` right; `B/1<`, `B/b<`, `B/c<` left |
| dispatch | `B/b`, then `C/b` (separator) or `C/1` (stop) |
| separator: right pass | `A/1> → c<`, `A/b> → b<`, `A/c> → 1<` (shared with the count), blank `A/1< → c>` (shared) |
| separator: return | `A/c< → 1 L C`, `C/c< → 1`, `C/1< → c`, `C/b< → b>`, bounce `C/c> → b> L B` |
| walk to the data front | `C/1`, `C/b> → b`, `C/c → 1 R A` |
| halt | `C/1>` |

No symbol is a pure dance symbol as `b3` was in `(2,18)`: every one is a form
of a letter, read in all three states. `B` treats `1` like `1>` and `c` like
`c>`; the pairs are kept apart by `A` and `C` only. Why each merge fails:

- `1 = 1>`: the separator's right pass is in the count state, and the count
  *turns* on a fresh unit where the separator pass must *cross* the units the
  shuttle left. Launched on a tape whose units are fresh, `A` runs a second
  count from the token, eating the range to its right.
- `c = c>`: `A/c` is the exit and `A/c>` the count's right pass, so the count
  crosses separators and never ends.
- no raw `b` (markers rest in the shuttle's right form): the count is
  unharmed (`A/b` and `A/b>` are the same entry), but then every rest cell at
  the pointer is a unit, as in T3, and nothing dispatches.

The structure behind it, which also explains T3. Three passes go right
across the data: the count's (stops on a fresh unit), the unit carry (crosses)
and the separator carry (crosses); a fourth, the walk, stops at the data
front. The unit carry's left pass is the last to touch a data unit, so the
form it leaves is the form a unit rests in, unless something restores it.
Hence one of three:

1. the separator carry shares the count's state and a restore puts the units
   back in a form the count turns on (`(3,9)`: the return pass in `C`, five
   entries, and a third form of `1`);
2. the separator carry shares the walk's state, and they differ on the first
   `c` (cross it, or stop on it);
3. the count's right pass moves to the walk's state (both stop at the data
   front), which frees the count state's right pass for the separator; but
   then the walk meets program and history cells in the form it consumes.

In each case one letter needs a third form, and with three letters that is
nine symbols. A discipline on programs does not remove any of the three: all
of them hold in every cycle that prints one unit and one separator.

### T6. The toggle core: count and both carries in 16 entries (run)

`(4,6)` traced (`scripts/trace46.py`). Its economies: the `1`-letter has two
forms with the blank as the left one; the data separator `c` is one symbol
(the unit carry turns it into a raw `b` and a four-step dance puts it back);
the separator carry is a state `D` whose right pass is the unit carry's,
differing only at the blank. `(3,9)` spends 3+3+3 symbols on its letters,
`(4,6)` 2+3+1.

Taking the last economy further: let the two carry states differ at the blank
and *swap on every marker they cross*. Then no dispatch state is needed, and a
program has two cell kinds, unit and marker.

    symbols  0 (blank; crossed unit)  1  x (unit, count going left; crossed y)
             p (marker)  d (crossed marker)  y (separator)

    A  1→x L A   0→x L A   x→0 R A   d→p L A   p→d R A   y→y L B
    B  1→0 R B   0→1 L B   p→d R D   d→p L B   y→x R B   x→y L B
    D  1→0 R D   0→y L B   p→d R B             y→x R D

`A` is the count: left over units to the first fresh `p`, turn, right to the
next data unit; `A/p` serves both as the turn and as the crossing on the way
right. `B` going left restores and launches on the first cell at rest: a unit
launches `B`, a marker launches `D`. Whichever state reaches the blank prints
(`B` a `1`, `D` a `y`) and `B` returns. So a number `n` prints every program
cell left of the `n`-th marker, in order away from the data (suffix form of
3.3 in `design.md`), each as `1` or `y` by the parity of the markers at or to
the right of it. A `y` or `x` cell in the program also prints.

Run: `scripts/lab38/toggle_core.py`, one cycle from the data front to a test
wall on 2775 random programs (up to 14 cells, random history, random later
data). The printed cells match the parity rule and the body is back at rest
in every one. This is a core, not a machine: 16 entries on six symbols, eight
entries and two symbols left for the stop, the way back to the data front,
the front mark and the halt.

What the core does not have, and why the eight entries do not obviously buy
it (hand):

- After the last carry the head is at the wall and every cell is at rest.
  All three states have an entry on a unit at rest (`A` consumes, `B` and `D`
  cross as carries), so nothing walks right over the program. A carry from
  the wall runs to the far blank and comes back to the wall.
- `A` from the wall, with a bounce `A/w`, is a quadratic walk (it eats the
  units one trip each), and it ends on the first `y`. But it crosses every
  marker and leaves it `d`; the count needs the markers beyond its reach
  fresh, and with all of them crossed every trip of the count runs to the
  wall. The only right-crossing that leaves a marker `p` is the free `D/d`,
  and no left pass leaves `d`.
- The number just read keeps its `y`, and a `y` in the history ends a count.
  `(3,9)` turns it into a unit in the walk's last step.

### T7. From the wall to the data front in the toggle core (hand)

Free after T6: `A/u`, `A/w`, `B/u`, `B/w`, `D/u`, `D/w` on two new symbols,
and `D/x`, `D/d`. What a way back has to do: leave every cell beyond the next
cut at rest (`B` reads them next, and launches only on cells at rest) and
every marker fresh (`p`), and end on the first data unit in `A`.

- **A pass that leaves the cells as they are.** Needs an entry
  `S/p → p R S`. All three `p` entries are taken and all three write `d`:
  the count's turn, `B`'s launch, `D`'s swap. A carry cannot leave a marker
  `p`, because `B` coming back would launch on it.
- **A carry, then a restoring pass.** Every restoring pass goes left and ends
  at the wall again (`B`), or turns on the first crossed separator (`A`).
- **Stopping `B`'s last return at the front.** `B` stops only on a cell at
  rest, and the last carry has crossed the front like every carry before it.
  A front symbol with its own crossed form does not help: the last crossing
  is the same entry as the first.
- **`A` from the wall** (T6): markers all crossed. A count that turns on
  crossed markers needs three marker forms (fresh, left, right), and then
  `B` finds the cells beyond the cut crossed and prints nothing.
- **Units of the program in their own letter** (`u`, `w` as a flip pair for
  `A`, `B`, `D`): five entries, and the walker still has to cross it.
- **Rest form of a body unit = the form `A` crosses going right** (data
  units `1/0`, body units `x/u`, crossed separator on a symbol of its own):
  the walk is then linear in `A`, 20 entries, but it is eight symbols before
  the wall, and the markers are still all crossed.

So the core has no way back, and the reason is one sentence: the three
states are the three passes that go right across the data (T5), each of them
writes on every marker it crosses, and the way back is a fourth such pass
that must not. `(3,9)` pays for it with the third form of `b` (`C/b> → b`).
`(4,6)` pays with the fourth state.

What would remove the way back instead of paying for it: the copy ending at
the data front. With carries going right, the return pass goes left and the
copy runs away from the data, so it ends at the wall. With carries going
*left* (the output on the far side of the program) the return pass goes
right, launches on the first cell at rest, and the copy runs towards the
data and ends at the front: the prefix form of `design.md` 3.2 with no
cursor. But then input and output are on opposite sides, which is T4.

### T8. Paying for the way back in the toggle core (hand)

Since the walker must be one of `A`, `B`, `D`, it has to read forms the
other two jobs of that state do not. Three ways to arrange that:

- **Walker `D`.** `D`'s carry entries are on the forms `B`'s return leaves,
  because every cell right of a launch has been restored by `B`. So `D` can
  walk only over a body left by some other left pass, and the only other one
  is the count's (`x`, `p`; then `D/x → 1 R D`, `D/p → p R D` would do, with
  a third marker form `q` for what `B` leaves so that `D` never meets `p` as
  a carry). That needs `A` to sweep the body leftward after the last carry,
  starting from the front. The last carry's return is `B`'s like every
  other, and nothing at the front can tell it apart.
- **Walker `A`, markers.** `A/q → p R A` with `q` the form `B` leaves: the
  walk makes the markers fresh as it passes. One symbol, three entries
  (`A/q`, `B/q`, `D/q`), and it works.
- **Walker `A`, units.** `A` crosses a unit going right only in the form its
  own left pass writes (`x`), and consumes a fresh one. So the form `B`
  leaves on a body unit must be `x` while the form it leaves on a data unit
  must be fresh, and `B` can only tell them apart by their crossed forms:
  body units `x/u`, data units `1/0`. Then `x` is no longer free to be the
  crossed separator, which takes a symbol of its own (`v`).

Total: `0 1 | x u | p d q | y v`, nine symbols, with `B` reading all nine.
Each saving I tried puts back what it takes out:

- data separator = a marker (no `y`, `v`): `A` must leave the number on a
  symbol it does not cross, and it crosses `q`. (It would also make every
  data separator swap the carry states, which a discipline could absorb:
  every block between two markers prints an even number of separators.)
- no body units (every program cell a marker): the history is made of
  consumed units.
- units restored by the walk instead (`r` for what `B` leaves, `A/r → 1`):
  data units are left `r` too, and `A/r` is then both the walk and the
  consumption.

So the toggle saves eight entries over `(3,9)` on the three carries and the
dispatch, and the way back costs three symbols instead of entries. As a
four-state machine the core plus a walker (`C/1`, `C/p`, `C/y → 1 R A`) is
six symbols and about 21 entries, which is `(4,6)` again and not a new cell.

### T9. The bubble walk: a way back with no pass (a whole cycle run; no supply)

No state can pass over the body, but one can carry a spare cell through it.
Symbols: the six of the core, `q` (the marker form `B`'s return leaves; `B`
and `D` cross `q`, `B` launches on fresh `p`, so `D/p` is free) and `u` (the
bubble). With the bubble on its left, `A` meets each body cell and swaps:

    unit    A/1 → x L A (the count's entry)   A/u → 1 R D   D/x → u R A
    marker  A/q → x L D                       D/u → p R D   D/x → u R A

Three steps a cell. The cell moves one place left, the bubble one place
right, and a marker comes out fresh. `scripts/lab38/bubble_walk.py`: 2000
random bodies of `1`/`q` cells, each ends with the body shifted, the markers
`p`, the bubble against the first `y` and `A` on that `y` (run).

Entries: core 16, `B/q`, `D/q`, and the four above: 22 on eight symbols.
Free: `B/u`, `D/p`, `D/d`.

**The front (by hand, then run below).** What `B` leaves at the front is `1`, `q` or `y`. The
walk swaps through the first two; on `y` it takes the count's exit `A/y`, and
`B` lands on the bubble, which is how the two cases differ (`B/u` against
`B/0`). A `y` at rest cannot be crossed to the right except by a carry, and
a carry comes back through the bubble's cell and goes on reading the
history. So the exit must not leave a `y`: `A/y → 1 L B`, the separator of
the number just read becomes a history unit. Then the walk does not stop at
the front. It runs on through the *next* number, and stops on that number's
separator, where `A/y → 1 L B` and then `B/u → 1 R A` put `A` on a unit (the
old separator), which it consumes: the count of the number after starts
there, one too high. Two cells, two entries, nothing left behind. The price
is in the system: every second number is skipped, which is deletion number
two, as in the tag systems the frontier machines simulate. That is 23
entries, and it leaves `D/p`, `D/d`.

The whole table, with everything but the supply of the bubble:

    A  1→x L A  0→x L A  x→0 R A  d→p L A  p→d R A  y→1 L B  q→x L D  u→1 R D
    B  1→0 R B  0→1 L B  p→d R D  q→d R D  d→q L B  y→x R B  x→y L B  u→1 R A
    D  1→0 R D  0→y L B  q→d R B  y→x R D  u→p R D  x→u R A

Run: `scripts/lab38/cycle_skip.py`, one cycle from the bubble beside a test
wall, through the walk, the skipped number, the count and the copy, back to
the wall, on 2887 random tapes (body up to 14 cells, history, a number to
skip, a number `n` to read, later data). In each the printed cells are those
left of the `(n+1)`-th marker by the parity rule, the body is back in place
with its markers `q`, and everything between it and the data is units.

**Where the bubble comes from (hand): it cannot be kept up.** The walk uses
one cell a cycle and moves the body one cell left. The only entry that
stops `B` at the left end is `B/u`, and it is the front's (`1 R A`). On a
wall `u` with a marker beside it, `u q` becomes `0 u` (`A/q`, a bounce
`D/1`, `D/x`): a bubble, at the cost of the wall and the marker. With
`B/u → p R A` and `D/p → u R D` the wall survives and only the marker goes,
but then the front gains a history marker each cycle. Either way the left
end loses a cell a cycle, so the cells have to come from the blank side,
and all three entries on `0` are taken and all three move left (`A/0` the
count, `B/0` the return and the unit, `D/0` the separator): a head on a
blank left of the program never comes back. The supply is the program
itself and it is finite.

What I tried for the supply, and where each stops:

- a second bubble going left with the reading, so that one cell goes back
  and forth and nothing drifts: `B`'s entries on the forms it meets going
  left are its restores, and every carry would have to cross the bubble;
- a shift pass going right (the letter of the last cell in the state): four
  entries on `1` and `q` in two states, which are the carry crossings;
- a wall `u` followed by a reserve of markers, one spent a cycle and one
  gained at the front: the reserve is finite, and the count then indexes the
  history before it reaches the program.

### Where the third attempt stands

No `(3,8)` machine. What is new since the first two attempts:

1. **The toggle core** (T6, run): count, unit carry, separator carry and
   dispatch in 16 entries on six symbols, against 24 in `(3,9)`. Its system
   is the suffix form of the nested system with every cell printing, `1` or
   `y` by the parity of the markers on its data side. Whether that system
   is universal is not settled (a run of markers prints `y 1 y 1 …`, so an
   address costs half a separator; in suffix form small numbers print the
   most, so the padding numbers have to be large).
2. **Why it stops** (T7, T8, hand): with the three states spent on the three
   passes that cross the data, the way back to the data front is a fourth,
   and it costs a third form of the unit, of the marker and of the
   separator: nine symbols. As four states the same core is `(4,6)`.
3. **The bubble walk** (T9, a whole cycle run from a bubble placed by
   hand): a way back in five entries and one third form, which also shows that a walk that overshoots by one
   number is not a fault but deletion number two. It fails on supply: it
   needs a fresh cell on the far side of the program every cycle, and no
   state can work a blank there.

What a `(3,8)` on these lines would need is one of: an entry on `0` that
does not run away to the left (all three are the count's and the two
prints); a carry whose return can be stopped at the data front; or a system
in which the copy ends at the front (prefix form, or output on the far side
of the program) and which still has one queue.
