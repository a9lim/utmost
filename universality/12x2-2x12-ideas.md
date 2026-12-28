# `(12, 2)` and `(2, 12)`: ideas from the extremes lane

Started 2026-12-28. Lane on the two extreme open cells below the universal
antichain, `(12, 2)` (after haskallcurry's `(13, 2)`, [`13x2.md`](13x2.md),
[`12x2.md`](12x2.md)) and `(2, 12)` (after the `(2, 13)`, [`2x13.md`](2x13.md),
[`grill/recut-2x12.md`](grill/recut-2x12.md), [`2x12-parity.md`](2x12-parity.md)).
Sibling lanes the same night have `(7, 3)`/`(3, 7)`, `(5, 4)`/`(4, 4)` and
non-tag systems.

Marks: **[ran]** run here, **[hand]** argued by hand, **[open]** not
settled, **[dead]** a design that broke, with the point where it broke.

Scratch scripts: `scripts/lab1222/` (bench and probes).

## Log

### 1. A far end that sees one kind of arrival runs a one-counter machine **[hand]**

`grill/recut-2x12.md` left as lead 3 "a far end that never meets state 0":
design J (11 symbols, 19 entries with the halt) would leave five entries
spare at `(2, 12)` if a universal system fitted its skeleton. J runs the
system "dequeue `b`; if `b = 1`, `c_k` times: invert the queue and append
`1`" (ais523's BIX Queue subset `da vt`, with `c_k = m_k + 2`).

It cannot be universal, and neither can anything of its shape:

- *J itself.* An odd `c` appends `1(01)^k` after inverting the rest, an
  even `c` appends `(01)^j` without inverting. The appended part of the
  queue always ends in `1`, an odd production turns its last `1` into `0`
  and then writes a `1`, an even one writes a `0` after the last `1`. So
  every junction alternates and everything ever appended is one
  alternating string ending in `1`, fixed by its length `N`. Once the
  initial word is read the system is `N` odd: `N -> N - 1 + c_k`; `N` even:
  `N -> N - 1`; halt at `N = 0`. A one-counter machine with a finite control
  (the program position): its halting problem is decidable.
- *Any skeleton of that shape.* Suppose every trip that reaches the far end
  arrives in the same state and applies the same map to every cell it
  crosses (to keep information the map is the identity or inversion), and
  the far end is a finite automaton driven by arrivals. Then the `i`-th
  appended cell holds `f(i) xor [inverting](T - i)` where `T` is the
  number of arrivals so far and `f` is eventually periodic. Its value
  depends only on `i` mod a period and on `N = T - i` mod 2, so after the
  initial word the queue is again one counter `N` with a finite control.

So a far end has to see at least two kinds of arrival (or a crossing has
to treat cells differently by something it carries), which is what costs
the six letter entries in `recut-2x12.md`. Lead 3 is closed.

### 2. The 22 halt-free tables at `(12, 2)` have no rare entry **[ran]**

Bench: [`scripts/lab1222/pq.py`](scripts/lab1222/pq.py) (the layout of the
`(13, 2)`, the parity-queue reference, a run loop with a hook on every
entry read). The brief's "one edit away" idea for these tables: an entry
read only in a situation that upstream's programs never meet before the
drain (an empty or short queue) could be given to the halt, and the system
would change only where it does not matter.

- [`rare.py`](scripts/lab1222/rare.py): over 300 random runs per table,
  the shortest queue on which each entry is read. 22 of the 24 entries of
  every table are read on the empty queue already; `B1` from length 1 and
  `I1` from length 2.
- [`rare2.py`](scripts/lab1222/rare2.py): the longest queue on which each
  entry is read (queues of 3 to 10 words, 40 commands). Every entry of
  every table is read on queues of length 6 or more.

So each entry is in ordinary use at every queue length, and no single
replacement by the halt leaves the running system alone. (Tables 9 and 19
of `out/s2_nohalt.txt` also go wrong on some longer runs; they pass the
search's short tests only.)

### 3. Why `P` cannot share a state, said once more **[hand]**

With all 24 entries of the 22 tables in use, a twelve-state halt needs
the work in 23 entries, and the halt's look (`P1 = 1LL` after a front
`0`) in an entry that is already there. A look reached on the cell after
the front `0` reads `1` on a nonempty queue and the blank on the empty
one, so it needs a state `X` with `X1` a return and `X0` free. `X0` is
free only if `X`'s own job reads nothing but `1`s, and every job on this
layout reads both symbols (the walks, the register, the split `F`, the
pop). So the only ways out are a job that reads one symbol, or a front
that is never `0` (then `J0` is the halt). Encodings with an all-`1`
front were costed by hand:

- *Words `1` and `101`* (the parity queue's words `1`, `01` with `01`
  written `101`; a queue in `1(1|01)*`). The front is `1` and `J0` is the
  halt for free, and the marker never sees `0 0`. But the pop needs a
  look and a write after it (`D`, `J`, `K`, and `Z` to write the marker on
  a popped `1`): four states where the `(13, 2)` has three, and the
  tokens grow to `1101` and `101101`, which the end of the push no longer
  writes with the pop's states. Fourteen states before the token. **[dead]**
- *Words `1 0`, `1 1 0`*: front `1`, no `0 0` inside, unambiguous end,
  but the push walk counts `1 1` patterns, six states. **[dead]**
- *Pairs `1 b`* (the register's own format for the queue): front `1`,
  `J0` the halt, but the parity walk needs four states, and the push has
  to write six or eight cells. **[dead]**
- *A two-cell marker `0 1`*: no `0 0` at the marker, but the pop writes
  three cells and still needs a look for the empty queue: four states.
  **[dead]**

The `(13, 2)`'s queue alphabet `(1|01)*` is what lets three states count
and find the end and three more pop and look; every recoding that gives
the pop a free halt gives back more than a state elsewhere.

### 4. Two ways a parity queue goes degenerate **[hand]**

Found while trying to make the pop's halt free at `(12, 2)`; both apply to
any cell.

- **Tokens of equal length give an affine system.** Suppose a push appends
  one of two tokens of the same length, chosen by the parity of the zeros,
  and a pop removes one cell. Then the queue's length after any stretch of
  program is fixed by the program, the halt (a pop of the empty queue)
  depends on the length only, and each new token's bits are affine over
  GF(2) in the queue's bits (a parity is a sum). So the halting set is
  decidable. Upstream's proof gets its non-linearity from `T` being one
  bit longer than `S` ("the data is only which tokens are short", and a
  letter "shifts the shared interior by its address"). Any recut of the
  parity queue has to keep the tokens of different lengths; a variant whose
  tokens become equal under a recoding of cells is dead before it is built.
- **A pop that never leaves a front `0` gives one counter** (on queues in
  `(1|01)*`). Then `J0` would be the halt for free. Read the queue as units
  `1` and `1 0` (each `0` joins the `1` before it); the tokens are two
  units each (`S` adds `1, 10`, `T` turns the last `1` into `10` and adds
  `10, 1`). A pop that removes a fixed number of units is the equal-length
  case above. The cheap pop that does leave a `1` in front, "remove up to
  and including the first `0`" (`D0 = 1RP`, `P1 = 1LL`, `P0` the halt, `J`
  gone), removes one block per pop whatever its length, so the number of
  zeros, which is all a push reads, is a counter that pops decrement and
  pushes raise by one or two: a one-counter machine. That table would have
  twelve states and the halt (if `I0` routes the end of the push, which the
  missing `J0` makes awkward), so the budget is there; the system is not.

### 5. Ideas checked and set aside at `(12, 2)` **[hand]**

- *Halt on a push onto the empty queue* (with the pop of the empty queue a
  no-op, as in the 22 tables). For upstream's programs it would do: their
  queue is long until the drain, and a drain ends in pushes onto the
  emptied queue. But on this layout the push walk crosses the marker as a
  zero, so a push onto the empty queue reads exactly as a push onto a queue
  with an odd number of zeros (`B` on the first blank, `I0`). **[dead]**
- *haskallcurry's carry-one start* (their `(4, 5)`: drop the register's
  unchanging prefix "zeros, then a one", begin the sweep with carry one,
  and the failed dequeue reaches the start state on a blank, which is the
  halt). In five symbols the start state's blank entry is free because the
  register and gap are other digits. In two symbols the reader's `0`
  entries are its exits (`U0` push, `W0` pop), and a carry-one start
  without the creeping left end needs a state to step over the first
  blank; with the creep, the neutral pair is read with carry one and
  becomes `1 1`. Nothing is freed. **[dead]**
- *Halt on a pop that finds a `0` at the front* (`J0` the halt, `P` and its
  look gone). Twelve states, but every token holds a word `0 1`, and with a
  pop in the cyclic program each word reaches the front after finitely many
  pops (the queue is FIFO), so every run whose program has a push and a pop
  halts: the halting set is decidable. **[dead]**
- *The delimiter detour without "every push follows a pop".* In
  [`12x2.md`](12x2.md) item 2 (the exit writes `v_n = 1`), the first
  `n - 1` values run on their own and the command is the complement of
  `v_(n-1)` after the sweep, so at every push `v_(n-1) = 1`, which is what
  the detour over the delimiter needs. That design drops the program
  condition "every push follows a pop", not only the delimiter's double
  zero. It still pays a fourteenth state (`Y`), and the marker's double
  zero keeps `F`, so it frees nothing at `(12, 2)`; it would matter to a
  design that wants pushes in a row. **[hand]**

### 6. A second `(2, 13)` table, and what its coincidence does not buy **[ran]**

`scripts/lab1222/fd213.py` (about 90 s): Grill Tag as `a vtvt fd` on the
`(2, 13)`'s symbols, with three entries changed:

`cRBaLB3LA2RA6RA7RA8LA9LA6RA7RA6RBcLAbLA_1LA7RB2LA2RB2LB2RA4LB5LB7RB6RB---0RAbRB`

- The closing command crosses extending letters without inverting
  (`(A, x) = a R A`, `(A, X) = A R A`), and the word's last `0` lives in the
  end mark (`(A, e) = a R B` opens by turning it into a transit `0`).
- Run `n` is the command string `1^(2n) 0 0`. The mark row is the mode flag
  as a count: all `>` is idle or extending, and each `<` at its right end is
  a 0-command owed before idle (a dequeued `0` leaves two, closing an
  extension one), so a 1-command meeting a `<` turns back. After a run's
  last `0` the register's spurious `1` is the next dequeue. My first
  encoding (`1^(2n) 0`) drifted by a run after two blocked dequeues in a
  row; reading the trace is what showed the counter.
- Against the Grill Tag reference on 400 random systems with
  `sum(2n + 2)` a power of two: 211 halt exactly when the reference word is
  `0` (it empties one dequeue later), 189 run on, 63,121 words compared,
  all 26 entries read. A variant of the `(2, 13)`, not a frontier move.

What it was for: in this table `(A, x) = (A, i)` and `(A, X) = (A, I)`, so
idle and extending letters differ in state `B` only, where the conflict is
the one the recut's letter count names: state `B` on a resting letter is
both the dequeue (at the head) and the inverting crossing (in extending
mode). The mark row cannot tell them apart for the letter, since its idle
and extending forms are the same (all `>`); the mode lives in the letters.
Merging the forms would need the row to deliver a different state to the
word in the two modes, and with two states that state is the closing
crossing's. So the coincidence does not save a symbol. **[dead]**

## Where this leaves the two cells

- `(12, 2)`: every halt-free 12-state table of the parity queue reads every
  entry on long queues (§2), so a halt cannot replace a rare entry. The
  halt-adding edits that fit twelve states (§4, §5) each make the
  system decidable: a one-counter machine, a system that always halts, or
  an affine one. The open shape is a different queue whose push walk needs
  one state fewer than `A B I` (pops are already at the minimum, `D J P`
  with `P` doing the look, §3), or a register cheaper than `U V W X`.
- `(2, 12)`: the single-arrival far ends (design J, recut leads 2 and 3) are
  closed by §1, and the second `(2, 13)` (§6) confirms rather than breaks
  the letter count. What the recut left open is still open: the gap is one
  symbol on both letter schemes, and the speculative lead is a design in
  which the word's armed 1-cells act as a second register (recut lead 1).
