# `(4, 5)`: the machine (haskallcurry, 2026-12-27)

On the afternoon of 2026-12-27 `haskallcurry/UTMs` published a standard
universal machine with four states and five symbols, with a proof in Lean
and Mathlib (`UTMs/FourFive/`, `docs/FourFive.md`, commits `59d5566` and
`a5150a3`). It is below Rogozhin's `(4, 6)` and Neary and Woods's `(5, 5)`,
and its 20 entries are the smallest table of any standard universal machine
on the antichain; the least had been 24.

It was proved here the same day, in this repository's definitions and
without Mathlib: `Utmost.M4N5.uniformWitness`
(`lean/Universality/M4N5.lean`). This note says what the machine is, where
it comes from, and what was checked. The attempts made here before it are in
[`4x5.md`](4x5.md), [`grill/recut-4-5-*.md`](grill/) and
[`grill/system-4x5.md`](grill/system-4x5.md).

Marks: **[ran]** run or built here, **[hand]** worked out by hand from the
table, **[read]** taken from their guide.

## 1. The table

    0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA

| | `0` | `1` | `2` | `3` | `4` |
|---|---|---|---|---|---|
| `A` | `0RC` | `3LA` | `4LA` | `1LA` | `2LA` |
| `B` | `2LA` | `3RB` | `4RB` | `1RB` | `2RC` |
| `C` | halt | `3RD` | `4RD` | `2RC` | `1RB` |
| `D` | `1LA` | `3RD` | `4RD` | `3RA` | `3LA` |

19 instructions and the halt, all 20 entries read by one run of nine cells
**[ran]**. It starts in `A` on the blank left of a finite word over
`1 2 3 4`.

## 2. Where it comes from

Their guide names its starting point **[read]**: the table `T45a'` of
[`grill/system-4x5.md`](grill/system-4x5.md), written here on 2026-12-26,

    0RB3LA4LA1LA2LA_1LA3RB4RB1RB2RC_---3RD4RD2RC1RB_2LA3RD4RD3RA3LA

with three entries changed **[ran: the two strings differ in exactly
these]**:

| entry | `T45a'` | theirs | what the change does |
|---|---|---|---|
| `(A, 0)` | `0RB` | `0RC` | the sweep over the register starts with carry one |
| `(B, 0)` | `1LA` | `2LA` | an append at a closed gate writes a `2` |
| `(D, 0)` | `2LA` | `1LA` | an append at an open gate writes a `1` |

`T45a'` was the one table of the `(4, 5)` attempts that fitted, 19
instructions and a halt, on the toggle layout: one state goes left and turns
every cell from low to high or back, so three states going right can use the
same entries on the register and on the queue. What it ran was "System Z",
and that note could not show System Z universal: its section 6 found a
volume law and no way to code blocks, and section 6.5 lists the swap of the
two appended digits as a variant "not examined further". The swap is the
step that was missing. With it the system is no longer Z: it is the queue
of bits that their `(14, 2)` machine runs ([`14x2.md`](14x2.md), section 7),
which they had already proved universal that morning.

The other change moves the halt. In `T45a'` a delete on the empty queue
turned `A` round on a blank into `B`, an entry with a job. With the turn
going into `C`, the same event reads `(C, 0)`, which nothing else needs as
long as an append at an open gate has data behind it (section 4).

## 3. How it works **[hand, from the table; the Lean proof says the same]**

The symbols are two digits in two forms: `1` and `2` are low zero and low
one, `3` and `4` high zero and high one. At rest:

    _  register (3 4)  gap (1 … 1)  gate (3 or 4)  data (1 2)  _

with the head on the blank at the left, in `A`.

- **`A` is the only state that goes left**, and it toggles every cell it
  crosses. A state going right that only wants to pass a cell toggles it
  too, so a trip there and back leaves it as it was.
- **The register** is ais523's prefix-XOR register in high digits, without
  its leading zeros and its first one (those cells never change, and all
  they do to the rest is make the sweep start with carry one, which is why
  the turn goes into `C`). `B` is carry zero and `C` carry one; they write
  low digits, and `A` raises them again on the way back. The state that
  leaves the register is the command: `B` appends, `C` deletes.
- **The gate** is the one high cell among the low ones right of the
  register. To `B` it is one more register cell: on a closed gate `3` it
  stays `B`, on an open gate `4` it becomes `C`. So an append reaches the
  data as `B` or, one cell later, as `D`, and writes `2` or `1` on the first
  blank.
- **A delete** leaves the register as `C`, becomes `D` on the first cell of
  the gap and runs to the gate. An open gate it closes (`3LA`). A closed gate
  it steps over to the right *as `A`* (`3RA`), and `A` then does to the first
  digit what it does to every cell: it raises it. A `1` becomes `3`, a
  closed gate; a `2` becomes `4`, an open one. On the way back `A` lowers
  the old gate into the gap. The test of the digit costs no entry.
- **The empty queue**: after a closed gate with no data, `A` is on a blank.
  That is the entry of the turn at the left end, `0RC`, and `C` on the next
  blank halts.

Read a digit `1` as the bit `1`, a digit `2` as the bits `0 1`, and an open
gate as one more `1` in front. Then a delete removes exactly one bit and the
gate is open exactly when that bit was a `0`; an append adds `1` after a `0`
and `0 1` after a `1`. That is the bit queue of the `(14, 2)`, with the
delete before the appends where that machine has it after, so the command
string on the tape is the string of runs `A^k D` with its last `D` moved to
the front.

## 4. The second way to halt

An append at an open gate reads the cell after the gate in `C`. With no data
there, `C` reads a blank and the machine halts with the queue not empty
(the queue is then the single pending `1`). Their proof excludes it for the
programs it compiles: every append has at least three deletes after it
(`Safe`). Here that needed one change to the compile of the `(14, 2)`: a
site of the word queue is `n` pairs of runs, some sampling a letter and the
rest idle, and the `(14, 2)` has the idle pairs first. With the letters
first, every append is followed inside its own site by its run's delete and
at least one idle pair, and those three deletes all fall on the block the
site is reading, so two more bits are behind the gate when the append
crosses it.

**[ran]** With the `(14, 2)` order 5 of 300 random word-queue programs halt
early; with the letters first, none (`scripts/binary14/check45.py`).

## 5. What was checked here before the proof **[ran]**

`scripts/binary14/check45.py`, written from the table and the layout and not
from their proof or tools:

- the example of their guide, the word `434132222`: halts at step 427 in
  this repository's count (426 instructions and the halt), all 20 entries
  read, final tape `0112333333333330` with the head on the last blank;
- 3,000 random command strings of length 1 to 32 on random queues, against a
  reference bit queue: 594,821 comparisons of the queue and the gate, 1,108
  halts on the empty queue and 362 at an append with nothing behind an open
  gate, each on the command where the reference puts it;
- 300 random word-queue programs of price 2, 4 and 8 with the letters first:
  1,984 comparisons at site boundaries, 142 halts on empty data, no other
  halt;
- `utmost parse` reads the string back as 4 states, 5 symbols, 19
  instructions and a halt.

## 6. The proof here

`lean/Universality/M4N5.lean` and `M4N5/{Machine,Reader,Queue,Runs,Blocks,Interpreter}.lean`,
about 1,450 lines, working notes in
[`grill/lean-4x5-machine.md`](grill/lean-4x5-machine.md).

- `wordWitness : WordQueueWitness machine`, and from it
  `uniformWitness = wordWitness.toUniform`: the chain from binary Turing
  machines is the one the `(14, 2)` uses (bridge 5 of
  [`README.md`](README.md)), with the same program and data.
- The machine half is theirs carried over: the register (`Reader.lean`, on
  the lemmas of `M2N14/Register.lean`), the gate (`Queue.lean`: `push`,
  `close`, `pop`, `empty_pop`), a run and a chunk of runs under `Safe`
  (`Runs.lean`).
- Not carried over: their compiler from packets to commands and their
  numerical readout of the halted tape (`Packet`, `Input`, `Universal`,
  `Read`, `Effective`, `Complete`). So what is proved here is the halting
  equivalence, which is what `UniformUTMWitness` asks, and not their
  statement that the tape left behind holds the answer.
- The list-only half of the `(14, 2)` proof moved to
  `lean/Utmost/BitQueue.lean`, which both machines now use. `M14N2` proves
  what it did.
- `#print axioms` of `uniformWitness` and `witness`: `propext`,
  `Quot.sound`. The default build is 184 jobs, no warnings, no `sorry`
  **[ran, on the Mac, incremental]**.
- Kernel-evaluated runs (`decide +kernel`): their example, not halted after
  426 steps and halted after 427 on the tape their file states; three tapes
  through `encodeTape` (5, 35 and 257 steps); two through `wordWitness`
  with a letter sampled (6,077 and 8,205 steps).

Their project was not built here.
