# Machine checks

[`check_7x3.py`](check_7x3.py) runs the [seven-state ternary machine](../7x3.md)
against an independent parity queue, compares tapes at every turn, checks
two inputs using every entry, and verifies all four tile schedules.

[`check_3x7.py`](check_3x7.py) checks the [three-state transfer](../3x7.md)
against the same queue with a direct cyclic program. The two example inputs
exercise every move instruction and both kinds of empty queue.

## Invariant checks for the 2-tag machines

Small Python simulations that assert, as whole-tape equalities, the stage
boundaries of one cycle on random 2-tag systems. They are how the stage
lemmas of a proof were tested before being written in Lean.

- `sim39.py` — Kudlek and Rogozhin's `(3, 9)` (proved in
  `lean/Universality/M3N9.lean`).
- `sim218.py` — Rogozhin's `(2, 18)`; the invariants are stated in
  [`../2x18.md`](../2x18.md), not yet in Lean.
- `sim74.py` — Rogozhin's `(7, 4)`.
- `sim216.py` — the three probes of [`../2x16.md`](../2x16.md) section 4:
  the single-cell machine P and the designs H3 and HY, one cycle each.

Run with `python3 <script>`; each takes a few seconds.

## `lab45/`

The scratch interpreter and the runs behind [`../4x5.md`](../4x5.md): `tm.py`
runs a table from any cell of a tape (`utmost run` starts at the left end),
`u20.py` and `u20var.py` are the 20-instruction `(5, 5)` machine and its
variants without state `E`, `skeleton.py` the 16-instruction `(4, 5)`
skeleton, `zipper.py` the shuttle design, `nondestr.py` the tokens that are
never destroyed, and `rz46.py` and `std.py` are helpers. Kept as written by
the agent that made the attempt; the tables, tapes and step counts are in the
note.

## `lab214/`

The two checks behind [`../2x14.md`](../2x14.md), ais523's `(2, 14)` machine
(2023). `probe.py` runs the machine against a Grill Tag reference on the
wiki's example and on random systems, with an encoder written from the prose
of the Stack Exchange answer (100 s for 400 systems). `genera.py` compiles
Genera Tag with modulus 2 and productions of length two into Grill Tag by the
numbers of the esolangs page and compares the two word by word (6 s for 200
systems).

## `binary14/`

The check behind section 7 of [`../14x2.md`](../14x2.md), haskallcurry's
`(14, 2)` machine (2026). `check.py` is written from the table and the tape
layout alone: it runs the machine against a reference queue of bits on 3,000
random command strings, comparing the queue after every command, and against
the word queue of `lean/Utmost/WordQueue.lean` on 300 random programs of
price 2, 4 and 8, comparing at every site boundary (2 minutes).
`check45.py` is the same for haskallcurry's `(4, 5)` machine
([`../4x5-machine.md`](../4x5-machine.md)): the example of their guide, 3,000
random command strings against the bit queue in that table's order (the
delete first, and the two ways to halt), and 300 random word-queue programs
with the letters of a site before its idle pairs and, for contrast, after
them (1 minute).
`GeneraToCounterCheck.lean` runs the compiled table of
`lean/Utmost/GeneraToCounter.lean` by `#eval` on two Genera Tag systems of
three symbols, one that halts and one that does not, and finds the packets
of each generation in the queue (from `lean/`,
`lake env lean ../universality/scripts/binary14/GeneraToCounterCheck.lean`,
7 s).

## `binary13/`

The check behind [`../13x2.md`](../13x2.md), haskallcurry's `(13, 2)`
machine (2026). `check13.py` is written from the table and the tape layout
alone: the two runs of their guide (68 and 1,168 moves), then the machine
against a reference parity queue (a pop that halts on the empty queue, a
push of `101` or `0101` by the parity of the zeros in the queue) on 3,000
random command strings, comparing the queue after every command.

`halfpush.py` (7 s) is the parity queue on the layouts of `(3, 7)` and
`(7, 3)`: the push as two half pushes against the push itself, the tables
`T37PQ` and `FH73` (21 instructions each, no halt) against pop and half
push, and `SEP74`, a `(7, 4)` table with a separator symbol and a halt.

`tablesearch.c` with `tablesearch_tests.py` looks for a `(7, 3)` table
that does have the halt: rows `A` and `B` and the carriers fixed, eleven
entries free and chosen as tests first read them. Sixteen cases; at the
speed of `FH73` each runs out in under four minutes and finds none, and
without the halt the same search finds `FH73`. Usage is at the top of the
Python file.

## `lab122/`

The parity queue at `(12, 2)` ([`../12x2.md`](../12x2.md)).
`cyclesearch.c` is a lazy table search whose tests are whole cycles on the
`(13, 2)`'s layout, judged by the system (register as its prefix XOR, queue
exact, a pop of the empty queue halting before the next turn); 864 tests.
Usage at the top of the file; the control in the notes finds the `(13, 2)`
and four relatives in about 12 s. `flessend.py` tries every `I0` in a table
without `F` (none ends a push). `out/` holds the run logs, among them the 22
halt-free twelve-state tables.

## `lab54pq/`

The parity queue at `(5, 4)` ([`../5x4-parity.md`](../5x4-parity.md)).
`bench.py` (4 s) runs a table on layout M (queue left of a separator `x`,
register right of it, swept toward the queue) against the reference parity
queue on 2,000 random cyclic programs, comparing the queue at every turn and
the halt by command; it holds `M64`, the six-state table (22 instructions and
the halt). `searchm.c` with `searchm_tests.py` is a lazy search on the same
layout in the manner of `binary13/tablesearch.c`; usage at the top of the C
file. Fixed entries are passed as `s,k,w,d,n` arguments (in zsh, `${=FIX}`).

## `after-14x2/`

The bench behind [`../after-14x2.md`](../after-14x2.md). `strict.py` runs
eight tables from their strings against the queue systems they are said to
run, comparing the queue after every command and the halt by command and
entry: at `(7, 3)` the four tables whose append normalizes the first cell
(`N1`, `M1`, `N0`, `M0`) and `FOLD` with the bounce as the halt, at `(3, 7)`
`G37` with command 0 at a closed gate as the halt and `X37`, the bit queue
with a gate in 21 entries and no halt. It also checks the reading of `N1`'s
system as a queue of numbers (20 s).

## `lab44/`

The probes behind [`../4x4-3x5.md`](../4x4-3x5.md), `IPQ44`'s integrating
parity queue (`(4, 4)`). `sys_ipq.py` is the system as lists and checks its
base-`(1 + x)` form; `particles.py` and `pascal.py` check the particle and
closed Pascal-recurrence forms against it (500 and 400 random programs).
`explore.py`, `survey8.py`, `lens.py`, `attractors.py` and `stability.py`
are the forward probes (sensitivity, all length-8 programs, settling on
cycles, perturbing fixed points); `fixedpts.py` finds one-period fixed
points by GF(2) linear algebra. `backward.py` computes a program's halting
set as the backward closure of the halts (a push is injective with a local
inverse), `check_backward.py` checks it against forward runs,
`survey16.py` runs it on every length-16 program with 6 or 7 pushes (1 s),
`ray.py` checks a halting family under a program that drifts up, and
`residuals.py` counts residuals of a halting set. Each runs in seconds.

## `bintag/`

The bench behind [`../binary-tag.md`](../binary-tag.md): `bintag.py` runs a
binary tag system as letters, as chunks and as its phase queue and checks
the views against each other, builds Neary's `u` (STACS 2015, Table 1) from a
cyclic tag program and checks it against a cyclic tag reference; `growth.py`
measures how long Neary's word gets per simulated step. Each runs in under a
second.

## `reversible/`

The probes behind [`../reversible.md`](../reversible.md). Each queue system
is one pass of a region against a cyclic program at a given read shift.
`garbage.py` and `eternal.py` look for garbage that survives every sequence
of shifts from a set (section 2), `coset.py` restricts the sets to cosets of
a subgroup and asks for growth and alignment (sections 3 and 4;
`COSET_WHOLE_ONLY=1` for `H = Z_P` alone), `phaselock.py` and `halfshift.py`
are the side probes. For `V37b`, `v37b_coset.py` is the same scan in group
form with the exact one-region model, `v37b_sample.py` samples programs at
large `P`, and `v37b_packets.py`, `v37b_census.py`, `v37b_rows.py`,
`v37b_wire.py`, `v37b_zeros.py` are the packet probes of section 6, the
rows and the wire at the letter level. All run in seconds to a few minutes on the Mac.

## `12x2-reader/`

The search behind [`../12x2-reader.md`](../12x2-reader.md): is there a
register reader of four states and two symbols whose exit leaves no `0 0`,
so that the `(13, 2)`'s `F` could go? `readers.c` is a lazy search that
imposes no layout on the register: probes are all strings up to a length,
a probe that breaks the cycle's rules is dropped, and a branch is cut when
the command words already produced plus the undecided probes cannot reach
all `2^N` of period `N`. Its header lists the arguments (walk mode, left
moves, exits, a split of the tree for several cores); the controls of mode
1 finish in 15 s, the main runs in 10 s to 5 minutes. `readers eval`
(compiled with `-DNR=5` for five states) and `evalreader.py` score one
table under the same rules (the controls of section 2.3, under a second). `out/` holds the run lines and the 40 control
tables.
