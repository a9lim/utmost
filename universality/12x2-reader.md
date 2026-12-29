# `(12, 2)`: a register reader whose exit leaves no double zero

Started 2026-12-29. Lane on the first of the three doors in
[`12x2.md`](12x2.md) §3: a reader of the register, in two symbols and four
states (or three and one shared entry), that does ais523's job and exits
without leaving `0 0` at the delimiter, so that the `(13, 2)`'s split `F`
could go and its state hold `P`.

Earlier notes: [`12x2.md`](12x2.md), [`12x2-2x12-design.md`](12x2-2x12-design.md),
[`12x2-2x12-ideas.md`](12x2-2x12-ideas.md), [`register-transfer.md`](register-transfer.md),
[`cheap-queue.md`](cheap-queue.md), [`13x2.md`](13x2.md).
Scripts: [`scripts/12x2-reader/`](scripts/12x2-reader/).

Marks: **[ran]**, **[hand]**, **[open]**, **[dead]** (with the point where
it broke).

## 0. What the door needs, read again **[hand]**

Names are the `(13, 2)`'s. Layout, left to right: blank, register,
delimiter `0`, gap `1^g`, marker `0`, queue in `(1|01)*`, blank.

`F` exists because `M0` meets three different double zeros:

| where | cells, left to right | who makes it |
|---|---|---|
| left end | blank, blank, first marker `1` | always there |
| delimiter | `v_n = 0`, delimiter `0`, gap `1` | the push exit (the reader) |
| queue marker | gap `1`, marker `0`, front `0`, `1` | a pop of a `1` with `0 1` behind it |

`M0 = 1LF` writes a `1` on the left zero and `F` reads one cell further:
`F0` is the left end (the creep turn), `F1` is either repair. The reader is
responsible for one of the two repairs only. A reader with a clean exit
removes the delimiter row; the marker row stays, and with it `M0 = 1LF`,
`F1` and the state `F`. So the door has two halves, and this lane's brief
(and 12x2.md §3) says as much: "`F` can go once the marker's double zero is
also gone". Section 1 is the reader, section 4 the marker.

With both gone, the 24 entries of twelve states would be

| job | entries |
|---|---|
| reader `U V W X` | 8 |
| return walk `L0 L1 M1`, turn `M0` | 4 |
| push walk `A B I` (with `I0` starting the end) | 6 |
| pop `D0 D1 J0 J1` | 4 |
| look `P1`, halt `P0` | 2 |

which is all 24, with nothing left for the push end (it has to thread
through entries the other jobs own, as in the `(13, 2)`) and nothing for
either double zero.

## 1. The reader's job as a relation on cells **[hand]**

Fix the return walk at its minimum: `L0 = 0LM`, `L1 = 1LL`, `M1 = 1LL`,
and `M0` the turn, an instruction into a reader state. These three entries
are forced (the walk crosses the queue, the marker, the gap and the
register and changes none of them), and with `F` gone `M0` is the only
entry that can see the left end.

The reader is a table on four states (`R`), entered by `M0`. It is correct
on a set `S` of register strings when, for every `r` in `S`, the cycle

    blank^inf  r  0  1^g ...     head: L on the gap's first cell

does the following:

1. `L`, `M` walk left and turn at the first `0 0` they meet; `M0` starts
   `R`.
2. `R` never reads a cell right of the delimiter, and leaves by one of
   three exits: into `A` moving right off the delimiter (push), into `D`
   moving right off the delimiter (pop), or into `B` moving right onto the
   delimiter while it holds `0` (push; `B0 = 0RI`, `I1 = 1RA` then put `A`
   on the gap as before, the route of `sep12`'s `Z0 = 1RB`).
3. The register left behind, `r'`, is again in `S` (up to blank cells on
   its left), and the walk of the next cycle turns at its left end, not
   inside it. That is the clean exit: `r'` has no `0 0` and does not end in
   `0`.
4. The commands over successive cycles are programmable: for some period
   `N` every one of the `2^N` command words of period `N` is the eventual
   command sequence of some `r` in `S`.

Item 3 says that every register the reader ever sees is a word of
`(1|01)*` (no two zeros together, last cell `1`), and the delimiter, read
as a `0` followed by the gap's `1`, looks exactly like a register letter
`0 1`. So the reader has to know from its state alone where the register
ends.

## Log

### 2.1 ais523's reader cannot be cleaned by changing its transducer **[hand]**

In pairs `1 b` with marker states `U W` (exit on `0`) and value states
`V X` (one bit of state, the running command), the cell left of the
delimiter is always the last value cell, written as `f(p, b_n)` by the
value state of parity `p`. Item 3 makes every register end in `1`, so
`b_n = 1` from the second cycle on, and a clean exit for both commands
needs `f(0, 1) = f(1, 1) = 1` (both parities occur at the last value, or
only one command does). Then a `1` in a value slot is never rewritten: the
value ones only grow, the register is fixed after at most `n` cycles, and
the commands are eventually constant. Pair order `b 1` changes nothing:
the delimiter is still read in a marker slot, right after a value cell.
A slot structure that puts a forced `1` before the delimiter needs a third
slot (`b 1 1`), and with the command bit carried through every slot that
is six states.

### 2.2 Search: four right-moving states, the bare walk **[ran]**

[`scripts/12x2-reader/readers.c`](scripts/12x2-reader/readers.c), lazy in
the manner of `lab122/cyclesearch.c`, but with no layout imposed on the
register: the reader defines its own. Probes are all strings of length 1
to 10 with a leading `1` (1,023), each run 22 cycles under section 1's
rules; a probe that breaks a rule is dropped as "not a register of this
reader", and a branch is cut when the period-`N` words already produced
plus the undecided probes cannot reach `2^N` for any `N` in `{3, 4, 5}`
(words read at cycle 8, phase included). Exits `PA`, `PD`, `PB` as in
section 1; a new state is the lowest unnamed; the turn goes to the first.

| mode | walk | result |
|---|---|---|
| 1, control | `M0 = 1LF`, `F1 = 1LL`, turn `F0` searched | complete, 2.3M nodes, 36 s: **8 tables**, all ais523's reader up to complementing the carry or the written value and swapping the exits, each with 16 of 16 period-4 programs |
| 0 | `L M`, turn `M0` searched | complete, 5.3M nodes, 22 s: **none** |
| 2 | `L M N` turning at `0 0 0` (`M0 = 0LN`, `N1 = 1LL`), turn `N0` searched | complete, 15.5M nodes, 147 s: **none** |

The control says the harness finds ais523's register when the walk can
afford it (with `F1 = 1LL` the last value is pinned to `1`, so ten cells,
five pairs, are needed for 16 programs). Mode 2 confirms
`12x2-2x12-design.md` §4's dead end "3-zero left end" by search.

How far the bare walk is from working: with the acceptance lowered to a
quarter of the words (`readers 0 10 120 1 0.25`), 4,970 tables complete
and the best gives 4 of the 16 period-4 programs, 3 of the 8 of period 3,
2 of the 32 of period 5. Nothing is near.
