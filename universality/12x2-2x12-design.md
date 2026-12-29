# `(12, 2)` and `(2, 12)` by design: job tables and cheaper parts

Started 2026-12-28 (the "ends" lane). Questions from the brief:

1. The job table of the `(13, 2)` and of the `(2, 13)`: which job each of
   the 26 entries does, which jobs another system could avoid, and which
   any queue needs on two symbols or two states.
2. A push or a register that saves one state at `(12, 2)`, or one symbol
   at `(2, 12)`, on any universal queue system.
3. Recut lead 1 at `(2, 12)` (the word's armed 1-cells as a second
   register), far enough to price it.

Earlier notes: [`12x2.md`](12x2.md), [`12x2-2x12-ideas.md`](12x2-2x12-ideas.md),
[`near-miss.md`](near-miss.md) §8, [`13x2.md`](13x2.md),
[`2x13.md`](2x13.md), [`after-2x13.md`](after-2x13.md) §4,
[`grill/recut-2x12.md`](grill/recut-2x12.md), [`2x12-parity.md`](2x12-parity.md).
Scripts: [`scripts/ends/`](scripts/ends/).

Marks: **[ran]**, **[hand]**, **[read]**, **[lean]**, **[open]**, **[dead]**
(with the point where it broke).

## Log

### 1. The `(13, 2)` entry by entry **[ran]**

[`scripts/ends/jobs13.py`](scripts/ends/jobs13.py) runs the `(13, 2)` on
300 random instances of upstream's parity queue (bench of
`scripts/lab1222/pq.py`) and records, for every entry, the command and the
region of the tape (as it was at the command's start) where it was read.
Names are haskallcurry's; layout `blank, pairs 1b, delimiter 0, gap 1^g,
marker 0, queue in (1|01)*, blank`.

| entry | job (where read) |
|---|---|
| `U1 V0 V1 W1 X0 X1` | register sweep, prefix XOR in pairs `1 b` (and the creep pair at the left end) |
| `U0 = 0RA` | exit, push (delimiter) |
| `W0 = 0RD` | exit, pop (delimiter) |
| `L0 L1 M1` | return walk over ones and single zeros, every region |
| `M0 = 1LF` | a double zero: left end (every command), delimiter after every push, marker after a push onto a queue with front `0`, **and** the push end (writes the token's last `1`) |
| `F0 = 0RU` | the turn at the left end (the creep pair `1 0`) |
| `F1 = 0LD` | the repair at the delimiter and at the marker, **and** the push end |
| `A1` | push: the gap; walk over ones (even) |
| `A0` | push: the marker counts as a zero; a data zero (even to odd); the first blank of a `T` token |
| `B0 B1 I1` | the walk (odd); `I1` closes a data zero `0 1` |
| `I0 = 1RM` | push: the end (two zeros) |
| `D1 = 1RD` | pop: cross the gap; also the repairs (step back right) |
| `D0 = 1RJ` | pop: marker to `1`; also the repairs and the push end (`p-1 := 1`) |
| `J1 = 0LL` | pop: a front `1` becomes the marker; also the repairs |
| `J0 = 0RP` | pop: a front `0` stays as the marker; also the push end |
| `P1 = 1LL` | pop: the look after a front `0` finds the word's `1`; also the push end |
| `P0` | halt, read only on a pop of the empty queue |

Counts from the run: `M0` 3,159 times at the push end and 3,159 at the
delimiter (one per push), 1,463 at the marker; `P0` 111 times, every one a
pop of the empty queue. So the entries with two or more jobs are `M0`,
`F1`, `D0`, `D1`, `J0`, `J1`, `P1`, `A0`, `A1`; the push end
(`I0 M0 F1 D0 J0 P1`) and both repairs (`M0 F1 D1 D0 J1`) own no entry
but `I0`.

### 2. The delimiter's double zero belongs to the pair register **[hand]**

I first hoped a register in pairs `b 1` (value first) would end in `1 0`
at the delimiter. It does not: a pair reader exits on a `0` in a marker
slot, and that cell is always the one right after the last value `b_n`,
which is the command just written. So after every exit on parity `0` the
tape reads `b_n = 0` then the delimiter `0`, in either pair order and with
either exit assignment (swapping the exits moves the double zero to the
other command). With a two-state return walk that turns at `0 0`, every
design on ais523's register in two symbols pays for this once: a repair
after (the `(13, 2)`'s `M0 F1 D1 D0 J1`, which needs `v_(n-1) = 1` and so
"every push follows a pop"), or a fix at the exit (`12x2.md` §2 item 2).

The fix is cheaper than `12x2.md` priced it. `U0 = 0LZ`, `Z0 = 1RB`: the
push exit steps back onto `b_n = 0`, writes `1`, and enters the walk in
`B` on the delimiter, which the walk then reads as a data zero closed by
the gap's first `1` (`B0 = 0RI`, `I1 = 1RA`): it arrives in `A` on the gap
as before. That costs one entry, `Z0`, and `Z1` is never read in that
context, so `Z` can share a state with any job that reads only a `1`. The
register's semantics: with `b_n = 1` at the start of every sweep the first
`n - 1` values evolve on their own and the command is the complement of
ais523's on them, so the register for a program `c` is `enc(not c) ++ [1]`.
Every program is loadable, and pushes may follow pushes.

### 3. Twelve states, 24 instructions, no double zero, no halt **[ran]**

[`scripts/ends/sep12.py`](scripts/ends/sep12.py). Layout: blank, pairs
`1 b` (last value `1`), delimiter `0`, gap `1^g` (`g >= 1`), **separator
`0 1`** (the marker and a fixed one), queue in `(1|01)*`, blank. The fixed
one keeps the marker from meeting a front `0`, and the exit fix keeps the
delimiter clear, so the only `0 0` on the tape is the left end, and the
turn is one entry with no creep: `M0 = 0RV`, where `V` reads the blank in
front of the first marker as a value `0` (`V0 = 0RU`).

    rows U V W X Z L M A B I D K
    0LZ1RV_0RU1RW_0RD1RX_1RW0RU_1RB0RK_0LM1LL_0RV1LL_0RB1RA_0RI1RB_1LD1RA_1RZ1RD_1LL1LL

| entry | job |
|---|---|
| `U1 V0 V1 W1 X0 X1` | register sweep (`V0` also the turn's second step) |
| `U0 = 0LZ`, `Z0 = 1RB` | push exit and the fix `b_n := 1`; the walk takes the delimiter as `0 1` |
| `W0 = 0RD` | pop exit |
| `L0 L1 M1`, `M0 = 0RV` | return walk, turn |
| `A0 A1 B0 B1 I1` | parity walk, as in the `(13, 2)` (the separator's `1` is neutral) |
| `I0 = 1LD` | push end: `p := 1`, then `D0` (`p-1 := 1`), `Z1` (`p := 0`), `K0` (`p+1 := 1`) |
| `D1 = 1RD`, `D0 = 1RZ` | pop: cross the gap, marker to `1` |
| `Z1 = 0RK` | pop: the fixed one becomes the marker |
| `K0 = K1 = 1LL` | pop: the next cell becomes the fixed one (a front `1` is consumed by it; a front `0` turns into it, leaving the word's `1` in front) |

The pop is uniform: on the queue as `1 Q` behind the marker, every pop
shifts the separator one cell, `1 1 Q' -> 1 Q'` and `1 0 1 Q' -> 1 1 Q'`.
The push end costs no entry of its own: it is the pop's three writes
`D0 Z1 K0` with `I0` in front.

Run: 400 instances (half of them upstream's discipline, half any program
with pushes in a row), registers of 4 to 32 commands, gaps 1 to 4, queues
of up to seven words, 150 commands each: 60,000 commands agree with the
parity-queue reference, all 24 entries read. The 1,389 pops of the empty
queue are no-ops (the separator moves into the blank).

So this is the shape of the 22 tables of `12x2.md` 0.2 again (24
instructions, no halt) on a different layout, without the repairs and
without the program discipline. What it shows: the `(13, 2)`'s `F` is not
needed for the parity queue as such; one entry pays for the delimiter
(`Z0`), one state pays for the separator (`K`, with `Z1`), and the push
end is free. What it lacks is the halt, and why it cannot have one is
the next section.

