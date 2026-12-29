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

