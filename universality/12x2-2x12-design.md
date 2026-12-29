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

**Status (end of the lane's first session).** No table at either cell.

- `(12, 2)`: a 12-state table for upstream's parity queue in all 24
  entries, with no halt (`sep12.py`, 60,000 commands checked, pushes in a
  row allowed). It uses a new layout with no double zero inside, so the
  `(13, 2)`'s state `F` goes away. Its push end is the same operation as
  an empty pop, which is why no halt fits (section 4). The entry accounting
  for the family comes to 26 (section 4), so 13 states is the price of
  this topology. The table says which line a 12-state design has to break.
- `(2, 12)`: the `(2, 13)`'s 26 entries by job (section 5). Lead 1 is
  priced (section 6): the word's 1-cells are exactly a prefix-XOR register,
  and the far end sees the program through a Lucas filter set by the
  number of 1-cells. It is dead for a queue machine unless a system is
  built for that filter.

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

### 4. Why the halt does not fit, and what the family costs **[hand]**

**The push end and the empty pop are the same operation.** In
`sep12.py`, `I0 = 1LD` writes `p := 1`, which makes `[p-1, p] = 0 1` a
separator with blank after it, and then `D0 Z1 K0` pops the empty queue
that this fake separator fronts. The real empty pop is the same three
entries on the same pattern `0 1 0 0`. The front-`0` pop is `0 1 0 1`,
which differs only one cell further on. So a halt needs a lookahead after
`K0` (`K0 = 1RP`, `P1 = 1LL`, `P0 = halt`), and then the push end halts,
since `p + 2` is blank. Rerouting the push end around `K0` needs two `0 -> 1`
writes at `p - 1` and `p + 1`. The only entries that write `1` on a `0` are
`I0` itself, `D0` (into `Z`), `X0` (into the register's `W`, whose `W0`
is the pop exit) and `K0` (into the lookahead). Every route therefore halts
or writes garbage. The cheapest repair is a new state `Q0 = 1LQ`,
`Q1 = 1LD` (write `p + 1` first, so the lookahead reads a `1`). That gives
28 entries, 14 states. **The separator layout is a dead end for a halting
table.** It is cheaper than the `(13, 2)` without the halt and dearer with it.

The `(13, 2)` avoids this by writing `p + 1` on the way in: `M0 = 1LF`
writes the `1` while it tests for a double zero, and the lookahead
`J0 = 0RP` then reads `P1` at `p + 1`.

**Accounting for the family.** The family is ais523's register in pairs on
the left, a gap, the queue front on the left, the push at the right end,
the queue in `(1|01)*` with tokens `101`/`0101`, and halting on the empty
pop. These jobs cost entries that no other job in that family can supply:

| job | entries | why no fewer |
|---|---|---|
| register | 8 | parity x slot is four states. Every entry is read in a sweep (two of them are the exits) |
| return walk | 4 | it moves left past single zeros and turns at `0 0`, and every other job moves right where these move left |
| push walk | 6 | parity of zeros together with `0 0` at the end is three states (`A B I`). `I0` starts the push end |
| pop crossing | 2 | `D1 D0`. `A` crosses the gap too, but push and pop part at the marker |
| front | 2 | front `1`, and front `0` or blank |
| halt lookahead | 1 + halt | after `D0` the empty pop matches the front-`0` pop until one cell past the front |
| the two double zeros | 2 | the push exit's `b_n 0` (section 2) and the marker beside a front `0` |

That is 8 + 4 + 6 + 2 + 2 + 1 + 2 = 25 entries plus the halt, which is
26, or 13 states. The push end has no line of its own: in both designs
it is threaded through entries that other jobs already pay for. The two
known ways to pay for the double zeros both cost 2:

- The `(13, 2)` pays with `F0` and `F1`. `M0 = 1LF` steps one cell further
  left and tells the left end (`F0`) from a repair (`F1`). One repair route
  then serves both double zeros, at the price of "every push follows a pop".
- `sep12.py` pays with `Z0` (the exit fix) and the separator (`Z1 K` in
  place of `J0 J1`). But then the push end cannot share with the
  lookahead, as shown above.

So within the family, 13 states is the price. That is an accounting, not
a proof. The weakest line is "the two double zeros cost 2", which I
checked only against these two remedies and the dead ends below. A
12-state table needs a family that breaks at least one line of the table:

- a register with fewer than 8 entries, or none (the program held in
  the queue, as in cyclic tag);
- a push choice that needs no parity walk;
- a halting rule that the push walk or the return walk can see without
  a lookahead;
- a way for the turn itself to tell the left end from the double zeros.

Dead ends on this topology, each with the place it broke. All are
**[dead]**, argued by hand, and some were traced:

- *3-zero left end* (`L M N`, no repair). From the blank at `-3`, the
  turn needs a state that reads `0` and moves right into the value slot
  at `-1`. Every register state that could read `-2` exits there, so this
  costs a state.
- *Pairs `0 b`*, where the marker `0` means continue and the delimiter is
  `1`. Blanks read as neutral pairs, so the sweep may start anywhere to the
  left. But the register's interior then holds every pattern of zeros, and
  the return walk has no local sign of the left end.
- *Queue in `1 b` pairs.* There is no double zero inside, but the walk
  needs four states (parity x phase).
- *Queue code `a = 0`, `b = 1` on words*, and *`(1|10)*`*. These are ambiguous
  at the end (`10` then blank reads as `1` then blank). `(1|10)*` with a
  terminator `1` is the separator layout again.
- *`F1 = 1LL`* (no repair, so a pop also takes a front `0`). This is a
  different queue system, and the push end breaks.
- *The `(4, 5)`'s halt-as-turn.* It needs a post-turn state `(halt, 1RV)`:
  13 states.
- *Merging `P`* into `L`, `M`, `F` or `J`, and `F` into `P`, `J` or `V`. The
  result either never halts or writes garbage.
- *Mirrored layouts*, and the register to the right of the queue. The push
  end then sits next to the register, and the gap only shrinks.

## The two-state side

### 5. The `(2, 13)` entry by entry **[read, traced]**

States `A` = 0 and `B` = 1. The trace is `M213.trace` (bench of
`grill/recut-2x12/`) on `runs = [1]`, `word = 101`. The group counts are
those of `grill/recut-2x12.md`; here each entry is given its job.

| group | entry | job |
|---|---|---|
| register 5 | `(A,P) = pLA`, `(A,p) = PLA` | leftward sweep: every cell toggles |
| | `(B,P) = pRB` | rightward pass |
| | `(B,p) = qRA` | zig: owe a `P`, go right in `A`, which bounces at the next cell |
| | `(A,q) = PRB` | pay the zig's `q`; on the left blank it also creeps the end and turns |
| marks 4 | `(A,>) = <RA`, `(B,>) = <RB` | both states cross the row of dequeued cells, marking it |
| | `(A,<) = >LA` | the return restores the row |
| | `(B,<) = <LA` | the block: a return in `B` becomes `A` before the register |
| letters 12 | `(B,I) = <RA` | dequeue a `1` and go on in `A` (to open) |
| | `(B,i) = <LB` | dequeue a `0` and go home |
| | `(A,i) = aRA`, `(A,I) = ARA` | the opening trip crosses resting letters |
| | `(A,a) = xLA`, `(A,A) = XLA` | return after open or append: transit to extending |
| | `(B,a) = iLB`, `(B,A) = ILB` | return after the close: transit to resting |
| | `(B,x) = ARB`, `(B,X) = aRB` | 1-command crossing; complements on the way |
| | `(A,x) = ARA`, `(A,X) = aRA` | 0-command crossing (the close); complements |
| far end 5 | `(A,e) = oLA` | open |
| | `(B,e)` | halt: `B` reads `e` straight after the marks only on the empty word |
| | `(B,o) = ARB`, `(B,q) = oLA` | append a cell, then write the new end |
| | `(A,o) = eLB` | close |

Which jobs another system could skip, and which any two-state queue
machine needs:

- **Needed by any such machine:** a program counter (the register's 5 is
  the least known), reading the head and the halt (3: `(B,I) (B,i) (B,e)`),
  and getting home past the dequeued cells (here the marks).
- **What Grill Tag adds:** a far end that tells two arrivals apart (append,
  close). This is what forces state `A` across the word, and with it the
  letters' second resting pair (`grill/recut-2x12.md`, "Why the letters
  cost twelve"). A system whose far end sees one kind of arrival would save
  about six entries (design `J`, 19 entries). No such system is known to
  be universal.
- **The halt is cheap here and dear at `(12, 2)`.** With thirteen symbols
  the end mark is its own symbol, so the empty word is one entry
  (`(B,e)`). At `(12, 2)` the empty queue looks like a front `0` until one
  cell further, which costs a lookahead state (section 4).

### 6. Recut lead 1, priced **[ran]**

[`scripts/ends/lead1.py`](scripts/ends/lead1.py) builds a machine from
the `(2, 13)`'s 5 register entries, its 4 mark entries and a far-end mark
`e` (`(A,e) = (B,e) = e L A`). The word holds only 1-cells (`P` at rest,
`p` armed). Across 300 random programs the machine matches this model
exactly, exit by exit, where `f` is the list of flavours (`p` = 1), left
to right:

- a 1-command applies `f -> prefixXOR(f)` and arrives at the far end in
  `A` iff `parity(f) = 1`;
- a 0-command toggles `f_1` and never reaches the far end, unless the
  word has no 1-cell.

The blank cannot be the far end. An `A` arrival leaves the zig's `q`
unpaid, the return bounces off it, and the machine runs away. This is
`recut-2x12.md`'s "runs away", seen here in a trace. The model holds
once a mark pays the zig.

**What the far end then sees.** From rest (`f = 0`), the arrival at a
1-command `t` is

    sum over 0-commands s < t of  C(k + m - 1, m) mod 2  =  [m AND (k - 1) = 0]

where `k` is the number of 1-cells in the word and `m` is the number of
1-commands between `s` and `t` (hockey stick, then Lucas). So the far end
sees the program through a filter set by the binary digits of `k`
(checked against the model on 2,000 random streams with `k` up to 12, no
disagreement). The
probe prints a run `1^3 0 0` from seven words. With `k = 1` the filter is
flat: the arrival is the parity of the 0-commands so far, which is item
6's single tail flag. With `k = 3` or `4` it scrambles.

**Price.** On paper, lead 1 brings the letters from 12 to 6 entries: a
1-letter for free, the 0-letter's forms, the far end's 5 and the marks'
4. That totals about 20 of 24, enough for `(2, 12)` with room to spare.
What it costs is a new queue system, one that stays universal when every
append is chosen through a `k`-dependent Lucas filter of the program and
`k` changes with every dequeue and append. The only filter that is
independent of the data is `k = 1 (mod 2^r)` with fewer than `2^r`
1-commands in the window. A code that keeps it puts 1-cells in blocks of
`2^r`, so every append and dequeue moves `2^r` cells, and the far end
pays per cell. I see no way to make that cheaper than the 6 entries it
saves. **Lead 1 is dead for a queue machine** unless a universal system
is built around the filter itself. That would be new mathematics, and it
is listed as **[open]**, not as a design.

