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

**Status (end of the lane's first session): the door is closed on its
reader half, in the classes searched [dead: no clean reader in eight
entries].**

- The reader's job is written as a relation on cells (section 1): the
  bare walk `L M`, `M0` the turn, exits into `A` or `D` off the delimiter
  or `B` onto it, and every register a word of `(1|01)*`.
- No four-state reader meets it (section 2): by hand for ais523's pair
  layout with any transducer (a clean exit pins the value ones, so the
  register freezes); by complete search for every right-moving table, and
  for tables with one or two left moves. Controls find ais523's reader
  under the `(13, 2)`'s walk (8 tables, 40 with one left move) and
  accept the five-state clean reader (ais523's plus `sep12`'s
  `Z0 = 1RB`) under the bare walk. The best right-moving near miss gives
  4 of the 16 period-4 programs.
- The cheapest clean reader is therefore nine entries, and with it the
  count for twelve states is 25 before the marker (section 4). The
  marker's double zero costs one more on every layout known (section 3).
  The `(13, 2)`'s `F` pays for both double zeros and the turn with three
  entries, which is what the clean route costs too.
- Open: readers with three or more left moves, and multi-pass readers
  (section 2.4).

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
also gone". Sections 1 and 2 are the reader, section 3 the marker,
section 4 the count.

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

## 2. Is there a clean reader in eight entries?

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

### 2.3 Readers that step back **[ran]**

The cheapest clean exit known is `sep12`'s: `U0 = 0LZ` steps back onto
`v_n`, `Z0 = 1RB` writes it to `1` and enters the push walk on the
delimiter. That is ais523's eight entries and a ninth, `Z0`, in a fifth
state. The question for twelve states is whether a step back fits in
eight, so the search was widened to left moves.

Controls first ([`evalreader.py`](scripts/12x2-reader/evalreader.py), the
same rules in Python, any number of states):

| reader | walk | registers that run 22 cycles | period-4 words |
|---|---|---|---|
| ais523's | `(13, 2)`'s with `F1 = 1LL` | 162 | 16 / 16 |
| ais523's | bare, `M0 = 0RV` | 86 | 1 / 16 |
| ais523's + `Z0 = 1RB` (five states) | bare, `M0 = 0RV` | 136 | 16 / 16 |

So the bare-walk rules accept a clean reader when one is there, and the
eight-entry search below is a fair test of whether one fits in four
states. `readers eval` scores a single table with the search's own code
(compiled with `-DNR=5` for the five-state one) and gives the same three
lines, so the negatives below come from the code that passes these
controls.

`readers.c` now resumes each probe from where it blocked (2.4 times
faster on the runs of 2.2, same counts) and detects a cycle that revisits
a cell in the same state with nothing written since. Arguments
`maxleft` (how many of the eight entries may move left) and `plain` (the
turn moves right, and no reader entry goes into `L` or `M` mid-sweep).

| run | result |
|---|---|
| bare walk, `maxleft 1`, plain, turn writing `0` | complete, 18.1M nodes, 48 s, none |
| the same, turn writing `1` | complete, 17.8M nodes, 52 s, none |
| bare walk, `maxleft 2`, plain, turn writing `0` | complete, 54.0M nodes, 285 s, none |
| the same, turn writing `1` | complete, 52.7M nodes, 303 s, none |
| bare walk, `maxleft 1`, not plain (the turn may move left, entries may go into `L` or `M`) | stopped at 540 s, 60.5M nodes, inside the first of the turn's four options (`0LA`); none so far |

So no four-state reader with one or two left-moving entries, entered by a
right-moving turn and leaving only by an exit, exits cleanly. Logs in
[`out/runs.txt`](scripts/12x2-reader/out/runs.txt).

The same class under the control walk (mode 1, `maxleft 1`, plain):
complete, 20.6M nodes, 190 s, **40 tables**: the 8 of 2.2 and 32 that are
ais523's reader with one entry replaced by a detour through a left move,
for instance `V1 = 0LW` (step back onto the pair's marker, `W1 = 1RX`,
then `X0 = 1RW` rewrites the value as `1` and goes on in `W`: the net
action of `V1 = 1RW`). So the left-move search finds left-moving readers
where they exist; on the bare walk there are none.

Exits that reach the gap with the push walk's parity flipped (into `A`
onto the delimiter, into `B` off it; a different queue system, since the
push then writes the other token), right-moving readers, bare walk:
complete, 11.8M nodes, 21 s, none. With probes up to 12 cells (4,095
probes): the same 11.8M nodes, 83 s, none, so the longer registers change
nothing in this class.

### 2.4 What the negative rests on

Settled by search, every class complete unless marked:

- four reader states, eight entries, entered by `M0` from the bare walk;
- exits into `A` or `D` off the delimiter, or into `B` onto it (and, for
  right-moving readers, the two parity-flipped exits);
- right-moving readers: all of them; left-moving entries: at most two,
  with a right-moving turn and no reader entry into `L` or `M`;
- "programmable": from probes of at most 10 cells (12 for right-moving
  readers with flipped exits, no change), all `2^N` command words of
  period `N` at cycle 8, for some `N` in `{3, 4, 5}`.

Not covered:

- three to eight left-moving entries [**open**; the tree grows about
  threefold per extra left move: 36M nodes at one, 107M at two];
- left-moving turns and multi-pass readers that go home through `L`
  mid-sweep [**open**; 60M nodes searched, none];
- readers that run through other jobs' entries mid-sweep (`A B I D J P`);
- registers that need more than 10 cells for 16 programs.

The first two are mechanical. `readers.c` takes `splitm splitj` to cut
the tree after the turn into `m` pieces for separate cores, e.g.
`readers 0 10 36000 0 1 0 6 8 1 <w> 0 <m> <j>` for the plain class with
any number of left moves, `<w>` the turn's write. I estimate the plain
class unrestricted at a few hundred million to a few billion nodes, about
180k nodes a second a core: hours on one core, under one on jobe's
cores. **[open]**

## 3. The marker's double zero, granted a clean reader **[hand]**

Suppose a clean reader existed. The bare walk turns at every `0 0` it
meets, so `M0` can be the bare turn only if the walk never meets a double
zero other than the left end. On the `(13, 2)`'s queue `(1|01)*` the walk
after a push crosses the marker, and the front is `0` whenever the last
pop took a `1` with a word `0 1` behind it: `1 0 0 1` at the marker. Who
could pay for it, entry by entry:

- *The walk.* `M0 = 1LF` and a look one cell further is the `(13, 2)`'s
  `F`: the state the clean reader was meant to free. Without the
  delimiter row `F` still has `F0` (the turn) and `F1` (the marker
  repair), so the clean reader frees nothing here; twelve states would be
  `U V W X L M F A B I D J` and `P` has no state, as before.
- *The push walk on the way in.* `A0` reads the marker as a zero and `B0`
  the front `0`; both entries are also the walk's count on data zeros and
  the end, so neither can write a mark that only the marker gets.
- *The pop on the way out.* After `J1 = 0LL` (front `1` becomes the
  marker) the pop goes home leftward and never sees the next cell. To
  forbid a front `0` it would have to look at it (a state) and then
  rewrite two cells (another).
- *The separator `0 1`* (`sep12`, `12x2-2x12-design.md` §3). A clean
  reader frees `sep12`'s `Z0` (its only job there is the delimiter fix),
  which gives `U V W X Z K L M A B I D` with one entry spare. The halt
  needs two: the empty queue `0 1 0 0` and a front `0`, `0 1 0 1`, part
  one cell after `K`, so a look `P` (`P1` to go home, `P0` the halt) is
  two entries, and `Z0` is read only when the fixed `1` is missing, which
  the layout never shows (the empty pop moves the separator into the
  blank and keeps it). Making the empty queue lose its fixed `1` would
  need `K0` to write `1` on a front `0` and `0` on a blank, the same entry.
  One short, and the push end, which runs through `D0 Z1 K0`, would also
  halt (`12x2-2x12-design.md` §4).
- *Letters `1`, `1 0`* (`T12a`'s queue, front always `1`). The pop of a
  `1 0` writes the marker on the letter's `1` and has to put it back once
  it sees the `0`; `T12a` does that with `M0 = 1LF`, `F1 = 1LL`, which is
  `F` again. And on that shape the push end runs CQ, not the parity queue
  (`cheap-queue.md` §3).

So on the layouts known so far the marker's double zero costs one entry
whatever the reader does, and the door of `12x2.md` §3 needs two savings
(the reader and the marker), not one. Section 2 asks whether the first
exists at all.

## 4. Why eight entries is the whole door **[hand]**

The `(13, 2)` spends three entries on the left end and both double zeros:
`M0 = 1LF`, `F0` (the turn) and `F1` (the repair, which then runs on
the pop's `D1 D0 J1`, entries the pop already owns). The delimiter's
repair costs it nothing beyond the marker's: one route serves both.

A clean route spends `M0` (the bare turn), whatever the reader needs over
ais523's eight, and whatever the marker needs. With the cheapest clean
reader known, `sep12`'s step back (`Z0 = 1RB`, nine entries), that is
`1 + 1 + (marker)`, and section 3 found nothing on the known layouts that
pays for the marker with less than one entry: `3`, a tie with `F`. The
count for twelve states is then

    9 (reader) + 4 (walk) + 6 (push walk) + 4 (pop) + 2 (look, halt) = 25,

before the marker, one over 24 even if the marker were free. In
`12x2.md` §3's words: `Z` reads only `0`, `P` only `1`, so `Z` and `P`
could share a state, but `P0` is the halt and `Z0` is the fix, so they
collide on the one entry that matters.

So the door opens only with a clean reader in **eight** entries and a
marker that costs nothing. Section 2 is the search for the first.
