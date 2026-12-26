# Recutting ais523's `(2, 14)` Grill Tag machine for few symbols

Started 2026-12-25. One of six parallel lanes. Target: a standard universal
machine with **three symbols and at most eight states**, or **two symbols and
at most fourteen states**, simulating Grill Tag (or a superset: cyclic tag,
`a vd vt`). Scripts: `universality/scripts/grill/recut-few/`.

Marks: **[ran]** a simulation was run here, **[hand]** argued by hand,
**[open]** not settled, **[dead]** a design that broke, with the point where.

This file is appended as the work goes; the latest state is at the bottom
until a summary is written at the top.

**Status (second lane, 2026-12-25, kept current).** A machine with **eight
states and three symbols** (24 entries, one of them the halt) that passes
the test against Grill Tag: section 4, `INV`,

    0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH

`(8, 3)` is an open cell (`C!` in the README; the smallest known is `(9, 3)`).
**Tested, not proved** (`../scripts/grill/recut-few/`): `test.py` (18 edge
cases, 608 random systems, 3 s), `small_all.py` (all 8,757 systems with
weight 1, 2, 4 or 8 and a word of up to 5 cells, 3 s), `indep.py` (120
systems on the Rust engine from another start, 12 s). It takes every word
and every program whose weight is a power of two: it uses the first change
only (no padding) and does not need the word spaced. No route to seven
states (section 5). Two symbols: no design, an estimate of 16 to 18 states
(section 6). No prior-art search was made for `(8, 3)`.

**Status of the first lane: ended 2026-12-25 at 17:12, not by a finding.** The agent was
stopped by an API safeguard a few minutes after the coordinator asked it to
write down what it had so far. No machine and no script. Section 1 is all
there is; the "design D1" it refers to was never written. Its one number:
the natural design with three symbols comes to about 12 states and 34
entries, against 8 states and 24 entries for a new cell.

## 0. Log

- (start) Read `AGENTS.md`, `universality/2x14.md`, the Stack Exchange
  answer, `lab214/probe.py`.

## 1. Design analysis before any machine (hand)

What the `(2, 14)` table pays for, and what changes with 3 symbols:

- In `(2, 14)` the two states are shared by every region and the regions are
  told apart by alphabet (4 register symbols, 10 word symbols). With 3
  symbols it is the other way round: the alphabet is shared and the regions
  have to be told apart by state. Every boundary crossing costs entries.
- **Register.** With the XOR accumulator in the state the register is three
  states and nine entries, all used: `L` (walk left over `1`,`2`; bounce on
  `0`), `R0`, `R1` (prefix XOR over `1`,`2`; leave on `0`). The Wolfram
  carry trick of the original (2 states, `q` transient) also fits 3 symbols
  with `q = 0`: the blank at the left end is read as a `q`, so the register
  grows one inert leading cell per visit and no `e` is needed. But then all
  six entries of the two states are register work and neither state can
  recognise the right end.
- **Garbage (dequeued cells).** Trailing cells are not inert under prefix
  XOR from the left (a trailing cell integrates the output stream), leading
  cells are. So dequeued cells can only be swallowed by the register if the
  scan starts at the word side, and then the command has to be carried back
  neutrally (two more states). Otherwise garbage is `0` and each crossing
  state needs an entry on `0`, which collides with `L`'s bounce on `0`.
- **Mode.** Idea used below: do not turn the dequeued cell into garbage at
  once. Keep the *current* bit `c` in place as the mode cell: `c = 2` is
  extending, `c = 1` is blocked, and "dequeue" is "erase `c`; the next cell
  is the new `c`; halt if it is blank".
- Re-encodings considered for the word: polarity cell (`b_i = s_i xor P`,
  invert = flip `P`), position parity (`s_i = b_i xor (i mod 2)`, a grill is
  a constant run opposite to the previous run), differential. All move the
  inversion to one cell but the appended symbol then depends on a cell that
  has to be carried to the tail, so the two carrier states stay.

Naive count for 3 symbols with dedicated states (design D1 below): 12
states, about 34 entries. Target is 24.

---

# Second lane (2026-12-25, after the `(3, 8)`)

Bench: `../scripts/grill/recut-few/bench.py` (on `recut-45/harness.py` and
`recut-3/g38.py`); `python3 bench.py` reproduces the `(3, 8)` string and its
small cases [ran].

## 2. Recount for three symbols under the two changes [hand]

Symbols `_ 0 1` only, so a cell cannot say which region it is in or whether
it was crossed on this trip; the state has to. Section 7 of `3x8.md`, job by
job:

| job in `(3, 8)` | there | with `_ 0 1` |
|---|---|---|
| register | 7 | 7 (same three states) + 2 exits `(R0,_) (R1,_)`, which are free entries |
| two crossings over lower case | 4 | by state: a crosser passes `0 1` (2 entries each) |
| return, upper to lower | 2 | a left-moving state `W`: pass `0 1`, hand over on `_` (3) |
| mark (`L` on lower case) | 2 | gone: no case; the gate has to be found another way |
| gate: turn, pass, stop, dequeue | 4 | two states `E0 E1` that read a gate bit: 4, plus their `_` entries |
| end: append 1, append 0, restore `W`, halt | 4 | the crossers' `_` entries (2); the blank is the end; halt = a dequeue that finds `_` |

Two layouts:

- **Standard** (`_ REG _ garbage gate queue`): register 7 + 2 exits. The
  consumed cells lie between the separator and the gate and both `E0`, `E1`
  must walk over them, so garbage and gate need different symbols and `W`
  must pass both: with garbage `0` the gate is `1` or `_`, and `W` turns into
  `L` on `_`. I found no gate form that works: a closed gate `_` cannot be
  passed by `W` on the trip that closes it.
- **Reversed** (`_ GER 0..0 _ g queue _`, `RV46` of `recut-4-5-states.md`):
  the register is swept leftward by `L0 L1` (6 entries with the two turns),
  `R0 R1` carry the command back (4, pass). Consumed cells are written `0`
  next to the register and are leading zeros of the sweep: garbage costs
  nothing. The blank after them is the only separator; `g` is the cell most
  recently read (`1` = open). Register 10 + 2 exits + `W` 3 = 15.

Natural count on the reversed layout (design `A9` below): `L0 L1 R0 R1 E0 E1 W`
and two crossers = 9 states, 25 to 27 entries. Target is 8 states, 24.

## 3. `A9` and `A8Z`: the reversed layout runs, nine states [ran]

`../scripts/grill/recut-few/d3.py`. Tape `_ GER 0^k _ g unread _`; start
state `L0`, head on the cell left of the separator. Two decisions:

- **The queue on the tape is Grill Tag's own queue and one more 0**
  (`T = Q ++ [0]`), not `mu Q`: a 1 keeps its 0. Then **command 1 is always
  a dequeue**: `(R1,_)` turns the old separator into garbage, `E1` blanks the
  old `g`, and the next cell is the new `g` where it stands. With the gate
  open the cell dequeued is the 0 after the 1, so the gate closes by itself.
  (With `mu Q` "close without dequeue" has no room: `R1` has already
  overwritten the separator when `E1` learns the gate was open.)
- Command 0 on an open gate appends the pair `1 0`; command 1 on an open
  gate appends `0` after its dequeue. Run `n` is `1 0^n` (weight `n + 1`,
  the same as `SpacedGrillWitness`), and a read 1 appends `(1 0)^n 0`: the
  grill one cell late, as in the `(3, 8)`.
- `R1` is its own crosser for the append of `0`: its exit entry `(R1,_) ->
  0 R E1` is at once "separator becomes garbage" and "write the 0 at the
  end"; `(E1,_)` turns back.

`A9` (states `L0 L1 R0 R1 E0 E1 A1 D W`, 27 entries, all used): a crosser
`A1` for the pair, and `D` to look at the cell after a dequeue (halt on
blank). `1LA2LB0RC_2LB1LA0RD_1RC2RC0RE_1RD2RD1RF_1LI1LI2RG_0LI0RH0RD_2RE1RG2RG_---1LI2LI_0LA1LI2LI`
(columns `_ 0 1`). 12 small cases agree with Grill Tag at every dequeue.

`A8Z` (25 entries; eight full states and `Z` with one entry): `R0` crosses
for command 0 too. Its exit leaves the end cell blank, `(E0,_)` writes the
`0` of the pair one cell on and steps back, and `(Z,_) -> 1 L W` fills the
hole. 12 small cases agree.

**Where it stands [hand].** Eight states are 24 entries. `A8Z` is 25: seven
states `L0 L1 R0 R1 E0 E1 W` with every entry used (21), `D` (3, of which two
are "turn back, change nothing") and `Z` (1). One entry over, and every
blank entry of the eight states is taken, which is what `Z` needs.
Open: free one blank entry, or get the halt without `D`.

## 4. `INV`: eight states, three symbols, 24 entries — passes the small cases [ran]

`../scripts/grill/recut-few/inv.py`. Found 2026-12-25 while looking for the
entry `A8Z` lacks. String (columns `_ 0 1`, states `L0 L1 R0 R1 E0 E1 A W` =
`A`..`H`):

    0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH

**The one change from `A8Z`: the queue is written with its bits inverted**
(tape `0` = a Grill Tag 1, tape `1` = a Grill Tag 0). Why that saves the
entry [hand, then ran]:

- A crosser can only be `R0`/`R1` (their pass entries are the register's
  carry-back) or a state of its own (3 entries). `R0`'s exit must leave the
  separator blank, so at the end of the queue it leaves a hole: it cannot
  append. `R1`'s exit writes `0`. So the cheap crosser is `R1`, and what it
  appends starts with a tape `0`.
- With plain bits the appended cells are `(1 0)^n 0`: the pair starts with a
  1, so `R1` could only do the single 0 and the pair needed `R0` and `Z`.
  With inverted bits the pair is tape `0 1`: `R1`'s exit writes the `0` and
  `(E1,_) -> 1 L W` the `1`. The single late 0 is tape `1`: one state `A`
  (pass, pass, write `1`).
- Now nothing crosses as `R0`, so `(E0,_)` is free, and it is the halt: a
  move that finds no cell sends `W` onto a blank, `W` hands to `L0` one cell
  early, `L0` turns on the new separator, `R0` exits on the blank after it
  and `E0` reads a blank. So `D` is gone too (`W` does its job).

Tape `_ GER 0^k _ c unread _`, `c` the current cell. Run `n` is `0^n 1`:

| command | `c` | what happens |
|---|---|---|
| 0 | a 0 (tape `1`) | `E0` turns back |
| 0 | a 1 (tape `0`) | `E0` hands to `R1`, which crosses and appends the pair `1 0` |
| 1 | a 0 | move on: separator -> garbage `0`, `c` -> separator, next cell is `c` as it stands |
| 1 | a 1 | the same, and `A` crosses and appends the late `0` |

Queue on the tape: Grill Tag's queue and one more 0, inverted. Weight of a
run `n + 1`, as in `SpacedGrillWitness`. Needs: the word spaced (the cell
after a 1 is a 0, so "move on" from a 1 lands on a closed cell); the
command string of length `2^m`. Nothing else.

12 small cases agree with Grill Tag at every move (halting and not).
Next: `cargo ... parse`, `test.py` with random systems, a second
independent check.

**Test [ran].** `../scripts/grill/recut-few/test.py` runs the machine from
its string with an interpreter of its own (not the `Design` class), 2 s:

- `cargo run --release -q -- parse` accepts the string: `states=8 symbols=3
  active_instructions=23 has_halt=true`, canonical form equal to it.
- 18 edge cases (the empty word; weight 1; one long run; 16 runs; three
  words that are not spaced): all agree, 10 halt.
- 300 random programs of 1 to 9 runs on spaced words of 0 to 11 cells: 191
  halt and the machine halts, at `(E0, _)`, with the same queue at every
  move; 109 run on for 120 Grill Tag steps and agree; 14,376 moves compared.
- 300 more on arbitrary words (a 1 may follow a 1): 156 halt, 144 run on,
  all agree; 18,396 moves compared.
- Weights 1, 2, 4, 8, 16 and 32 all occur (register of 1 to 32 cells).

**It does not use skip tag.** Each tape cell is one Grill Tag cell and each
run handles one cell, so the machine is right on every word; the test on
arbitrary words is the evidence. What it uses is the first change only (no
padding: weight `2^m`), the late 0 of the `(3, 8)` (`T = Q ++ [0]`), and the
inverted bits. So it would have a `SpacedGrillWitness` a fortiori, and the
proof needs no `mu`.

**Second check [ran].** `../scripts/grill/recut-few/indep.py` shares only
the string with `test.py`: the repository's Rust engine (`utmost run`) runs
the machine; Grill Tag and the register solver (Gaussian elimination over
GF(2) instead of the recursive encoder) are written again; and the start is
another one, the head on the blank left of the tape in state `A`, as for
the `(3, 8)`. `L0` turns there as if a command 0 had come out, so the tape
has one more closed cell in front of the queue and the register puts out
the command string rotated by one (it starts on the 1 that ends the last
run). 120 systems, 12 s: 59 halt where Grill Tag empties the word, and the
number of non-blank cells left is the predicted one each time (register +
one garbage `0` per move: the cell in front, each cell Grill Tag read, the
late 0); 61 are still running after 3·10^5 steps where Grill Tag is still
running after 400. So both starts work; the second is the one a Lean
encoder would likely want (`encodeTape` with the head at the left end).

**For a proof [hand].** The pieces are those of `M3N8.lean` with the roles
moved: the register pass is a leftward prefix XOR (the lemma of
`M2N14/Register.lean` mirrored, plus "leading zeros are transparent" for the
garbage), then four trips (bounce; pair; move on; move on with the late 0),
a run, and a relation with two forms, `c` closed and `c` open with `j` of
its `n` pairs written. No `mu`, so the witness can be stated for all words
and restricted to spaced ones for `SpacedGrillWitness.toUniform`.

**The table, readable.** Symbols `_ 0 1`; `L0` is the start state.

| | `_` | `0` | `1` | job |
|---|---|---|---|---|
| `L0` (A) | `_ R R0` | `0 L L0` | `1 L L1` | sweep leftward, XOR so far 0; the turn puts the command in the state |
| `L1` (B) | `_ R R1` | `1 L L1` | `0 L L0` | XOR so far 1 |
| `R0` (C) | `_ R E0` | `0 R R0` | `1 R R0` | carry command 0 back over register and garbage |
| `R1` (D) | `0 R E1` | `0 R R1` | `1 R R1` | carry command 1 back; also the crosser that writes the pair's first cell |
| `E0` (E) | halt | `0 R R1` | `1 L W` | command 0 at the current cell |
| `E1` (F) | `1 L W` | `_ R A` | `_ R W` | command 1 at the current cell; on a blank, the pair's second cell |
| `A` (G) | `1 L W` | `0 R A` | `1 R A` | crosser for the late 0 |
| `W` (H) | `_ L L0` | `0 L W` | `1 L W` | return; after a move, the look at the next cell |

## 5. Where the 24 entries go, and seven states [hand]

| job | entries |
|---|---|
| register: leftward sweep and turn (`L0 L1`) | 6 |
| carry the command back (`R0 R1` on `0 1`); the same four entries cross the queue | 4 |
| the two exits at the separator; `R1`'s also writes the first cell of a pair | 2 |
| command 0 at `c`: turn back, hand to `R1` | 2 |
| command 1 at `c`: move on, move on and call `A` | 2 |
| second cell of the pair (`E1` on `_`) | 1 |
| late 0 (`A`) | 3 |
| return and hand-over (`W`); also the look after a move | 3 |
| halt (`E0` on `_`) | 1 |

Every entry is used and no entry does nothing. `(7, 3)` is 21 entries, so
three would have to go. What I looked at, none of it run:

- **`A` into `R0`** (same pass entries, and `R0` no longer crosses). `R0`'s
  exit leaves its cell blank, so the late cell would land one further on
  with a hole before it; and `(E0,_)` would no longer be the halt. [dead]
- **`A` into `R1`.** `R1` appends the pair's first cell, a tape `0`; the
  late cell is a tape `1`. In every lag (none, one 0 late, one 0 early) and
  either polarity the single cell is a Grill Tag 0 and the pair starts with
  a Grill Tag 1, so one exit cannot start both. [hand]
- **No late 0** (all appends pairs): a grill has odd length. [dead]
- **`E0` and `E1` into one**: four actions on `(command, c)` need four
  entries on `0 1`, two states. [hand]
- **The standard layout** (register swept toward the word: 9 entries with
  the exits, not 12): the consumed cells lie between separator and `c`;
  as `0` they need `E0 E1` to step over them and a third symbol for `c`; as
  blanks they need a second return state; as register cells they integrate
  the command stream. And `R0 R1` are XOR states there, so both crossers
  cost 3. 27 at the least (section 2 and a second count). [hand]
- **`mu` (one cell for `1 0`)** on this layout: closing the gate must not
  move the separator, and `R1`'s exit has already made it garbage. Costs
  two entries more than it saves. [dead]
- **A 1 as a hole** (blank inside the queue; a pair is then "skip a cell,
  write one"): the return state cannot tell a hole from the separator.
  [dead]
- **Difference coding** (`d_i = w_i xor w_(i-1)`, appended cells `0 1^(2n)`):
  the gate is a running XOR, which the `L` entries compute for nothing
  (`E1` hands to `L0`/`L1` on the next cell), but `L` then turns on the new
  separator and crosses the queue as `R0` or `R1`, and one of the two must
  do nothing there, which needs an entry on a hole. [dead]

So `INV` is the smallest I have, and I have no route to `(7, 3)`.

## 6. Two symbols [hand, an estimate; nothing run]

No design. With `_ 1` only, a cell cannot be "blank" and carry a bit, so the
register, whose content is arbitrary, needs two tape cells a bit (a marker
and a value) to have an end, and each of `INV`'s states splits in two (one
at the value, one at the marker). Counting `INV` cell-pair by cell-pair:
sweep 4 states, carry-back 4, `E0` 2, `E1` 3, `A` 2 or 3, `W` 2: 17 or 18
states, 16 at the very least, against 15 known and 14 wanted. The codes
pull against each other: a left-mover wants the marker on the right, a
right-mover that appends wants it on the left, and whichever is chosen the
other side needs a step back.

What could change this, not tried: the queue alone can be one tape cell a
bit if the word is spaced (a 1 as `_`, a 0 as `1`; two blanks are then the
end). That is where skip tag's fact would be used. The register still needs
pairs, and the consumed cells (one tape cell each) would have to become
register zeros (two tape cells each), so the reversed layout's free garbage
is lost. I do not see 14 states this way.

## 7. Last checks, and what is left [ran]

- **Every small system** (`small_all.py`, 3 s): all 139 programs of weight
  1, 2, 4 and 8, each on all 63 words of 0 to 5 cells, spaced or not: 8,757
  systems, 5,722 halt and 3,035 run on for 40 Grill Tag steps, 184,710 moves
  compared, all agree. Its first run reported a failure, `[0, 1, 3, 0]` on
  `1111`: Grill Tag halts there after 41 steps, the limit was 40, and the
  check let the machine run two moves past the reference. The check was
  wrong, not the machine; `test.py` now stops the machine at its `limit`-th
  move when the reference is still running (and gives the same counts as
  before).
- **Long programs** (in `test.py`): 8 programs of 30 to 400 runs, weights 64
  to 1024, so registers of up to 1024 cells: all agree.
- Files: `bench.py` (the `(3, 8)` reproduced; `spec` for more than eight
  states), `d3.py` (`A9`, `A8Z`), `inv.py` (`INV` as a `Design`, with a
  trace), `test.py`, `small_all.py`, `indep.py`.

Not done: a Lean proof (section 4 says what it would consist of); a search
for an earlier `(8, 3)` machine; any two-symbol machine.

**For the other lanes, an observation.** What made the count come out was
not skip tag but two small things that may carry to four or five symbols:
(a) on the reversed layout the exit of command 1 has to write a `0` (the
old separator becomes garbage), and the same entry at the far end is an
append, so choose the polarity of the queue so that what is appended starts
with that symbol; (b) with one cell per Grill Tag cell and the late 0, the
current cell is its own gate and every command 1 is "move on", so there is
no closing without a dequeue and no head-reading state: `W` looks at the
next cell on its way back.
