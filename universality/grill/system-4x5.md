# `(4, 5)`: change the system, not the machine

**2026-12-27: settled from this table.** haskallcurry's `(4, 5)` machine
([`../4x5-machine.md`](../4x5-machine.md)) is `T45a'` of section 4 with three
entries changed: `(B, 0)` and `(D, 0)` write each other's digit, the swap of
section 6.5, and `(A, 0)` turns into `C`. With the swap the table no longer
runs System Z but the bit queue of the `(14, 2)` machine, which was already
proved universal; the questions about Z in section 6 are still open and no
longer needed for the cell. The rest of this file is as it was.

Started 2026-12-26. Fourth lane on `(4, 5)` (20 entries, one the halt), after
`recut-4-5-states.md`, `recut-4-5-skip.md`, `recut-4-5-inv.md`, which all
recut the machine for Grill Tag and ended at 22 entries or more. This lane
takes the lead all three ended on: keep a table that fits the cell and look
for a universal system `S` that it runs, with a reduction to `S` from
something proved here (2-tag, Genera Tag, Grill Tag).

Scripts: `../scripts/grill/sys-45/`. Notes are appended as the work goes;
later sections may correct earlier ones.

Marks: **[ran]** run on the bench here, **[hand]** argued by hand,
**[open]** not settled, **[dead]** a design or system that broke, with the
point where.

**Status: lane closed, no machine.** One table that fits the cell and runs
a system of its own, tested; the system's universality is open.

- **`T45a'`** [ran], 19 instructions and a halt:
  `0RB3LA4LA1LA2LA_1LA3RB4RB1RB2RC_---3RD4RD2RC1RB_2LA3RD4RD3RA3LA`.
  It runs **System Z** with halting condition H (sections 4, 5): a `0`
  read at run `p` appends `0^(n_p)`; a `1` appends `1^(n_p) 0^(n_(p+1))`
  and costs two runs; it halts when a `1` is the last cell and is read on
  a run of positive length.
- **Z is not shown universal** (section 6). The cells appended over a
  stretch of the program do not depend on what is read, so nothing is
  free, a step of a position bit costs half a period of ones, and the
  halt needs the queue to collapse to one cell. Every block code of
  2-tag, cyclic tag and Genera Tag fails on one of these. Not excluded:
  codes in which symbols are lengths of blocks.
- **The reversed layout** runs counters only while the garbage is zeros
  (sections 2, 3) [hand]. With ones left in the garbage it has a second
  store (`X45`, section 7) [ran for the mechanics]; nothing was built on
  it.
- The first stretch of hand analysis (sections 1 to 3) was written down
  late, after the bench of section 0 and before any other run.
- The table needs programs of weight `sum (n_i + 1) = 2^e`. No padding
  argument for Z was made; it would be needed with any reduction.

Scripts in `../scripts/grill/sys-45/`: `bench.py` (self-check), `z45.py`
(`T45a'` against Z), `z2.py` (the pair-coded part), `zprobe.py` (random
programs), `x45.py` (garbage ones). Each runs in under 15 seconds.

## 0. Bench [ran]

`bench.py` sits on `../recut-45/harness.py` (`Design`, Grill Tag reference,
register encoder). `python3 bench.py`: `D45` reproduces on 6 cases against
the pairs-only system, `P55` on its 14 cases against Grill Tag.

## 1. The angle taken

Second route of the brief: take the tables that fit the cell, write down
the system each runs, and ask whether it can be universal. Sources read
for candidate systems: the esolangs pages for Grill Tag, BIX Queue Subset,
Echo Tag, The Program Is Mostly Ignored (raw wikitext, fetched and read
here). What they say that matters:

- Grill Tag is the BIX Queue subset `a vtvt vtvd`, which is `a ft fd` in
  effect: "append `01`" and "append `0`, done". Two kinds of append.
- Echo Tag (`n` copies of the program's bit for each 1 read) is proved
  universal on the wiki only for `n >= 68`; `n = 2` and `3` rest on a
  language (TPIMI) whose own universality is not proved. Two kinds of
  append again (`0^n`, `1^n`).
- `a t fd` (productions `1^n 0`) is open; `a f td` is not universal (the
  number of ones never grows).
- No Core BIX Queue subset with one kind of append is known universal.

So nothing known is universal with one kind of append, and sections 2 to
4 say why a four-state table on this architecture has one.

## 2. One kind of trip is one counter [hand]

Call a *trip* an excursion from the current cell `c` across the unread
queue and back. Suppose every trip applies the same map to the unread
queue: `Q -> tau(Q) ++ B`, with `tau` cell by cell (pass, invert, clear)
and `B` a fixed block. Then a cell's present value depends only on its
place in `B` and on how many trips have been made since it was written.
After the start word is consumed the unread queue is therefore a function
of two numbers (cells left, trips made mod the order of `tau`), whatever
the program did. Reading at the front can only delete. So the whole
system is a finite control with one counter: decidable, not universal.

This covers `D45` (`tau` = identity, `B = 01`), every inverting variant
(`L1` or `L0` swapping `a b`: in the frame of the start the tail is
`(B' B)^k` for ever, and only the frame bit and the length carry
information), "clear all" and "set all". It also covers them with any of
the four entries at `c` changed (convert instead of delete, a 1 that
costs two runs, a 0 that halts at a command 1): those change which cells
are consumed when, not what the tail is.

So a table needs two kinds of trip, or a trip whose effect depends on the
queue.

## 3. The reversed layout: where a second kind of trip could come from [hand]

Register `L0 L1 R0 R1` on `_ 0 1` (10 entries), queue in `a b`, garbage
`0`. Free: `(L0,a) (L0,b) (L1,a) (L1,b) (R0,a) (R0,b) (R0,_) (R1,a) (R1,b)
(R1,_)`.

**The far end.** `L1` at the far blank is the register's turn, so `R1`
lands one cell past it. Every continuation of `(R1,_)` was followed by
hand: only two do not loop or leave a hole that `L0` cannot cross.
`y L R0` then `(R0,_) = z L L0` is the pair `z y`. `y L R1` writes `y y`
and then applies command 1's entry to the last old cell, which (delete)
leaves a `0` inside the queue.

**Register symbols inside the queue are walls.** `L1` moving right onto a
`0` writes `1`, steps back, is passed forward again by `(L1, a|b)`, meets
the `1`, clears it and leaves as `L0`: the trip is aborted and the tape is
unchanged. A `1` is cleared by the first `L1` or `L0` that reaches it. The
`R` states and `L0` pass `0` for nothing. So a `0` in the queue is a cell
that costs no run and blocks every append until `c` has passed it. Every
use I tried ends with a queue of at most two live cells.

**Reading at `c` first-in first-out pins all four `R` entries.** If both
commands act at the first cell, `(R0,a) (R0,b) (R1,a) (R1,b)` are the
actions and neither `R` state can walk the queue. The only walker is `L1`,
and section 2 applies unless its two entries are not both "pass":

| `L1` on `a`, on `b` | what a command 0 at a 1 does | why it is not enough |
|---|---|---|
| pass, clear and return | clears the next 1; appends `z y` only if there is none | appends happen only when no 1 is left, so the number of ones is bounded by the largest run |
| pass, stop | appends only if no other 1 | at most one append per 1 |
| set and return, pass | fills the next 0 | zeros are never made again; ends as `1^k` |
| flip and go on, set and return (or the mirror) | adds 1 to the unread queue read as a binary number | a step is `W -> W/2 + n`: bounded by twice the largest run |
| hand to `R0` after a 0 | walks while no `00`; a single `z` if the queue ends in 0, `z y` if in 1 | the two alternate whatever the runs are: the tail is `(110)^k` |
| both stop | changes the cell after `c` | nothing is ever appended |

**Letting an `R` state walk gives up first-in first-out.** If `R0` passes
`a` it acts on the first 1 anywhere, so zeros carry no position: every
run fires for the next 1. If `R0` passes `a` and `R1` passes `b` the
queue is two counts and the total is bounded. If one `R` state passes
both it is an append that does not look at `c`; with the other command
reading `c` (`U2`: "command 0 appends `z`; command 1 removes the first
cell and appends `z y` if it was a 1") each 1 read leaves exactly one 1,
so the ones are conserved, the gaps between them move by one fixed
multiplier, and all 20 entries are used with no halt.

**The halt.** With the pair, `(R0,_)` and `(R1,_)` are both taken, and
either command revives an empty queue. So the halt has to be one of the
four entries at `c`, which leaves three for "nothing", "trip", "move on
at 0", "move on at 1".

Result: on this layout, with consumed cells left as `0`, no table of 19
instructions and a halt runs anything but a one-counter system or one of
the bounded systems of the table above. This agrees with the third lane's
account and extends it to changed systems. The proviso matters: a consumed
cell left as `1` is a second store, outside this argument (section 7).

## 4. The toggle layout and System Z [hand; the table is run in section 5]

*Written at the main session's check, before the bench run of section 5.*

The second lane's toggle skeleton (`L R0 R1 Q` on `_ 0 1 S T`, notes
`recut-4-5-skip.md` sections 2 and 7) is the one place where a table that
fills the cell has **two kinds of trip and reads first-in first-out**. Its
variant with `R0 _ -> 0 L L` was written down there in one paragraph and
left as "a research question and not a recut". It is this lane's subject.

**System Z.** Program: runs `n_0 .. n_(k-1)`, cyclic. Queue of bits, a gate
(closed or open), commands `0^(n_i) 1` for run `i`.

- command 0, gate closed: append `0`.
- command 0, gate open: append `1`.
- command 1, gate open: close the gate.
- command 1, gate closed: remove the first cell; the gate opens if it was 1.

Per cell read, with `p` the run that follows the removal:

- a `0` read at run `p` appends `0^(n_p)`, and the pointer moves by one run;
- a `1` read at run `p` appends `1^(n_p) 0^(n_(p+1))`, and the pointer
  moves by two runs.

**Table `T45a'`.** `T45a` with `R0 _ -> 0 L L` (the zeros) and with
`(R1, _)` as the halt. `(R1, _)` is reached only from an open gate at a
command 0 with nothing after the gate. So: 19 instructions and a halt, and
the machine halts exactly when **a 1 is removed as the last cell and the
run that follows has length at least one** (condition H). Removing from an
empty queue does not halt: `Q S` bounces onto a blank, and `L`, `R0` then
write zeros to the right for ever. [hand; to be run next]

**What Z is, in one line [hand].** Lay the queue along the pointer axis:
a `0` takes one run, a `1` takes two (write the second one as a shadow
zero, so the word is `h(w)` with `h: 1 -> 10, 0 -> 0`). Then Z is the
echo: *the symbol of `h(w)` that stands at run `r` is repeated `n_r`
times*. Three things follow at once.

1. **Volume law.** The number of cells appended while the pointer crosses
   a stretch of runs is the sum of those runs, whatever was read. Data
   decides only which of the appended cells are ones.
2. **Runs of ones transcribe the program, runs of zeros add it up.**
   `1^a` read from run `r` appends `1^(n_r) 0^(n_(r+1)) 1^(n_(r+2)) ...`
   over `2a` runs; `0^b` read from run `r` appends
   `0^(n_r + ... + n_(r+b-1))`.
3. **The only context is the number of ones.** The run at which a cell is
   read is (cells before it) + (ones before it); the cells are fixed by
   the volume law, so one part of the queue can move another only by the
   number of ones it holds, modulo `k`.

Universality of Z with H: [open]. Section 6 has what was tried.

## 5. `T45a'` on the bench [ran]

`scripts/grill/sys-45/z45.py`. Table, 4 states, 5 symbols, 19 instructions
and a halt (`utmost parse` agrees: `active_instructions=19 has_halt=true`):

```
0RB3LA4LA1LA2LA_1LA3RB4RB1RB2RC_---3RD4RD2RC1RB_2LA3RD4RD3RA3LA
```

States `A B C D = L R0 R1 Q`, symbols `0 1 2 3 4 = _ 0 1 S T`. Start tape
`_ REG 0 S word`, register in `S T`, head on the left blank, state `A`;
programs of weight `sum (n_i + 1) = 2^e`.

`python3 z45.py` compares the queue at every removal (entry `(Q, S)`) with
the reference `z_ref` (System Z with condition H) and the halting:

- 9 fixed cases and 400 random ones (weights 4 to 32, words of 1 to 7
  cells, 50 removals each): all agree; 49 of them halt, and the machine
  halts on exactly those, at the same removal.
- Both non-halting ends were seen and agree: the runaway after a removal
  from an empty queue, and plain running on.
- The echo law of section 4 (`z_echo`, pass by pass) agrees with the
  removal-by-removal reference on 219 random systems, 4 passes each.

So the table is what section 4 says. It is a candidate only if Z with H is
universal, and that is not shown (section 6).

## 6. Is Z with H universal? What was tried [hand unless marked]

No reduction was found. This section is the account of why the standard
ones fail, so that the next attempt does not start from them.

### 6.1 Three ways to read Z

- **Echo.** Section 4: the symbol of `h(w)` at run `r` is repeated `n_r`
  times.
- **Runs.** `1^a` at run `r` *transcribes* `n_r, n_(r+1), ..., n_(r+2a-1)`
  as alternating blocks of ones and zeros; `0^b` at run `r` *adds up*
  `n_r .. n_(r+b-1)` into one block of zeros. A run of ones is a window
  onto the program. So the next queue's blocks of ones are the program's
  runs at even offsets inside the windows, and everything else is zeros.
- **A two-symbol Genera Tag.** Z is the Genera Tag (in the wiki's general
  sense: a position modulo `k`, widths, productions by position) with
  symbols `0` of width 1 and `1` of width 2 and productions
  `0 -> 0^(n_r)`, `1 -> 1^(n_r) 0^(n_(r+1))`. The proved universal Genera
  Tag has many symbols and modulus 2; Z has two symbols and a large
  modulus. The question is whether the modulus can pay for the alphabet.

### 6.2 What Z does contain [ran]

Code a bit as one cell `1` or two cells `0 0`, and take the program
`a_0, 2 b_0, a_1, 2 b_1, ...` with every `a_p` even. Then Z is the cyclic
system **Z2**:

    read x at position p:   x = 1  appends 1^(a_p) 0^(b_p)
                            x = 0  appends 0^(a_p / 2 + b_p)

`z2.py`: agrees with Z on 400 random systems, 108 of them also on the
table. So `T45a'` runs every cyclic tag system with productions
`1^a 0^b` (`a` even) *in which a 0 appends zeros as well*. Without that
last clause this would contain Echo Tag (proved universal on the wiki for
`n >= 68`, productions `1^n` and `0^n`). With it, a 0 is never free: it
appends half as many zeros as a 1 at the same place appends ones.

A program of two runs (`k = 2`) has no table at all: a block of ones or
zeros is multiplied by one of two constants. The program has to be long.

### 6.3 Why block codes fail

A *block code* gives each symbol of the simulated system a word, read at
one of two places in the program (two tables, `K = k/2` apart, for a
position bit as in Genera Tag or 2-tag; "odd" symbols move the following
ones from one table to the other).

1. **Nothing is never free.** By the volume law, two words read over the
   same runs append the same number of cells. So "this symbol appends
   nothing, that one appends its production" is impossible at one place;
   this is what rules out a cell-for-cell copy of Grill Tag, cyclic tag
   and Echo Tag. "Nothing" has to be filler that is read again and stays
   harmless, and zeros stay aligned only if a whole period of zeros
   appends a whole number of periods (`sum n_r` a multiple of `k`), in
   which case the queue never shrinks.
2. **A step of the position bit costs `K` ones.** The run at which a
   child is read is cells + ones before it. The cells a parent appends
   are fixed, so the children of two parents of the same kind can differ
   in length (in runs) only by the ones they hold. Moving what follows by
   `K` runs therefore needs `K` more ones in an odd child than in an even
   one, modulo `2K`, and `K` is at least the size of a table. Every code
   that keeps the position bit carries about half a period of ones per
   odd symbol ("pads").
3. **Pads and tables do not share a period.** Pads come out of single
   ones as solid blocks, and a solid block of `K` ones covers a whole
   period on every second run. If those runs are all dead (so that pads
   are harmless), no zero can ever be put between two adjacent ones, and
   then *the number of blocks of ones never grows*: each block gives one
   block. With dead stretches for the pads and live stretches for the
   tables instead, the pads fit (three stretches per odd symbol), but an
   even child has no pad, and the zeros between its data and its
   sibling's (about `2K` of them) must come from inside the parent's own
   table entry. Summed over the entries that is more than the volume a
   parent may append (about `2K` in all). Sharing the zeros between
   entries means overlapping windows, and then productions are nested
   (each a prefix or suffix of one fixed word).

Each of the three was worked through for 2-tag, cyclic tag and Genera Tag
with one pass and with two passes per step (first `1 -> 1^j`, then each
of the `j` ones on its own entry). They are not a proof that Z is not
universal: a code where symbols are *lengths* of blocks, cut and
multiplied by the program (the "runs" reading), is not covered, and no
such code was built.

### 6.4 The halt asks for a collapse

H fires only when a 1 is the last cell and every cell before it was read
on dead runs. So a halting run has to bring an unbounded queue down to
less than one dead stretch. The queue shrinks only if `sum n_r < k` and
almost no ones are read on live runs, and then by a constant factor per
pass, with one 1 kept alive and last throughout. In working order such a
program grows only through ones (dense again). No program doing both was
found. Removing from the empty queue, the natural end, is the runaway and
cannot be made the halt: its entries are the register's turn and the
append.

**Probe [ran].** `zprobe.py`, 3000 random programs of 2 to 9 runs:
1226 run out (runaway), 1097 grow past 20000 cells, 307 cycle, 188 were
still bounded at 200000 removals, 182 halt, and every halt came within 29
removals with a queue of at most 9 cells. Random programs do not halt
late. That says nothing about built ones, but it matches the above: H is
reached from short queues only.

### 6.5 Other places for the halt in this table

- `(R0, _)`: halts at any command 0 on a closed gate; what is left appends
  ones only (unary).
- `(Q, T)`: halts at the first 1 read on an empty run; with it every 1
  read leads to the halt.
- `(Q, 1)` or `(R1, 1)`: halts when a 1 is read on a live run with a 1
  behind it; then at most one 1 per block ever acts, and the number of
  blocks cannot grow.
- The swap (closed appends 1, open appends 0) is the same system with the
  echo inverted; not examined further.

So `(R1, _)` is the only halt that leaves Z whole.

## 7. The reversed layout again: a 1 in the garbage [ran for the mechanics; open]

*From a fact the (5, 4) lane passed on through the main session: a sweep
that starts with carry 1 flips the command it puts out and the one a full
register length later, so a 1 left in the garbage is a write into the
program.*

Section 3 took the garbage to be zeros. The four entries at `c` are free
to leave `0` or `1` and to start the sweep as `L0` or `L1`, and the sweep
treats garbage as register: the garbage is the right-hand end of one
prefix-XOR chain that grows by a cell at every move. So the reversed
layout has a second unbounded store after all. The queue is still only a
counter (section 2 is about the queue, and stands).

**`X45` [ran].** `x45.py`: `D45` with `R1 b -> 1 L L0` (a consumed 1 stays
a `1`). All 20 entries, no halt:
`0RC1LA2LB3LA4LA_0RD2LB1LA3RB4RB_3LA1RC2RC3LA4RB_4LC1RD2RD1LA2LA`.
Reference `x_ref`: chain = register + garbage; a sweep from the right
replaces each cell by the XOR of itself and all cells to its right; the
command is the leftmost new cell; a cell written at a move joins one sweep
later. The table agrees with it on 200 random systems (queue and chain at
every move). On three small programs the first 96 commands show no
period, and the chain is 400 cells long after 400 moves.

What a stored 1 does [hand]: a cell `d` places from the left end flips
the command at the sweeps `tau` after it with `(tau - 1) AND d = 0`
(Lucas, binomials modulo 2). For the last register cell, `d = 2^e - 1`,
that is once per period: the passed-on fact. For garbage cells it is a
pattern over many periods, so the effective program is the written one
XOR a sum of such patterns, one per stored 1.

Not taken further. What is missing for a candidate: (a) a halt, which has
to be one of the four entries at `c`, as in section 3; (b) any argument
that the chain can be *read selectively*: every command is a parity over
all of it, and the only non-linear step is the choice at `c`. After the
start word is read the queue is `(0 1)^j`, so the bits stored alternate
and only their timing depends on the commands. I see no known system in
it. [open]
