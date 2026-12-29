# Binary tag systems as the intermediate model

Started 2026-12-28. Lane: can a standard UTM at an open cell (`(12, 2)`,
`(7, 3)`, `(4, 4)`, `(3, 7)`, `(2, 12)`) be built on a *binary tag system*
(two letters `b`, `c`, rules `b -> b`, `c -> u`, deletion number `d`), and
what does it cost against the walls of [`12x2.md`](12x2.md),
[`12x2-2x12-ideas.md`](12x2-2x12-ideas.md), [`2x12-parity.md`](2x12-parity.md),
[`grill/recut-2x12.md`](grill/recut-2x12.md)? Paradigms note
[`paradigms/README.md`](paradigms/README.md) §6 item 3.

Marks: **[ran]** run here, **[hand]** argued by hand, **[read]** read in a
source, **[open]** not settled, **[dead]** a design that broke, with the
point where it broke.

Scripts: [`scripts/bintag/`](scripts/bintag/).

## 0. Log

- Read Neary, STACS 2015 (LIPIcs 30, 649–661) and Halava–Salo,
  arXiv:2612.09469v2 (2026-12-06), both converted with `pymupdf4llm`.
- Bench of three views and Neary's Table 1 (section 2), then the costing
  (section 3) and the variants (section 4). Everything ran on the Mac in
  seconds; jobe was not used (it went on hold mid-lane).

## 1. The two sources **[read]**

**Neary 2015.** Alphabet `{b, c}`, rules `b -> b`, `c -> u`, deletion
`beta = 4p` for a cyclic tag program of `p` appendants (`10p` in the
halting version, Lemma 9). `|u| = beta * s` with `s >= 5 max(p, r)` (`r`
the longest appendant). Data bits are *objects* `<0> = bbubb`,
`<1> = bbbub`, garbage `<e> = bubbb`, all of length `beta s + 4`, so each
has shift change `beta - 4`: the *shift* with which an object is entered,
`(beta - 4m) mod beta`, is the cyclic tag program counter `m`. The `b`s in
front of the `u` inside an object pick which *track* (residue class mod
`beta`) of `u` is read, so the data bit is a phase too. `u` is the whole
cyclic program, laid out by tracks. Garbage grows exponentially.

**Halava–Salo 2026.** The same shape (`R(b) = b`, `R(c) = P = Ub`) with
`d = 24p`, `|P| = s d`, two equal-length variants of every token so that
one `c` can be kept off a forbidden residue class (the *guard*
`P[k-1] = c`, `P[jk-1] = b`, `k = d - 1`), which forces every PCP(4) match
to open in the intended place. All words have length `= 1 mod k` and end
in `b`, so the only halting word is `b`. Their worked example (a two-state
scanner) has `d = 5808` and `|P| = 2,498,534,041,344`. The guard is
for PCP and buys nothing on a tape.

## 2. Three views of one system **[ran]**

Bench: [`scripts/bintag/bintag.py`](scripts/bintag/bintag.py) (well under a
second).

1. **Letters.** The tag system as defined (`tag_run`).
2. **Chunks.** The word is a queue of chunks `B` (one `b`) and `U` (one copy
   of `u`), and a shift `z`, the number of cells of the front chunk already
   deleted. `U` entered at `z` reads *track* `z` of `u` (its letters at
   offsets `= z mod d`, `s` of them) and the next chunk is entered at `z`
   again, since `|u| = 0 mod d`; `B` at `z > 0` is skipped and `z` drops by
   one; `B` at `z = 0` is read, pushes `B`, and the next chunk is entered at
   `d - 1`. This is the form Neary's proof is written in.
3. **Phase.** Keep only the letters that will be read. A queue `T` of
   letters and a write phase `w = (length of the stream so far) mod d`:
   popping `c` pushes track `(-w) mod d` of `u` and leaves `w`; popping `b`
   pushes `b` if `w = 0`, then `w += 1`.

`check_views`: 300 random systems (`d` 2 to 7, random `u`), the letter-level
read sequence and the phase queue's agree read for read (13,481 reads, 272
runs halting). `check_neary`: Neary's `u` built from Table 1 for 300 random
cyclic tag programs (`p <= 4`, appendants up to 3 bits), run at chunk level
with runs of garbage `U` kept as counts; the data objects read, each with the
program position its shift encodes, agree with the cyclic tag reference for
4,231 reads, no mismatch. So the bench and my reading of Table 1 are right.

**What view 3 says.** The phase view is a cyclic tag system whose program
is the `d` tracks of `u` and whose pointer is `w`, with the two jobs of a
cyclic tag step split between the letters: `c` copies the current
appendant without moving the pointer, `b` moves the pointer without copying
(and writes one `b` at the wrap). The deletion number has become the length
of a program. Doing the deletion "structurally" by keeping only the read
letters is exactly this view, so the count of `d` reappears as a program
pointer, the thing every cyclic tag machine already pays for. Tracks have one
fixed length `s`, so appendants of different lengths need neutral padding,
and the only neutral padding is garbage: a `c` read at a phase whose track is
all `c` (Neary keeps one phase in four for it), or `p` `b`s, a full turn of
the pointer. That is where Neary's exponential garbage comes from.

**And view 1 read the other way.** A tag system with deletion `d` is a
cyclic program of period `d` in which entry 0 appends `R(x)` and the other
`d - 1` entries append nothing for either letter. Under ais523's
prefix-XOR register a program costs nothing in the table, so here the
deletion is free as well: the command string of one period is the latching
dequeue, the appends of `u` (live when `c` was read), the one append of `b`
(live when `b` was read), and `d - 1` blind dequeues, padded to `2^e`.

**Growth [ran].** [`scripts/bintag/growth.py`](scripts/bintag/growth.py):
the binary tag word grows by a factor of about `s` per pass. For `C = (1),
(0 1)` on `1 1` (`d = 8`, `|u| = 80`) the word has `6.7e6` letters at the
14th simulated cyclic tag step; for a 4-appendant program (`d = 16`,
`|u| = 320`), `8.8e6`. A machine running Neary's system can be checked in
simulation for a dozen cyclic tag steps at most, against tens of thousands
for the systems of the existing machines.

## 3. What a machine pays for it **[hand]**

There are three places a machine can keep the phase (the read position mod
`d`), since a blank background holds no period of its own: in a count on
the tape (a ruler), in a position (the pointer of view 3), or in the period
of the program (view 1 under a register). The three layouts below are those
three.

### 3.1 With ais523's register: one command too many

In view 1 the deletion is free, so the whole question is the queue machine.
The register-driven machines here run a queue with **two command kinds**,
and the two letters' appendants come from a family that one append command
can write:

| machine | commands | what an append writes |
|---|---|---|
| `(3, 8)`, `(8, 3)`, `(2, 13)`, `(2, 14)`: Grill Tag | `0`, `1` against a gate | `1` (open gate), or `0` and close |
| `(4, 5)`, `(14, 2)`: bit queue | `A`, `D` | one digit, `1` or `0 1`, chosen by the front bit |
| `(13, 2)`, `(5, 4)`: parity queue | push, pop | `1 0 1` or `0 1 0 1`, chosen by the parity of the zeros |

A binary tag system needs one read letter to control a long appendant of
*arbitrary* letters (`u` holds the whole cyclic program). Take the `(3, 8)`'s
gate ([`3x8.md`](3x8.md) section 3) as the cheapest form of "the last letter
read is remembered": two commands against two gate states give four cases,
and Grill Tag uses all of them (nothing; append `1`; append `0` and close;
dequeue). Binary tag needs

- a dequeue that works under **both** gate states, because the `d - 1` blind
  dequeues of a period meet both letters and nothing may be appended between
  them: that is a whole command;
- an append of `b` and an append of `c` under the open gate (`c` was read),
  both leaving it open, since `u` is arbitrary;
- under the closed gate (`b` was read) the appends do nothing, or for
  Neary's `R(b) = b` one of them writes a `b`.

That is three commands. With two, one command is the dequeue and the other
writes one fixed letter, so `u` is `c^n` or `b^n`; letting the append close
the gate gives back appendants `c^n b`, and that is Grill Tag, not binary tag.
The bit queue's trick (a word in one cell, chosen by the front bit) doesn't
apply either: what has to be chosen is the `j`-th letter of `u`, which only
the command can know. And the parity queue has no front letter to read.

The appendants also have to differ in length: if `|R(b)| = |R(c)|` the
length of the word after `n` steps is `L0 - n(d - |R|)` whatever the data,
so halting is decided by the length alone. So the "second kind of trip" that
Grill Tag pays for a mute dequeue is paid here too, on every period in which
`b` was read.

A third command kind costs a third exit of the register, or two register
bits per command with the first one remembered (a third gate form, or a
state), or a prefix code with a pending bit on the tape. Each is at least
one state or one symbol on top of the architecture it is added to.

### 3.2 With a pointer: view 3

View 3 is cyclic tag with the step split between the letters: `c` copies
track `w` without moving the pointer, `b` moves the pointer. Under a register
the pointer moves once per sweep whatever the data, so a step that does not
move it can't come off a register at all. Without one it is a cyclic tag
machine with an explicit pointer, a copy with marks and a restore (a `c`
copies without consuming), and fixed-length tracks padded with garbage: the
Woods–Neary kind of machine, whose standard forms are the 2009 frontier
cells, not the cells below it.

### 3.3 With a ruler: view 1 on the tape

Program `u` on the tape, the stream after it. Jobs, in entries, at the least
I can see: latch the front letter (2); skip `d - 1` letters by a zigzag
between a ruler of `d` cells and the front of the stream (mark the ruler,
cross to the front, delete, cross back, notice the ruler's end: about 8 to
10 with the crossings); copy `u` letter by letter (find the next unmarked
letter, carry `b` or `c` to the end in two states, write, return, restore
the marks: about 12 to 16); append `b` (2 to 4); the halt when the stream
runs out mid-skip (1). That is 25 to 33 entries of work before the symbols
for marked letters, ruler cells and the boundary between program and stream
are counted, and every crossing state has an entry on each of them. Every
open cell has 24 entries or fewer.

### 3.4 Against the walls

| cell | wall now (best system) | binary tag through 3.1 |
|---|---|---|
| `(12, 2)` | parity queue: 26 jobs for 24 entries, the halt 2 entries short ([`12x2.md`](12x2.md)) | needs a front letter, which the parity queue drops; the cheapest known two-symbol machine with one is the `(14, 2)` at 28 entries, and the third command (a register state, 2 entries) comes on top: about 6 short |
| `(2, 12)` | Grill Tag: 26 jobs for 24 entries, 1 symbol short ([`grill/recut-2x12.md`](grill/recut-2x12.md)) | Grill Tag's gate plus a third command: at least 1 symbol more, so at least 2 short |
| `(7, 3)`, `(3, 7)` | Grill Tag, bit queue, parity queue: 21 entries and no halt, 1 short | the same plus a state or a symbol (3 entries each, no entry is spare in these tables): about 4 short |
| `(4, 4)` | the `(5, 4)`'s 20 entries; `IPQ44` 15 + halt on a modified parity queue | parity queue again: no front letter |

**Verdict.** Binary tag systems change the program, not the machine. In
every paradigm that has reached the frontier the program is already free,
and the walls are in the queue mechanics (the halt, the mute dequeue, the
end of the queue). The binary tag form moves none of these and adds a
third command kind. The two letters are cheap only in the queue's alphabet,
which was never the scarce part: Grill Tag's and the bit queue's queues are
binary too.

## 4. Variants, and where else the shape turns up

**Small deletion.** [cited, not opened] Binary tag systems with deletion 2
have decidable halting and reachability (L. De Mol, *Solvability of the
halting and reachability problem for binary 2-tag systems*, Fundamenta
Informaticae 99 (2010) 435–471, doi:10.3233/FI-2010-257). Deletion 3 is
where Post's `000/1101` lives, open since the 1920s, with no universality
construction. Neary's deletion grows with the program (`4p`, `10p`;
Halava–Salo `24p`), and a fixed universal cyclic tag program would make it
a constant in the hundreds or more. So there is no small-deletion variant
to build on. It isn't needed under a register, where `d` is free (3.1), and
without one any `d` that a table can't count in its states needs a ruler
(3.3). **[hand]**

**Padding to `2^e`.** [hand, arithmetic] One period under the register is
`1 + |u| + 1 + (d - 1) = d(s + 1) + 1` commands. With Neary's and
Halava–Salo's `d` even this is odd, never a power of two, so their systems
would need a no-op command (a fourth kind) or an odd-`d` variant of the
construction (for instance five sub-phases with `p` odd, and `s + 1 =
(2^e - 1)/d`). The second looks routine; neither was built, since 3.1 stops
the design before it.

**"Tags where a 0 at a live entry writes output."** [`7x3-variants.md`](7x3-variants.md)
section 7 found nothing on these. Neary's systems are one: `b -> b` is a
letter read at the live entry writing output, and they are universal. It
doesn't transfer to the systems of the near-miss tables
([`strict-chase.md`](strict-chase.md) section 6), where a cell's two letters
emit the same word up to one cell and every live run is written out on
every pass. Neary's universality comes from the phase choosing *which*
track of `u` is written; in those systems the phase chooses only alignment
and halting, never content. Strict Grill Tag comes nearest: its lone `0`s
(a `1` read on a dead run) shift the phase exactly as Neary's `b` does, but
its live runs fire in program order whatever the phase, so there is no
track to choose. **[hand]**

## 5. Where this leaves the paradigm

Retired, with the reason on the page. **[hand, on the bench of section 2]**

- The deletion can be done structurally in exactly the two ways a blank
  tape allows (the register's period, a pointer), and both turn it into a
  cyclic tag program: the binary tag form is cyclic tag with one live entry
  (view 1) or with the step split between the letters (view 3).
- What a machine pays is in the queue, not the program: one letter has to
  control an appendant of arbitrary letters, which takes three command kinds
  against the two of Grill Tag, the bit queue and the parity queue (3.1), or a
  ruler and a marked copy without a register (3.3, 25 to 33 entries before
  symbols).
- Against the walls, on the architectures known here: about two symbols
  short at `(2, 12)`, about 6 entries short at `(12, 2)` (the `(14, 2)`'s
  front letter plus a command), about 4 entries short at `(7, 3)` and
  `(3, 7)`, and no fit at `(4, 4)`, whose parity-queue architecture has no
  front letter (3.4). These are counts of jobs on known layouts, not lower
  bounds over all tables.
- Two by-products: the bench (three views, Neary's `u` from Table 1, both
  checked), and the observation that Neary's systems are the missing prior
  art for "a 0 at a live entry writes output", with the reason it doesn't
  carry to the near-miss systems.

**[open]** Whether some other machine architecture (not register + gate,
not register + carried bit, not parity) makes three command kinds as cheap
as two. Nothing in this lane points to one.
