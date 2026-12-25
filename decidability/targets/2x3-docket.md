# The `(2, 3)` docket: machines the default search leaves

The residue of [`2x3-structure.md`](2x3-structure.md) has 14,743 machines.
`utmost rank` at its default effort gives a closed set and a rank to all but
49 of them: the 35 of `../structure/residue_norank_partial.tsv` and 14 of the
1,743 that run did not reach (`../structure/residue_unsearched_triage.tsv`).
This file is the record of those 49: what each does as far as it is known,
whether it has a certificate, and how the certificate was found.

Status on 2026-12-25:

| | machines |
|---|---|
| no certificate at the default effort (90 s a machine for the 1,743) | 49 |
| of which the class table has one anyway (raised effort, or the default with more time) | 16 |
| of which the table lacks (`../data/2x3-no-certificate.tsv`) | 33 |
| delivered here, in `../data/2x3-certs-docket.txt` | 22 |
| open | 11 |

The 11 open machines, by name:

```
1LA---2LB_1LA2RB0RB   1LB---2LB_1LA2RB0RB   1LA2LB---_2LA1RB0RB
1LB1LA---_2LA0RB1RB   1LA2LB0RA_1RA1LA---   1LA2LB0RA_1RA2LA---
---2LB1RB_1LB2RB0RA   1LB---0LB_2LA2RB0RB   1LB0LB---_2LA1RB0RB
---1LA1RB_2RB2LB1RA   1LB0RB---_2LA1LB1RA
```

Marks used below:

- **kernel**: the certificate was emitted as a Lean module of its own
  (`docket --lean`) and passed `decide +kernel`, with `#print axioms` showing
  `propext` and `Quot.sound` only. Run against the build of `Utmost.Rank` in
  the main checkout, one machine at a time; the class table checks the same
  certificates again when its chunks are built.
- **rust**: checked by `Mitm::check` and `rank::check`, the Rust mirrors of
  the Lean checkers, and not in the kernel.
- **run**: checked by running the machine, over the range stated.
- **hand**: an argument made by hand and not checked by a program.
- **conjecture**: believed and not checked.

## What the search misses

A rank is a list of weighted automata that run over the closed set's own two
side automata, so those automata are all a level can condition on. For a
machine that halts from nearly everywhere the closed set is tiny, and the
search takes the smallest that settles the small start configurations: one
to four states a side for most of the 49. A level then has one matrix per
tape symbol and no way to tell, say, an even position in a block from an odd
one, however large its matrices are allowed to be.

The fix that settled 35 of the 49 keeps the marked set and refines the side
automata: the product of each side with a small *labelling* automaton, with a
class marked exactly when its old class was. The default rank search then
succeeds over the refined certificate, usually in seconds. Four kinds of
labelling were enough:

- a window: the one, two or three cells nearest the head;
- a parity: of the distance to the nearest cell holding a given symbol
  (`p0`, `p1`, `p2`), of the distance to the far end of the support (`pe`), or
  of the number of 1s (`c1`). These serve counters whose digits are pairs of
  cells, where the default rank cannot see which cell of a pair the head is on;
- for one machine, the classes of its own round count: the automaton that
  says what a left half-tape will add to the number of rounds still to come
  (see "Settled by the classes of its round count" below);
- for two machines, a two- or three-state automaton together with marking the
  *greatest* closed set over the refined sides (`--regrow`), because the
  default closed set left non-halting start configurations of span 7 and more
  unmarked, and no rank can exist over such a set.

The raised effort of `../data/2x3-certs-raised.txt` found 12 of the 49 by
trying later closed-set candidates, which works for the same reason: a later
candidate has other side automata over much the same marked set.

A natural change to the search itself, not made here: when no rank is found
over a closed set, retry over its products with `w1`, `p0`, `p1`, `p2` on
either side and on both. On these 49 that is at most a few dozen short
searches a machine.

## Tools

- `examples/docket.rs` (`cargo run --release --example docket -- <SPEC>
  ...`) is the probe everything here was done with. It prints a machine's
  closed set, the levels found and the transitions left; refines the sides
  (`--lwin K`, `--rwin K`, `--lprod NAME|TABLE`, `--rprod NAME|TABLE`,
  `--regrow`); tries a menu of labellings (`--menu`, `--pairs`, `--greedy`);
  audits start configurations by span (`--growth K`); and writes what it
  finds (`--save FILE` in the format of `utmost rank --certs`, `--lean NAME`
  as a Lean module). Its header says how a side automaton is written.
- `../docket2x3/tm.py` traces one run; `slowest.py` finds the slowest halting
  start of each span; `triage.py` ran the 1,743; `macro.py` holds the round
  maps of five machines and checks them against the machines; `hankel.py`,
  `linrep.py` and `classes.py` compute the rank, a linear representation and
  the classes of a round count.
- `utmost rank --time-limit SECONDS` bounds the time spent on one machine, so
  a list cannot be held up by one of them.

`../data/2x3-certs-docket.txt` holds the 22 delivered certificates, one
machine a line, each after a comment with the command that produced it. Pass
it to the class run with `--certs`.

## The 49 machines

`table` says whether the class table already has a certificate from the
search (`raised`: in `2x3-certs-raised.txt`; `default`: found at the default
effort given more than the 90 seconds of the triage) or lacks one. `how` is
the probe's options; the sides are the refined closed set's. Slowest halts are
over all start configurations of span 9 (run).

### Settled by a window (19)

One to three cells of context next to the head are what the rank lacked.
Apart from the last row these were not analysed further by hand.

| machine | table | how | sides, levels | slowest halt, span 9 | mark |
|---|---|---|---|---|---|
| `---0LA0LB_2RB1RA1LB` | lacks | `--lwin 2 --rwin 1` | 9x4, 16 | 75 | kernel |
| `---0LA1RB_2LB2RB1LA` | lacks | `--rwin 1` | 18x17, 13 | 111 | kernel |
| `---0LB1LB_1RA2RB2LA` | lacks | `--lwin 1` | 3x1, 11 | 56 | kernel |
| `---0LB2LB_1RB2RB1LA` | lacks | `--lwin 2 --rwin 1` | 9x5, 19 | 114 | kernel |
| `---1LA1RB_1LA2LB2RA` | lacks | `--lwin 1 --rwin 1` | 3x3, 13 | 84 | kernel |
| `---1LA1RB_2LA2LB2RA` | lacks | `--rwin 1` | 1x3, 12 | 71 | kernel |
| `---1LB1RA_2RA2LA2RB` | lacks | `--lwin 1` | 3x1, 10 | 70 | kernel |
| `---2LB1LB_1RB2RB0LA` | lacks | `--rprod w1` | 13x8, 15 | not run | kernel |
| `---2LB1RB_1RA2RA1LB` | lacks | `--lwin 1` | 3x1, 14 | 357 | kernel |
| `1LB---0RB_1RA2LB0LA` | lacks | `--rwin 1` | 9x19, 26 | 158 | kernel |
| `1LB---1RB_1RA2LB0RA` | lacks | `--lwin 1` | 3x1, 15 | 44 | kernel |
| `1LB2RB---_1RA2LA0RB` | lacks | `--lprod w1` | 28x12, 29 | 214 | kernel |
| `---0LB1LB_2RB2LA1RB` | lacks | `--rwin 3` | 12x75, 32 | 67 | kernel |
| `---0LB1RB_2LB2RB1LA` | lacks | `--lwin 3 --rwin 1` | 35x3, 26 | 340 | kernel |
| `---0LB1LB_2RB0RA2LA` | raised | `--lwin 1 --rwin 1` | 3x4, 12 | 53 | rust |
| `---1LB2LB_1RB2RB0LA` | raised | `--rwin 1` | 1x5, 10 | 39 | rust |

Three more with a certificate in the table also yield to a window:
`1LA---0RB_2LB2RB0RA` (raised; `--rwin 1`, 2x3, 14 levels; its slowest halt
at span 9 takes 5,069 steps), `1LB0LA---_1RA0RB0RA` (`--rprod w1`, 35x127,
31 levels) and `1LB0RA0LB_1LA1RB---` (`--rprod w1`, 47x87, 20 levels); the
last two get a certificate from the default search in the class run, which
gives them more than the 90 seconds of the triage. Mark: rust.

`---0LB1RB_2LB2RB1LA` is a quadratic sweeper whose closed set is three
classes, the head running left over blanks. B moving right turns 1s into 2s
up to the first 0, writes 2 there and steps back onto a 2; from there A and B
zigzag left a pair of cells at a time (`11 → 12`, `21 → 10`, `01 → 20`),
bounce off a 2, and halt when A meets a 0. From `B:[1]1^n` each round uses up
one 2 of a block of 2s on the left while the support grows (hand). Over the
default closed set the 9 transitions left have no level of any shape up to
dimension 3 with entries up to 2 or dimension 4 with entries 0 and 1 (run:
the solver refuted each shape within its budget), and windows up to 2x2, the
parities, every two-state right labelling and additive levels found by
linear programming (`../docket2x3/lprank.py`) all fail. Three cells on the
left, which is one pair of the zigzag and the cell before it, and one on the
right are enough.

### Settled by the classes of its round count (1)

| machine | table | how | sides, levels | slowest halt, span 9 | mark |
|---|---|---|---|---|---|
| `1LA---2LB_2LA2RB0RB` | lacks | `--lprod T --rwin 1`, `T` below | 34x3, 31 | 305 | kernel |

This is one of the walk-and-sweep counters described under the open
machines, and the one whose count grows linearly. Let `N(w)` be the number of
rounds before the walk leaves the word `w`. Call two words `u`, `u′`
equivalent when `N(uv) − N(u) = N(u′v) − N(u′)` for every `v`: appending the
same cells adds the same number of rounds. That is a right congruence, so its
classes are the states of an automaton reading a half-tape from its far end,
which is what a left side automaton is. For this machine there are 14 classes
(run: words up to length 12, tested against every `v` up to length 6). As a
side automaton over the tape's symbols, with 0 and 2 read as the word's two
symbols and a 1 (a wall) sending every state back to the first:

```
T = 0,0,1/0,0,2/3,0,4/5,0,6/3,0,7/8,0,6/3,0,9/10,0,11/12,0,13/10,0,13/9,0,13/10,0,7/8,0,13/10,0,9
```

Over the product of the default closed set with `T` on the left and one cell
on the right the default search finds a rank of 31 levels. (Three cells on
both sides also work: `--lwin 3 --rwin 3`, 22 levels over 13,851
transitions, against 885 here; rust.) The
classes come from the machine and not from a menu, which is why this route is
worth repeating; it needs a count whose classes are finite, and the
suffix classes of this same count are not (more than 60).

### Settled by a parity (13)

| machine | table | how | sides, levels | slowest halt, span 9 | mark |
|---|---|---|---|---|---|
| `---1LB1RB_0LA2RB1LA` | lacks | `--rprod p0` | 1x2, 7 | 352 | kernel |
| `---0LA2LB_2RB1LA1RB` | lacks | `--rprod p1` | 10x5, 13 | 122 | kernel |
| `---2LA1LB_1RB2RB0LA` | lacks | `--lprod c1` | 2x2, 8 | 121 | kernel |
| `0LB---0RB_2RB1LA0LA` | lacks | `--lprod p1 --rprod p1` | 5x12, 8 | 116 | kernel |
| `1LB0RA---_1LA1RA2RB` | lacks | `--rprod p0` | 2x2, 13 | 257 | kernel |
| `1LB0RA2LB_1RA1LA---` | lacks | `--lprod p1` | 26x8, 18 | 116 | kernel |
| `1LB1RB---_1RA2RA0LB` | lacks | `--lprod pe --rprod p0` | 3x8, 27 | 202 | kernel |
| `---0LB1RB_2RB1LA0LA` | raised | `--lprod p0` | 2x3, 9 | 382 | rust |
| `---0LB1RB_2RB1LB0LA` | raised | `--rprod p1` | 1x5, 9 | 334 | rust |
| `---1LB1RB_0LB2RB1LA` | raised | `--lprod p0 --rprod p0` | 4x2, 10 | 348 | rust |
| `0LB---0RB_2RB1LB0LA` | raised | `--lprod p1 --rprod p1` | 5x12, 10 | 160 | rust |
| `1LB0LB---_2LA0RB1RB` | raised | `--lprod p1` | 12x1, 15 | 93 | rust |
| `1LB2LB0RA_1RA2LA---` | raised | `--lprod p1 --rprod p1` | 10x3, 26 | 249 | rust |

Two of them were worked out by hand first, and the labelling was chosen from
what they do (hand):

- `---1LB1RB_0LA2RB1LA`. A 0 is a wall that is never rewritten, and the head
  crosses a wall only leftward. Between two walls the machine runs a binary
  counter whose digits are pairs of cells (`22` for 0, `21` for 1), so a
  block of `n` cells costs about `2^(n/2)` steps. Its closed set is empty:
  every configuration halts. The rank needs the parity of the distance to the
  nearest 0, which says which cell of a pair the head is on.
- `---0LA2LB_2RB1LA1RB`. The same kind of counter, with its pairs aligned to
  a 1 that stays fixed on the right; hence the parity of the distance since
  the last 1.

Of the others, six have slowest halts that roughly double every two cells
(`---0LB1RB_2RB1LA0LA`, `---0LB1RB_2RB1LB0LA`, `---1LB1RB_0LB2RB1LA`, the two
`0LB---0RB_…` machines and `1LB0RA2LB_1RA1LA---`); that they are pair
counters of the same kind is a reading of the growth and the label, not an
analysis (conjecture). Four grow quadratically (`1LB0RA---_1LA1RA2RB`,
`1LB1RB---_1RA2RA0LB`, `1LB2LB0RA_1RA2LA---`, `1LB0LB---_2LA0RB1RB`), and
`---2LA1LB_1RB2RB0LA` irregularly; there the parity presumably follows two
states that alternate along a sweep (conjecture).

### Settled by a larger closed set (2)

| machine | table | how | sides, levels | mark |
|---|---|---|---|---|
| `---2LB1RB_1RB2RB1LA` | raised | `--lprod 0,1,2/2,2,2/2,2,2 --rwin 1 --regrow` | 12x25, 8 | rust |
| `1LA---1LB_2LA2RB0RB` | raised | `--lprod 0,1,1/1,1,1 --regrow` | 33x32, 6 | rust |

Over the default closed set the search stops with 3 transitions and 1
transition left. Both sets leave start configurations of span 7 and more
that neither halt nor enter the set (run: `--growth 9`), so those
transitions cannot be ranked. The labelling splits off the half-tapes of
length 0 and 1 (and 2), and the greatest closed set over the refined sides
contains the missing configurations.

### With a certificate in the table and none found here (3)

`0LB---1RA_2RB0LB2LA` and `1LB0RA---_1LA1RB0LB` get their certificates from
the default search in the class run, which gives them more than 90 seconds;
`1LB0LA---_2LA0RB1RB` from the raised effort (a later closed set, 8x2, whose right automaton is the parity
of the run of 1s next to the head).

## The open machines

For nine of the eleven the default closed set settles every start
configuration up to span 10 (run: `--growth 10`, no start unresolved; to span
13 for the three of "Zigzags" below), so what is missing is the rank alone.
For the last two the closed set itself is missing. None of them looks like
anything but a counter; the difficulty is in the certificate format, not in
deciding them.

### Walk-and-sweep counters (4 open; round maps checked for five)

Five machines share one loop; the fourth of the table below now has a
certificate (above). State B sweeps right over nonzero cells,
rewriting them, to the first 0; there it writes a symbol and turns. The
machine then walks left through the cells it has swept, in states A and B,
rewriting them; the walk turns back when B meets a nonzero cell, and B sweeps
right again to the blank one cell beyond where it turned before. The third
symbol on the left is a wall: A halts on it, and B turns on it and rewrites
it. If the walk runs off the left end of the support it runs over blanks for
ever, which is the closed set.

So one round takes the word of swept cells to another word, one cell longer,
and the machine halts when a walk reaches a wall in state A. Each sweep
leaves only two symbols, written 0 and 1 below. With the head in state B on
the blank to the right of a word `w`, a round is (run: `macro.py` compares
each map with the machine on 2,000 random words of length up to 14, no
mismatch):

| machine | round | rounds from `1^n` |
|---|---|---|
| `1LA---2LB_1LA2RB0RB` | `P 11 S ↦ P 00 S̄ 1`, `S` with no `11`, `S̄` its complement | `2^⌊n/2⌋ − 1` |
| `1LB---2LB_1LA2RB0RB` | number the cells from the right end; `j` is the least even number whose cell is 1; cells `1..j` are complemented and 1 is appended | `2^⌈n/2⌉ − 1` for `n ≥ 2` |
| `1LA2LB---_2LA1RB0RB` | `P 11 S ↦ P 10 S′ 0`, `S` with no `11`; `S′` is `S` with each `01` made `00` and every other 0 made 1 | 1, 3, 4, 9, 10, 21, 22, 45, 46, 93, … from `n = 2` |
| `1LA---2LB_2LA2RB0RB` | `P 11 S ↦ P 00 S′ 0`, the same `S′` | 1, 1, 3, 3, 4, 4, 5, 5, … from `n = 2` |
| `1LB1LA---_2LA0RB1RB` | `P 10 S ↦ P 00 S′ 1`, `S` a string of `1` and `00`; `S′` is `S` with `1` made `0` and `00` made `10` | 0 |

When the word has no place for the walk to turn (no `11`, no even cell
holding 1, no `10` before such an `S`), the walk leaves the word on the left.
The first three count in binary and take time exponential in the span
(slowest halts at spans 7 to 10: 172, 298, 640, 1114; 937, 1058, 3939, 4188;
179, 593, 657, 2357). The last two are quadratic (159, 226, 305, 396; 167,
236, 317, 410).

**The count is a weighted automaton.** Let `N(w)` be the number of rounds
before the walk leaves `w`. Its Hankel matrix over all words of length up to
6 on each side has rank 4, 5, 11, 9 for the first four machines, and already
has it at length 3, 3, 5, 5 (run), so `N` is computed by a weighted automaton
of that dimension over the rationals, and by none smaller. For the fifth the rank is still
growing at length 6 (7, 12, 18, 24). For the first machine the automaton is
explicit and has entries in `{0, 1, 2}`: start from `(a, b, c, e) = (0, 0,
1, 2)`, read `w` from right to left, and apply

```
on 0:  (a, b, c, e) ↦ (a,     0, e,  2b + 2c)
on 1:  (a, b, c, e) ↦ (a + b, c, 2b, 2b + c)
```

Then `N(w) = a` (run: all 32,767 words of length up to 14). Here `b = N(1w)
− N(w)`, `c = N(11w) − N(1w)` and `e = N(110w) − N(w)`: what a 1, a second
1, and a `110` in front of `w` would add.

**Where the rank fails.** The closed sets of the four open machines have
three or four left states and one right state, and the search stops with 11,
28, 11 and 22 transitions left, of 36, 40, 26 and 40. For the first and third machine
all of them lie in one state of the left automaton, its sink (the left
half-tape holds a wall the walk can still reach). Over that state a level is
a single unlabelled weighted automaton, and it has to carry the whole count: the
number of rounds still to come, with the word cut at the head, a wall on the
left and unswept cells on the right. The search's shapes reach dimension 5
with entries 0 and 1, or 4 with entries up to 2, at the raised effort; the
count alone has dimension 4 with entries up to 2 for the first machine and
more for the others, before the head and the walls are added. Windows up to
four cells on one side and three on both, the parities above, the parity of
every run with a window on the right, and every pair of parities on the two
sides do not bring the count within reach (run: `--menu`, `--pairs`,
`--greedy` at 30,000 to 40,000 conflicts, the windows at 400,000; the raised
effort without labels). The classes that settled the fourth machine do not
exist here: for the three exponential counters appending cells multiplies
the count, and for `1LB1LA---_2LA0RB1RB` both the prefix and the suffix
classes number more than 60 at length 12.

A level need not be the exact count, so this does not show that no rank
exists (conjecture: one does, with a level of dimension between 6 and 20).

### Two more of the same family (2, not analysed)

`1LA2LB0RA_1RA1LA---` and `1LA2LB0RA_1RA2LA---`. Here A does both halves:
it walks left turning 0 into 1, and on a 2 it turns and runs right erasing
2s; B is the one-cell test after A meets a 1, and halts on a 2. Slowest halts
at spans 7 to 10: 149, 236, 343, 470 and 139, 184, 233, 290, so quadratic.
24 of 38 transitions are left, again all in the sink class of a 4x1 closed
set. No round map was derived.

### Zigzags of linear time (3)

| machine | closed set | left at default | slowest halt, spans 10 to 13 |
|---|---|---|---|
| `---2LB1RB_1LB2RB0RA` | 3x1, 2 classes marked | 12 of 42 | 190, 204, 229, 249 |
| `1LB---0LB_2LA2RB0RB` | 22x6 | 131 of 1,216 | 76, 88, 110, 144 |
| `1LB0LB---_2LA1RB0RB` | 12x5 | 144 of 527 | 86, 102, 118, 137 |

All three halt or enter their closed set from every start up to span 13, in
time that grows by some tens of steps a cell (run). The last two are of the
walk-and-sweep family, except that the walk writes 0s, which stop the sweep
back before it reaches the right end, so a round does not return to one
place and no round map of the kind above exists. In `---2LB1RB_1LB2RB0RA`, B
moving left fills 0s with 1s until it meets a 1 or a 2, and the trace from
`A:111[2]` (82 steps, ending on `22 0 1 2 0 1 0 1 0`) turns at nearly every
cell. A machine of linear
time should have a short rank, and it is not understood why these do not
yield to windows or parities (run, at 400,000 conflicts: for the first,
windows up to four cells on one side and three on both; for the other two,
three cells on one side with one on the other). A
fourth machine of this kind, `---0LB1LB_2RB2LA1RB`, did yield to three cells
on the right, so the likeliest reading is that the potential counts patterns
a few cells longer than the windows tried (conjecture).

### No closed set (2)

`---1LA1RB_2RB2LB1RA` and `1LB0RB---_2LA1LB1RA`. The default search patches
a closed set together six times and still leaves start configurations that
neither halt nor enter it: 182 and 20 of span 7, then 1,144 and 726 of span
8, 5,871 and 8,166 of span 9 (run: `--growth 9`, within 100,000 steps). At
`--max-span 8` no closed set is found at all (the class run's raised
effort, `../data/2x3-no-certificate.tsv`). The unresolved starts are
translated cyclers with a block that grows by two cells a period (run, 3,000
steps each):

- `---1LA1RB_2RB2LB1RA` from `B:[0]111101`: the tape is `22 1^k 0 1` then
  `2^5 1^(k−2) 0 1`, alternately, with `k` growing by 2 every 30 steps and
  the left end moving left.
- `1LB0RB---_2LA1LB1RA` from `A:201222[1]`: the tape is `2 0 1 0^k 1 0 1 00
  1 0 1`, with `k` growing by 2 every 38 steps.

In the first machine B turns a run of 1s into 2s moving left, and A and B
alternate turning a run of 2s back into 1s moving right, so which of them
arrives at the end of a run goes by the parity of its length; halting is A
on a 0. Each family above is a regular set, so a closed set should exist
(conjecture), but
the greatest closed sets over the patched sides refined by windows, and over
a side that tracks the parity of every run (`--left`/`--right` with the
seven-state run-parity automaton), do not contain them (run).

**Both worked out by hand, and both now have a certificate** (added later on
2026-12-25; `../data/2x3-certs-noset.txt`). The counts at the head of this
file and the list of open machines there predate this.

Scripts: `../docket2x3/noset/`.

#### `---1LA1RB_2RB2LB1RA`

```
A: 0 halt   1 -> 1LA   2 -> 1RB
B: 0 -> 2RB   1 -> 2LB   2 -> 1RA
```

**How it moves (hand).** The head moves right only over 0s and 2s and left
only over 1s. Moving right, B turns a 0 into 2 and stays B; on a 2 either
state writes 1 and becomes the other. Moving left, A leaves 1s alone and B
turns them into 2s. It turns from right to left on a 1, keeping its state,
and from left to right on a 2 (the state changes) or, for B, on a 0 (which
becomes 2); A on a 0 halts. So a cell that is not 0 never becomes 0 again.

**No run stays in a bounded part of the tape (hand).** A bounded run that
does not halt is periodic, and the leftmost cell it visits is one where it
turns from left to right. That cell holds 2 at the turn and 1 after it, and
only B moving left through it could write 2 again, which would take the head
further left.

So a run that never halts leaves every bounded region, and there are two
ways to do that:

1. **To the right.** The head reaches a blank with only blanks to its right.
   In state A that halts; in state B the machine writes 2s for ever. The set
   `B:[0]` with a blank right half-tape, any left half-tape, is closed.
2. **To the left.** A halts on a blank, so the left end of the support is
   pushed only by B, which walks left over 1s to the blank next to them,
   writes 2 and turns. Write `(a, W)` for the configuration `B:[0] 2^a W`
   with a blank left half-tape, `a ≥ 1`. The sweep back right turns `2 2^a`
   into `2 1^a` and arrives at `W` in state A if `a` is odd, B if `a` is
   even. From there (hand, each a few steps; run: `noset/m1.py rows`, 2,700
   random tapes, no mismatch):

   | from | to |
   |---|---|
   | `(a, 0…)`, `a` odd | halts |
   | `(a, 1 W′)`, `a` odd | `(2, 1^a W′)` |
   | `(a, 11 W″)`, `a` even | `(a + 3, W″)` |

   and in the other cases (`a` odd before a 2; `a` even before `0`, `2`,
   `10`, `12`) the head goes on into `W`. The first two rows give a cycle
   that needs nothing of `W′`:

   ```
   (2, 1^k W′) → (5, 1^(k−2) W′) → (2, 1^(k+2) W′)      k ≥ 3
   (a, 1 W′) → (2, 1^a W′)                               a odd, a ≥ 3
   ```

   30 steps for the first line, the support growing by two cells on the
   left. The head never goes more than six cells from the left end, so the
   right half-tape beyond the first few cells is arbitrary. This is the
   cycler of `B:[0]111101`, and the `0 1` at its right end plays no part.

**That is all of it, as far as checked (run).** `noset/m1.py` runs every
start configuration of a span until it halts, reaches family 1, or reaches
`(a, 1…)` with `a` odd and at least 3 or `(2, 111…)`. Up to span 9 nothing
is left over: 224,567 starts of span 9 halt, 67,053 end in family 1 and
23,308 in family 2.

**The closed set.** The cycle of family 2 passes through 30 shapes in its 30
steps, each a word of at most six cells between the blanks and the head and a
beginning of the right half-tape:

```
left  (blanks beyond):  nothing, 1, 11, 111, 1111, 2, 21, 211, 2111, 21111, 211111
right (anything after):  2^i 1^j with i ≤ 5, or a blank half-tape for family 1
```

So the left automaton holds those eleven words and one state for every other
half-tape (12 states), and the right one says whether the half-tape is blank
and otherwise how it begins: the length of the run of 2s at the head up to
5, and of the run of 1s after it as far as the cycle looks (19 states).
`noset/m1_sides.py` prints both. The marked set is the greatest closed set
over them, 244 of 1,368 classes.

Why the search missed it: its side automata are grown to hold one
configuration or learned from short experiments, and this set needs the left
word exactly and six cells of the right at once, 12 by 19 states where the
patched sets had found a few. A parity is not enough either: over the left
automaton that keeps only the parity of the run of 1s (`2 (11)*`, `2 1 (11)*`
and so on) 12,450 starts of span 9 are left unresolved, because the cycle
needs `a ≥ 3` and `k ≥ 3` and not only `a` odd (run).

**Certificate (kernel).** Over those sides the default rank search finds six
levels, three free and three of dimension 2 with entries 0 and 1, over 3,015
transitions, in 0.2 s. Every start up to span 9 halts or enters the set (run:
`--growth 9`, unresolved 0; slowest halt 128 steps, longest run into the set
111). Weight (1,368 − 244) × 3 × (1 + 3 + 12) = 53,952. The line is in
`../data/2x3-certs-noset.txt`; `utmost rank 2 3 --from` a list holding the
machine `--certs` that file `--no-search` reports it read and checked. As a
Lean module of its own (`docket --lean`) it passes `decide +kernel` in 7 s,
and `#print axioms` on its `_decided` theorem shows `propext` and
`Quot.sound`.

```
L=$(python3 decidability/docket2x3/noset/m1_sides.py | sed -n 1p)
R=$(python3 decidability/docket2x3/noset/m1_sides.py | sed -n 2p)
cargo run --release --example docket -- ---1LA1RB_2RB2LB1RA --left "$L" --right "$R" --quiet
```

#### `1LB0RB---_2LA1LB1RA`

```
A: 0 -> 1LB   1 -> 0RB   2 halt
B: 0 -> 2LA   1 -> 1LB   2 -> 1RA
```

**How it moves (hand).** No transition moves right off a 0, so the head
turns back at once on a blank to its right, and the support grows there by
at most a cell a visit. Moving left over 0s the two states alternate, A
writing 1 and B writing 2; B also walks left over 1s. In macro steps, with
`x` the cell to the left:

```
x A:[0]    →  B:[x] 1          x B:[0]  →  A:[x] 2
x A:[1] 0  →  B:[x] 1 2        x B:[1]  →  B:[x] 1
x A:[1] 1  →  A:[x] 2 1        B:[2] y  →  1 A:[y]
A:[1] 2 y  →  0 1 A:[y]        A:[2]       halts
```

So moving right, A passes pairs `1 2` and leaves `0 1`, and B passes one 2
and leaves 1.

Two ways of not halting:

1. **To the left.** On a 0 with a blank left half-tape, in either state, the
   machine writes `… 2 1 2 1` leftward for ever. That set is closed, with any
   right half-tape.
2. **A cycler that travels right.** With blanks to the right and any `L`,

   ```
   L 1 0 1 0 0 1 0 1 A:[0]   →   L 0 0 1 0 1 0 0 1 0 1 A:[0]      38 steps
   ```

   and over those steps the head does not go left of the first of the eight
   cells, so `L` is never read and this is one family for every `L`. By the
   macro steps (hand; `noset/m2_sides.py orbit` prints the 38 shapes and
   checks the period):

   ```
   1 0 1 0 0 1 0 1 A:[0]
   1 0 1 0 0 A:[1] 2 1 1            the 0 is filled, B walks back and turns
   1 0 1 0 0 0 1 A:[1] 1            one 12 passed
   1 0 1 0 0 0 A:[1] 2 1
   1 0 1 0 0 0 0 1 A:[1]            at the blank
   1 0 1 0 0 0 0 B:[1] 1 2
   A:[1] 2 1 1 2 1 2 1 1 2          the walk left, over the four 0s
   0 1 A:[1] 1 2 1 2 1 1 2
   0 A:[1] 2 1 2 1 2 1 1 2
   0 0 1 0 1 0 1 A:[1] 1 2          three 12s passed
   0 0 1 0 1 0 A:[1] 2 1 2
   0 0 1 0 1 0 0 1 0 1 A:[0]        two more
   ```

   It is the cycler of `A:201222[1]`, whose `2 0 1` is such an `L`.

**That is all of it, as far as checked (run).** `noset/m2.py` runs every
start of a span until it halts, reaches family 1, or reaches the first shape
of family 2. Up to span 10 nothing is left over: of the starts of span 10,
654,765 halt, 244,858 end in family 1 and 150,137 in family 2.

**The closed set.** This is the mirror image of the first machine. Each of
the 38 shapes is a suffix of the left half-tape (the cells from the first of
the eight to the head, at most nine) and the whole right half-tape (at most
nine cells before blanks). The left automaton holds the longest of those 16
suffixes the half-tape ends with, with one state for a blank half-tape and
one for no suffix at all (18 states); the right automaton holds the 16 right
half-tapes exactly, with one state for every other (17 states, 16 after
merging the two that no context tells apart). The marked set is the greatest
closed set over them, 228 of 1,728 classes.

Why the search missed it: the same reason, in the mirror. The set needs up
to nine cells exactly on one side together with a window of up to nine on
the other; the side derived from either hand-written one alone has 60 and 219
states.

**Certificate (kernel).** Over the merged sides (18 by 16) the default rank
search finds 15 levels over 3,818 transitions in 3 s: eight free, six of
dimension 2 with entries 0 and 1, and one of dimension 3 with entries up to
2. Every start up to span 10 halts or enters the set (run: `--growth 10`,
unresolved 0; slowest halt 93 steps, longest run into the set 113). Weight
(1,728 − 228) × 3 × (1 + 8 + 24 + 9) = 189,000, above the 150,000 aimed at.
The line is in `../data/2x3-certs-noset.txt`, read and checked by `utmost
rank 2 3 --from … --certs … --no-search`; as a Lean module of its own it
passes `decide +kernel` in 9 s with a peak of 2.4 GB (the first machine's,
at weight 53,952: 6 s, 1.9 GB), and `#print axioms` on its `_decided`
theorem shows `propext` and `Quot.sound`.

```
L=$(python3 decidability/docket2x3/noset/m2_sides.py | sed -n 1p)
R=$(python3 decidability/docket2x3/noset/m2_sides.py | sed -n 2p)
cargo run --release --example docket -- 1LB0RB---_2LA1LB1RA --left "$L" --right "$R" --minimize --quiet
```

What was tried to make it smaller, none of it better (run): the unmerged
sides (18 by 17, 20 levels, weight 266,616); a window of one to three cells
or a parity from the menu on either side of the merged sides (17 to 29
levels over more classes); larger solver budgets for each level (`--grow`,
`--all`, `--first`: the same levels, and within 1.5 million conflicts no
level of dimension 2 with entries up to 2 where the one of dimension 3
stands); larger shapes first
(more levels of dimension 3). The level of dimension 3 serves 31 transitions
between classes whose left state is a short suffix (`1`, `10`, `101`, `1010`
or none) and whose right half-tape is one of the cycle's: runs that follow
the cycle with the wrong cells where the eight should begin. Finer left
states did not shorten the rank, so the levels seem to belong to those
near-cyclers and not to the coarseness of the automaton; they were not
analysed by hand.

#### Both machines: what the search lacked

Neither set is deep. Each is a blank-side escape together with one cycler
whose orbit is 30 or 38 shapes, and the rank outside it is ordinary. What
the search has no candidate for is a set that pins one half-tape *exactly*
(up to six and nine cells before blanks) while reading a window of the other
(six and nine cells). A candidate of this kind is cheap to build from a
cycler once it is seen: run one period, and for each step take the cells the
rest of the period still visits on the side the cycler leaves behind, and
the whole half-tape on the side it grows into. `noset/m2_sides.py` does
this for one cycler and could be made a source of candidates in `decide`.

## A route for the open ones

Two things worked beyond the menu and point the same way. A machine's own
round count gave the labelling for `1LA---2LB_2LA2RB0RB`. And the count of
the first walk-and-sweep machine is a weighted automaton of the kind a level
is, with small natural entries, which the search does not find. That suggests
building the level instead of searching for it:

1. The number of rounds (or of steps) left is a function of the left
   half-tape, the class and the right half-tape. Sample it by running the
   machine; factor it through a basis of half-tapes as above. This is linear
   algebra, not search.
2. With the two side families of matrices fixed, the per-class matrices of a
   level satisfy linear inequalities, so they come from a linear program
   and scale to naturals. `../docket2x3/lprank.py` does this for additive
   levels.
3. What is not automatic is a basis in which every matrix is nonnegative.
   For the first machine, differences of the count along a prefix (`b`, `c`,
   `e` above) gave one.

The other route is the three-part certificate of `../certificates.md`: exempt
the sink class and prove the round map and the count in Lean. The round maps
above are the statements such a proof would need.
