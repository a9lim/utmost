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
| open after that first pass | 11 |
| open now | 0 |

All eleven have been decided in the kernel since, each by a theorem filed in
the class table (`../data/2x3-proved-*.tsv`):

| machines | how | module under `lean/Decidability/M2N3/` |
|---|---|---|
| `1LA---2LB_1LA2RB0RB`, `1LB---2LB_1LA2RB0RB`, `1LA2LB---_2LA1RB0RB` | closed set and rank, the levels built from the round count | `Docket/Counter1.lean` to `Counter3.lean` |
| `---1LA1RB_2RB2LB1RA`, `1LB0RB---_2LA1LB1RA` | closed set and rank over side automata written by hand | `Docket/Pinned1.lean`, `Pinned2.lean` |
| `1LB1LA---_2LA0RB1RB` | rank with the round starts exempt; those settled by a potential that falls every round | `Quadratic1.lean` |
| `1LA2LB0RA_1RA1LA---`, `1LA2LB0RA_1RA2LA---` | rank with the round starts exempt; those settled by two inductions on the word | `Shift1.lean`, `Shift2.lean` |
| `---2LB1RB_1LB2RB0RA` | rank with the frontier visits exempt; those settled by a count that never rises | `ZigzagOne.lean` |
| `1LB0LB---_2LA1RB0RB`, `1LB---0LB_2LA2RB0RB` | their margins (`lean/Utmost/Margin.lean`, tested and decided through `lean/Utmost/Typed.lean`): beyond the input the tape only ever holds one of finitely many words | `Confined.lean` |

The sections below were written while the machines were open and are kept
as the record of what each does and of the routes that failed; where a
section says a machine is open or not delivered, the table above is what
holds now. The 11, by name:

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

## The eleven machines the first pass left open

For nine of the eleven the default closed set settles every start
configuration up to span 10 (run: `--growth 10`, no start unresolved; to span
13 for the three of "Zigzags" below), so what is missing is the rank alone.
For the last two the closed set itself is missing. None of them looks like
anything but a counter; the difficulty is in the certificate format, not in
deciding them.

### Walk-and-sweep counters (none open; round maps checked for five)

Five machines share one loop; the fourth of the table below has a
certificate (above), and the first three have one built from the count
(below). State B sweeps right over nonzero cells,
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
exists. One does for each of the three exponential counters, with the exact
count as a level, of dimension 5, 8 and 6: the next paragraphs build them.

**Building the level from the count: `1LA---2LB_1LA2RB0RB` (proved in Lean).**
The certificate is in `../data/2x3-certs-docket.txt`, made by
`../docket2x3/counters.py` with no search: the side automata and the side
matrices of each level are written out by hand, and the class matrices, which
are then all that is left, come from a linear program
(`../docket2x3/buildrank.py`: with the side matrices fixed, every condition of
`Rank.check` is a linear inequality between entries of class matrices). Sides
`2x5`, 35 unmarked classes, four levels of dimension 2, 2, 5, 3, largest entry
10, weight 4,515. The Rust checker accepts the line (run), and the module the
probe writes from it (`docket SPEC --line FILE --lean NAME`) passes the kernel
with axioms `propext` and `Quot.sound` (run, 0.6 s).

On the tape the letters are: left of the head, 0 for 0, 2 for 1, and 1 for a
wall; right of the head, where cells wait for the next sweep, 1 for 1 and 2
for 0, up to the first 0. The four levels, in order:

1. *Walls*: the number of cells holding 1 in the left half-tape. The machine
   never writes a 1 to the left of the head, so this never rises, and it
   falls when the walk steps onto a wall.
2. *Inner zeros*: the number of zeros in the right half-tape with a nonzero
   cell beyond. It never rises either, and falls when a sweep reaches one.
   The level also holds one bit, set while a walk runs beside a right
   half-tape that no walk could have left: the sweep that ends such a walk
   clears it.
3. *Rounds*: the exact number of rounds left before the walk reaches the
   nearest wall, wherever the head is.
4. *Inside a round*: twice the left moves the walk still has, plus the cells
   up to the first 0 on the right.

What made the third level hard to find is that `Rank.check` compares matrices
entry by entry, which asks for more than the values on tapes: if every
coordinate of the side vectors is positive on some tape, a level that equals
the count has to satisfy each step as an identity between matrices. So the
count must not be written in two ways. During a sweep the count is `1 + l(u) ·
T · y(v)`, with `l` the row vector of the count automaton over the left
half-tape and `y` its column vector over the waiting cells. During a walk it
is the count of the word as it stood before the walk, and the cells the walk
has passed, read as that word, give a second vector `x(v)`. Carrying both
`x` and `y` fails at the step where the walk turns, where the round's one
identity `N(P 11 S) = 1 + N(P 00 S̄ 1)` would have to hold between different
coordinates (the linear program finds no strict step at all). What works is
to notice that behind a walk the vector `y` is one of three shapes with a
single number `p` in each,

```
(p, 1 + p, 0, 1 + p)    (p, 0, 1 + p, 1 + p)    (p, 0, 1 + p, 2 + 2p)
```

for a right half-tape whose run of 1s at the head end has odd length, has even
length, or is empty (it starts with 2, or with a 0 that has something beyond
it). A 1 in front takes the first
shape to the second with `p ↦ 2p + 1` and the others to the first, a 2 takes
the first two to the third, and `p` is kept otherwise. The right automaton has
these three classes, the blank one, and a fifth for every other half-tape
(for instance one holding `22`); in the three the right vector is `(1, p)`
and in the fifth it is `(1, y)`. Over them the word before the walk has
`x = (0, 0, 1 + p, 2 + 2p)` or `(0, 0, 1 + p, 1 + p)`, so both vectors are
functions of `p` with coefficients in the naturals, and the round's identity
becomes one between polynomials: with `l(u) = (1, b, c, e)`, a walk in state
A on a 1 with a 1 to its left is worth `(1 + p)(1 + 2c + 2e)`, and so is the
sweep that follows. In the fifth class a walk has no value (zero) and the bit
of the second level pays for the step that ends it.

**`1LB---2LB_1LA2RB0RB` (proved in Lean).** The same construction, by
`counters.py`: sides `2x6`, 42 unmarked classes, levels of dimension 2, 2, 8,
3, weight 10,332; accepted by the Rust checker and by the kernel (run, 1.6 s,
axioms `propext` and `Quot.sound`). Two things had to be found.

*A count automaton with entries in the naturals.* The count has rank 5, and
the representation on a Hankel basis has negative and fractional entries.
`../docket2x3/conerep.py` looks for one in the naturals instead: it takes as
candidate coordinates the functions `z ↦ N(pz) − N(p′z)` that are nowhere
negative, for prefixes up to a length, drops any whose value at `0z` or `1z`
is not a combination of the others with coefficients that are not negative,
and repeats; what is left, pruned, is a cone closed under putting a letter in
front. For the first machine this returns the four coordinates found by hand
(run). For this one, with prefixes up to length 4, it returns eight (run;
checked against the count on all words up to length 11):

```
n = N(z)                    a3 = N(11z) − N(1z)        h6 = (N(1011z) − N(11z)) / 2
a1 = N(1z) − N(z)           h4 = (N(101z) − N(1z)) / 2 a7 = N(1110z) − N(110z)
a2 = N(10z) − N(z)          a5 = N(111z) − N(11z)

on 0:  (n, a1, a2, a3, h4, a5, h6, a7) ↦ (n,      a2, 2 a1, a1 + h4, a2, a7,   2 h4, 4 a1)
on 1:  (n, a1, a2, a3, h4, a5, h6, a7) ↦ (n + a1, a3, 2 h4, a5,      h6, 2 h6, a5,   2 h4 + a5)
```

from `(0, 0, 2, 1, 0, 2, 0, 4)`. Eight coordinates for a count of rank 5 is
redundant, and that does no harm on the left: what must not be redundant is
the vector the certificate carries on the right.

*The shapes behind a walk.* Here A and B alternate, so behind a walk every
second cell is a 1 written by B and the others are free. The count vectors
are constant until the walk first meets a 0 in state A, and after that depend
on one number `p`, which goes to `2p + 1` at each step of B and starts at 1.
That is four classes (A next or B next, before or after), with the blank one
and one for the rest.

**`1LA2LB---_2LA1RB0RB` (proved in Lean).** By `counters.py` again: sides
`13x7`, 511 unmarked classes, levels of dimension 2, 2, 6, 3 (strict on 510 of
1,274 transitions, then 247 of 764, 288 of 517, 229 of 229), largest entry
219, weight 82,782; accepted by the Rust checker and by the kernel (run, 14 s
and 3.4 GB, axioms `propext` and `Quot.sound`). On the tape: left of the head
0 for 0, 1 for 1 and 2 for a wall; among the waiting cells 1 for 1 and 2 for
0. The levels are the same four. Three things differ from the first two.

*The count automaton.* The count has rank 11. `conerep.py` finds nothing
with prefixes up to length 4, 5 or 6, and with length 7 returns seventeen
coordinates with entries up to 2 (run, 40 s to 2 minutes; checked against the
count on all words up to length 12; kept in `../docket2x3/M29-count.json`).
Twelve are plain, `N(pz)` for `p` among the empty word, `1`, `11`, `110`,
`111`, `1100`, `1110`, `11000`, `110000`, `110001`, `1100010`, `1100011`, and
five are differences:

```
N(1111z) − N(11z)    N(11101z) − N(1z)    N(11110z) − N(110z)
N(111010z) − N(z)    N(111100z) − N(1100z)
```

A letter in front takes each plain coordinate to exactly one plain coordinate
plus differences, and takes differences to differences.

*The left side carries the prefix as a state.* Used as it stands, the
automaton fails the check twice over. `Rank.check` wants the first coordinate
of a left vector to stay positive, and a 1 in front moves `N(z)` to `N(1z)`
and leaves nothing behind. Adding a constant coordinate in front does not
help: exactly one plain coordinate of a left vector is 1 and the rest are 0,
so the constant is their sum, the vector is written twice, and the linear
program finds no strict step (run, at dimension 18). So the twelve plain
coordinates become states of the left automaton, which follows the prefix `p`
(thirteen states with the one for no wall in sight), and the left vector is
`(1, the five differences)`: over `u` in class `p`, `N(uz) = N(pz) + l(u) ·
x(z)`. The count level then has dimension 6 and not 18, and the class matrix
of a class in state `p` is where `N(pz)` is written as a function of the
right vector.

*The shapes behind a walk.* The walk writes a `1` for a 0 met in state A, and
`2 2` for a 1 met in state A with a 0 to its left (which B meets); it turns
when B meets a 1. So
behind a walk the half-tape is a string of `1` and `2 2` ending at the cell
the sweep appended, and its two count vectors together (`y` and `x` of the
first machine, 34 numbers) span 8 dimensions with A next and 6 with B next:
no single `p`. `../docket2x3/walkcone.py` finds the coordinates instead. It
splits the half-tapes by a right automaton, and for each class takes the
smallest vector as a base and the cone of nonnegative vectors in the span of
the class's differences; when that cone has as many extreme rays as
dimensions, every vector of the class is the base plus a combination of the
rays with coefficients in the naturals, in one way only, and a cell in front
acts on the coefficients by a matrix over the naturals. Five classes are
enough (run; every cone simplicial on all half-tapes to depth 16, matrix
entries up to 3): with A next, after a `2 2` or at the start (three
coefficients), after an odd run of `1` (three), after an even run (two); with
B next, after a `1` (three) and otherwise (two). Finer splits (run lengths 1,
2, odd, even; the start apart) work too and cost weight: 141,912 with twelve
right classes against 82,782 with seven. One coarser split, B next as a
single class, is simplicial with six coefficients, which would raise the
dimension.

The right automaton has no class for a 0 with something beyond it: every
half-tape holding one is in the class of the rest, where the count level is
zero, and the second level pays, since each sweep fills the first zero it
meets.

**What the three have in common, as a method.** (1) Find the round map and
count rounds; (2) close a cone of prefix differences to get the count over
the naturals; (3) put on the left the count's row vector, moving any
coordinate that cannot stay positive into the left automaton; (4) on the
right, split the half-tapes a walk leaves until each class's vectors form a
simplicial cone, and use the coefficients as coordinates; (5) solve the
class matrices by linear program. Steps 2 and 4 are searches of seconds to
minutes; nothing else is searched.

### `1LB1LA---_2LA0RB1RB` in detail (proved in Lean)

A: 0 → 1LB, 1 → 1LA, 2 halts. B: 0 → 2LA, 1 → 0RB, 2 → 1RB.

**Decided** (2026-12-25), by a three-part certificate
(`../certificates.md`): `lean/Decidability/M2N3/Quadratic1.lean`, theorem
`decided : MachineDecidedBy machine decider`, on `propext` and `Quot.sound`
for the theorem and for the decider; the module builds in under two seconds.
Its line for the table is in `../data/2x3-proved-quadratic.tsv`. The parts:

- *The exempt set* is `B:.*[0]`: state B on a blank with blanks to its right
  and any word to its left, which is the start of a round.
- *The closed set and the rank* are what
  `utmost rank 1LB1LA---_2LA0RB1RB --exempt 'B:.*[0]' --splits 1` finds at
  once: sides `4x2`, 48 classes of which 16 are closed and 4 exempt, 68
  transitions, four levels of dimension 1, 2, 1, 2. The closed set holds
  every configuration with no 2 at or left of the head (a 2 is never written
  left of the head, and A halts on nothing else), so a walk that reaches the
  end of the left half-tape is in it. The rank only has to follow a run to
  the next start of a round: the rest of a walk, the sweep back, and the
  rounds that end on a 0 with unswept cells beyond it, each of which uses
  that 0 up. Starts in mid-round are the rank's and need no round map.
- *What is proved about the exempt set* (`exempt_settles`): from `B:L[0]` the
  machine halts or enters the closed set, by induction on the potential of
  `L` below. `walk_settles` follows one walk on the machine by induction on
  the word, with the table of the round as a function `cell`; `edge_ok` and
  `turn_ok` are the conditions of the programme on the 58 states, by
  `decide`; `drop` sums them along the word and `pot_round` says that a round
  whose walk turns lowers the potential by at least 1.

The decider runs: on all 729 round starts with a left word of six cells it
answers as the round map does (562 halt).

**A round.** B sweeps right taking one from every cell until a 0, writes 2
there and turns. The walk left starts in A: A on 1 goes on; A on 0 switches
to B; B on 0 writes 2 and switches back; B on a nonzero cell takes one from
it and turns (this is also the first step of the sweep); A on 2 halts. With
the sweep counted in, a walk does this to a cell, read from the right:

| phase, value | value after the round | phase out |
|---|---|---|
| A, 1 | 0 | A |
| A, 0 | 0 | B |
| B, 0 | 1 | A |
| B, 1 or 2 | one less | the walk ends here |
| A, 2 | | halt |

and the frontier cell (the 2) is 1 after the next sweep. So the walk turns
at the first nonzero cell from the right with an odd number of 0s to its
right, and halts at a 2 with an even number. `../docket2x3/rounds.py` holds
the map and checks it against the machine on all 9,840 words up to length 8.

**Streams.** Information only moves left. Each cell is a transducer on the
phases that reach it round after round: at 0 it turns A into B until a B
comes, which it turns into A, becoming 1; at 1 it lets an A through or
swallows a B (a turn here), and is 0 again. The stream into the last cell of
a word with a blank right is `(AAB)^ω`, a cell fed a rotation of it settles
after one period, and the settled tail of the tape is `(001)^m`. Per block
(cell from 0 back to 0), with `e = 2·#B − #A` of a piece of stream:
`e_out = −2·e_in + 7·(1 if a B was swallowed)`. Turns are swallowed Bs, and
those come from `BB`, which a cell makes out of `AA B`.

**Rounds are linear** (run, to length 9): at most `2(n − 3)` over words in
`{0,1}^n` from `n = 5` (`1^k 000`: two rounds a 1, one turn far and one
near; 1, 1, 2 at `n` = 2, 3, 4), and exactly `2(n − 1)` with 2s.
Turns near the frontier come in runs of no fixed length (5 at length 10, 7
at 11).

**A potential exists, exactly.** `../docket2x3/walkpot.py`. Give each cell
the phases in which the next `k` walks reach it (A, B, or D for a walk that
ends further right); this is an automaton read from the right, started at
`(A, A, B)`. The potential is the sum over cells, from the leftmost nonzero
one, of a weight of (lookahead, value). Before and after a round both sums
run along one path of the `(k+1)`-walk automaton, so "every round lowers it
by at least 1" is a shortest-path condition, a linear program with no
sampling. `k = 2`: no solution. `k = 3`: weights 0 to 4 over 58 states,
least drop 1 on all 35,222 rounds of words up to length 10 (run as a second
check). So a word of `n` cells has at most `4n` rounds: the machine is
decidable, by a proof on paper.

*The form the Lean proof uses* (`../docket2x3/quadpot.py`) differs in three
ways, each to keep the statement local. The sum runs over every cell of the
left half-tape as written out, not from the leftmost nonzero one: the weights
above give a cell of value 0 that no walk reaches the weight 2, so that sum
changes with the blanks written out, which does no harm (a round changes no
such cell) but the path of the automaton may now end at any state in which
walk 1 has turned, and the programme has to be solved again for that. A walk
that halts counts as one that turned and left the 2 alone, for walk 1 as
well, so no hypothesis about halting is carried. And `h` is in the naturals.
The integer programme has a solution over the same 58 states, weights 0 to 4
and `h` 0 to 5, least drop 1 on all 11,682 rounds of words up to length 9
(run). It has none over all 81 states of the automaton (run), so the Lean
proof carries the set of 58 as an invariant.

**Why that is not a level.** Take a stretch `u` of the left half-tape and a
run during which the head stays right of it. A level's value is
`l(u) · v`, with `v` the product of the matrices right of `u`. Each check
`W[src]·A ≥ A′·W[dst]` is entrywise and everything multiplied on is
nonnegative, so `v` falls or stays in every coordinate, at every step on
which the level must be weak. The lookahead of the cells of `u` changes
every round (a walk ends, the next three are other walks) while the head is
far away, and the potential then reads `l(u)` in another coordinate: `v`
moves from one basis vector to another. So no level has left cells weighted
by anything that changes while the head is away. This also disposes of the
parity labels of the menu for this machine: which parity class turns
depends on the total number of 0s, which changes every round.
Repairs tried, all failing for the same reason:

- the same potential with the walk in progress as a fourth index, and the
  difference between "walk ended, two known" and "three known" as slack
  coordinates (nonnegative by the function `h` of the program): the
  configuration before the turn must name the third walk inside the left
  recursion, which needs a fifth index, and so on;
- sums over the unknown walk: pushing a sum through a cell and summing after
  the push differ in multiplicity (a B that is swallowed and a walk that
  never comes give the same state), in the wrong direction;
- a binary value of the tape, which does fall every round when its places
  are fixed: the only places to fix them to are the frontier, which moves
  every round, and the start of the settled tail, which moves when a near
  turn breaks the tail. A linear program over those features
  (`../docket2x3/featrank.py`, a 2x7 closed set, 119 transitions) makes 33
  strict, all of them steps into a halting class.

**What is left.** A level's left weights can depend on the left context
only, with one fixed choice of coordinates. For additive weights of a
window that is settled at the level of rounds: a round is
`P x 0 T ↦ P (x−1) 0 T′ 1` for every `P`, so the old and new words are two
runs of the window automaton that part at the turn, and "every round
lowers the sum by 1" is again an exact linear program
(`../docket2x3/leftpot.py`). It has no solution for windows of 1 to 5
cells. So a rank, if there is one, has a first level that is weak on some
rounds and strict on others, over left labels that are not windows, or is
not additive; none was found. The theorem above takes the other way, and
needs less than was expected here: with the round starts exempted, a start
in mid-round is followed by the rank, so the proof by hand is about round
starts only, and it needs no bound on the rounds, only that the potential
falls.

### Two more of the same family (2, decided by a theorem)

`1LA2LB0RA_1RA1LA---` and `1LA2LB0RA_1RA2LA---`. A: 0 → 1LA, 1 → 2LB,
2 → 0RA. B: 0 → 1RA, 2 halts, and on 1 the first writes 1 and the second 2,
both going on left in A. Slowest halts at spans 7 to 10: 149, 236, 343, 470
and 139, 184, 233, 290. 24 of 38 transitions are left at the default.

Both are decided in Lean, on `propext` and `Quot.sound` only, theorem and
decider: `Decidability.M2N3.Shift1.decided` and
`Decidability.M2N3.Shift2.decided` (`lean/Decidability/M2N3/Shift1.lean`,
`Shift2.lean`; `cd lean && lake build Decidability.M2N3.Shift1
Decidability.M2N3.Shift2`, under a second each). Their lines for the table
are in `../data/2x3-proved-shift.tsv`, which
`utmost rank 2 3 --proved ../data/2x3-proved-shift.tsv` reads beside the
other `--proved` file; the emitter files both machines in
`Table/Proved.lean` (codes 2149914 and 2149966), and the two lines it writes
for them there pass the kernel.

**A round** starts as `w [A0] 1`, the head on a 0 with the frontier 1 on
its right. Walking left, A turns a 0 into 1; on a 1 it writes 2 and B looks
at the next cell: a 1 is kept (written 2 by the second machine) and the walk
goes on, a 0 becomes 1 and the walk ends, a 2 halts. A on a 2 erases it and
the walk ends. The run back right always has a 0 behind the head: it erases
a 2, and at a 1 it writes the 1 one cell back (three steps), so what the
walk left moves one cell left with every 2 erased; at the frontier it
writes 1 and turns. On words:

    p 01 s  ↦  p 1 s′ 11        p 2 s  ↦  p s′ 11        p 21 s  halts

with `s` a string of `0` and `11`, and `s′` made from it by `0 ↦ 1` and
`11 ↦ 10` (first machine) or `11 ↦ 00` (second). The word grows by one
cell. Checked against both machines on all 9,840 words up to length 8
(`../docket2x3/rounds.py`).

So a walk ends at the left end of the rightmost run of 1s of odd length
(dropping the 0 before it), or at the rightmost 2 if every run right of it
is even (dropping the 2), and halts when an odd run stands directly after a
2. A round never leaves a 2 that was not there, so a configuration of A with
no 2 left of the head never halts; that is the part of the default closed
set the proof uses (state 0 of its left automaton is "no 2 so far").

**What a round does not do.** It does not use up a cell of `p` every time. A
round that turns inside the part the earlier rounds rewrote leaves `p` as it
was, and such rounds come in runs that grow with the word: on random words
of 15, 30, 60 and 120 cells behind a 2, the first machine makes up to 12,
33, 61 and 85 rounds in a row right of its leftmost turn so far, the second
8, 16, 18 and 18 (`../docket2x3/shift.py`). And the rounds need not end:
from `2000` the first machine goes `11111`, `1101011`, `11111011`,
`1101011011`, … for ever, taking one blank of the left half-tape every
second round and never running off to the left; the second does the like
from `20`, a blank a round. Those runs have no 2 left, so they are in the
closed set. What is true, and what the
proof shows, is that behind a 2 the rounds end: some walk reaches the 2.
By experiment that takes at most `2n − 6` rounds for the first machine
(`n ≥ 5`) and `n` for the second (`n ≥ 1`), over all words of `n` cells of
0s and 1s behind one 2, `n ≤ 11` (`shift.py`).

**Why the rounds end behind a 2.** Read a walk cell by cell. It comes to a
cell in A (at the end of a `0` or of a pair) or in B (after the first 1 of a
pair), and a cell does one of four things:

| arrives in | cell | cell after the round | the walk |
|---|---|---|---|
| A | 0 | 1 | goes on in A |
| A | 1 | 0 | goes on in B |
| B | 1 | 1 (second machine: 0) | goes on in A |
| B | 0 | 1 | ends; the cell on its right is dropped |

(A 2 erases itself for a walk in A and halts one in B. In the last row the
round map drops the 0 and keeps the 1 on its right; the tape is the same.)
Two things follow.

- *The tail lets every walk through.* The cells the rounds add at the right
  are, in tape order, `(110)^c 11`, then `10 (110)^c 11`, then
  `0 (110)^(c+1) 11`, then `(110)^(c+2) 11`, and so on round the cycle, for
  the first machine; a walk passes the second form in B and the others in A,
  and if the walk in B ends on the cell just beyond, the form after it is
  `(110)^(c+1) 11` at once. For the second machine the forms are
  `(1100)^c 11` and `00 (1100)^c 11`, both passed in A. So every walk
  reaches the word the rounds started from. (`shift.py` checks the forms on
  the machines, 81 rounds.)
- *A cell of the word stops at most every other walk that reaches it.* It
  stops a walk only in the last row, and then it holds 1, so the next walk
  to reach it goes on.

So if every walk gets through the `k` cells nearest the tail after finitely
many rounds, the same holds for `k + 1`: wait for a walk to get through the
`k`; if the next cell stops it, wait for the walk after, which it lets
through. The first walk to reach the 2 halts there or erases it. The bound
this gives is `2^n` rounds for `n` cells, against the linear count above,
but it is an induction on the word with no potential in it, and it is the
whole proof: `passes` in the Lean is this induction, `settles_frame` the induction
on the cells left of the nearest 2.

**The certificate** is the three-part one of `../certificates.md`:

    cargo run --release -- rank '1LA2LB0RA_1RA1LA---' --exempt 'A:.*[0]1' --splits 1 --lean machine

exempts the round starts with any left half-tape and a blank tape beyond
the frontier 1, and finds a rank at once: 4 by 3 side states, 72 classes, 99
transitions, 11 levels (101 and 10 for the second machine), free ones in
turn with solved ones of dimension 2 and entries 0 and 1. The rank covers what the hand
proof would have had to take case by case: a configuration in the middle of
a walk or of a run back, one with anything right of the frontier (the run
back uses that up to its first 0), one in state B. `exempt_settles` is the
hypothesis the certificate asks for: every round start halts or enters the
closed set.

Not looked for: a potential that falls by one a round, which would give the
linear bound. The argument against a level above does not depend on the
machine, and the default search finds no rank without the exempt set, so a
two-part certificate is not expected.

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

## The three zigzags, machine by machine

Notes from a second pass over the three machines of "Zigzags of linear
time", written as the work went. Scripts are in `../docket2x3/zigzag/`.

### `---2LB1RB_1LB2RB0RA`

**As a rewriting system (hand; `zigzag/m1turns.py` runs it).** Every start
is in state B after at most one step, and B returns to B after one or three
steps. Write `u > z v` for B on the cell `z` with `u` to its left and `v` to
its right, and `u < v` for B on the last cell of `u` with a 1 to its right
and then `v` (so `u y < v` is the same configuration as `u > y 1 v`). Then

```
0 <  ->  < 1        > 1    ->  2 >
2 <  ->  < 2        > 0    ->  <
1 <  ->  2 2 >      > 2 1  ->  < 2
                    > 2 2  ->  0 1 >
                    > 2 0  ->  halt
```

Going left the pointer turns 0s into 1s and carries 2s along unchanged,
until it meets a 1, which it turns (with the 1 it carries) into `2 2` and
turns round. Going right it turns 1s into 2s and pairs of 2s into `0 1`,
and turns back on a 0 (which it removes) or on a single 2 before a 1 (it
removes the 1); a single 2 before a 0 is the halt. It runs left for ever
exactly when no 1 is left to its left, which is the closed set.

**Frames (hand; `zigzag/m1frames.py`).** A 1 on the left is where the next
leftward run ends, and nothing left of it is read or written before that.
So the left half-tape is a stack of *frames* `1 a` with `a` over {0, 2}, and
the run inside the top frame, with `a` left of the pointer and `w` right of
it, is a recursion: writing `E(a, w)` for the right word when the pointer
comes back to the frame's 1, and `a'` for `a` with each 0 made 1,

```
E(a, e)     = a'           (uses up one blank of the right half-tape)
E(a, 0 w)   = a' w         E(a, 2 1 w) = a' 2 w        E(a, 2 0 w) = halt
E(a, 1 w)   = E(a 2, w)    E(a, 2 2 w) = E(a 0 2 2, E(e, w))
```

The last rule is the machine's whole difficulty: a pair of 2s opens a frame
of its own, the rest of the word is run inside it, and what comes back is
run again by the frame outside. The word that comes back can be longer than
the word that went in (`E(e, 2222) = 1222122`), because every time a right
word is used up the machine takes one more blank from the right.

**Why no short potential exists (hand).** A pair `2 2` right of the pointer
becomes a frame `0 1` when the pointer passes it going right, and a frame
becomes a pair again, one cell further right, when the pointer comes back
to it; passed going left a pair stays a pair. Read a frame as the bit 1 and
a pair as the bit 0: a leftward run clears the lowest set bit and the
rightward run that follows sets every bit below it. That is a binary
counter counting down, and it is fed by the blanks of the right half-tape,
one a turn, so nothing is used up. From `1^n <` the turns at a 1 number 1, 3
and 6 for `n` = 1, 2, 3, as the counter says (less one), and for every `n ≥
4` the machine halts after 80 steps. What stops the counter is the litter
it leaves: each pair that moves leaves a 0, which comes back as a 1 and then
as a single 2, and a single 2 at the right end of the word is the halt.
So the machine is fast because it halts, not because anything runs out, and
a rank has to know that those configurations halt. Two things follow, both
checked by hand as systems of inequalities:

- no weight per cell, different on the two sides of the head, falls at
  every step (the rules `2 <`, `2 <`, `0 <`, `> 2 2`, `1 <`, `> 2 1` use up
  nothing between them), and linear programming over windows of up to three
  cells a side, with or without the parity of each run of 2s or of the
  count of 2s, agrees (run: `../docket2x3/lprank.py`, stuck after one
  level every time);
- no "number written in a mixed radix" does either (a value built by
  folding `x -> mu(c) x + g(c)` over the cells): the same six rules force
  every multiplier to be conserved, and the blank the machine takes from the
  right has multiplier 1, which forces them all to 1. The search agrees:
  over the default closed set no level of dimension 2 with entries up to 16
  exists for the 12 transitions left (run).

**What is invariant (hand).** Going right the pointer never changes the
parity of the number of 2s to its right: it removes them two at a time.
So with an odd number of 2s between the pointer and the blanks it cannot
use the word up; it turns on a 1 or a 0 inside the word, or halts.

**How the time grows (run: `zigzag/cross.c`, every start to span 14).**
Slowest settling 82, 142, 144, 160, 177, 181, 190, 204, 229, 249, 271 steps
for spans 4 to 14, and the most crossings of one boundary 15, 17, 17, 17,
18, 19, 19, 24, 25, 25, 26. So the crossing count is not bounded by a small
constant, if it is bounded at all. The settling time is not a rational
series: the Hankel matrix of the time over half-tapes of length up to 4, 5,
6 has rank 23, 43, 71 for B on a blank (run: `zigzag/hank.py`).

#### The frontier, and a count that falls there

A *frontier configuration* is B on a blank with a blank right half-tape
(`X >` with nothing after the pointer). The machine takes one blank there and
turns. Two facts split the problem in two.

**Between frontier visits a rank exists.** With the frontier configurations
exempted, `utmost rank '---2LB1RB_1LB2RB0RA' --exempt 'B:.*[0]'` finds a rank
of 8 levels, dimensions `[1,2,1,2,1,2,2,2]`, over 3x2 side automata (36
classes) in 0.01 s. So every run halts, enters the closed set, or reaches the
frontier; the binary counter of the earlier section only ever gets its fuel
at the frontier. The same exemption does not help the other two zigzags (144
and 131 class transitions left).

**The frontier is visited a bounded number of times.** Let `nxt(X)` be the
left word at the next frontier visit after `X >` (`m1frontier.py`). Over all
`X` of length at most 12 the longest chain `X, nxt(X), nxt²(X), …` has 10
members (`100001011`, and `1 0^k 1011` for every `k` tried). The words become
rigid as the chain goes on: of the 2187 possible last-seven-cell tails, 293
occur after one visit, 50 after two, 21, 11, 8, 7, 4, 2 and then 1
(`…010222022`, which halts). From the sixth visit on the excursion between
two visits stays within 7 cells of the frontier; before that it can reach
the far end of the tape, but what it digs up there is arbitrary and what it
brings back is not.

The last seven cells of `X` bound the number of visits still to come: the
graph on 7-cell tails with an edge `tail(X) → tail(nxt(X))` has no cycle, and
its longest path has 12 vertices. For 6-cell tails it has cycles.

**This is a finite-state fact, checked on classes.** `frontier.c` takes the
classes of configurations given by the last `J` cells of the left half-tape
and, on the right, the whole half-tape when it is a word over `{1,2}` of
length at most `JR` and otherwise its `JR` far cells and its nearest cell
(the machine writes only 1 and 2 when moving left, so nothing else occurs
after a frontier visit). It computes `g(class)`, the largest number of
frontier classes on any path of class transitions. For `J = 7, JR = 7` this
is finite, at most 12, for every class (13.4 million classes at `JR = 8`,
under a second); for `J = 6` or `JR = 6` a frontier class lies on a cycle.
So `g` is a function of the class that never rises along a step and falls at
every step from a frontier configuration, and together with the rank above
it shows that every run halts or enters the closed set.

The smallest side automata on which this `g` is still a function of the
class have 235 left and 180 right states (254,000 classes). That is too
large for a rank certificate of the usual kind, which would carry the 8
levels over all of them. Two things are left to do: make the automata
smaller (any coarser pair on which the class graph still has no cycle
through a frontier class will do, and `g` is only the least such function),
and check `g` in Lean on its own, apart from the rank, which needs a checker
for "never rises, falls at the exempt classes" next to `Rank.check`.

#### Delivered: `lean/Decidability/M2N3/ZigzagOne.lean`

Both things are done, and the machine is decided by a theorem of its own.

`shrink.c` merges states of the 235 x 180 automata two at a time, closing
under the transition tables, and keeps a merge when the class graph still has
no cycle through a frontier class. It stops at 60 left and 55 right states
(19,800 classes, `g` at most 13) after 8 seconds; no further single merge
survives. `emit_descent.py` checks the result again, transition by
transition, and prints it as Lean.

`lean/Utmost/Descent.lean` is the checker, next to `Exempt.lean`. Given side
automata `B` with some classes marked and a function `g` of the classes,
`Descent.check` tests that `g` does not rise along any class transition and
falls along every one from a marked class. `Descent.reaches_of_descent` is
the consequence: if every run reaches a stopping set or a marked class, every
run reaches the stopping set (induction on `g`). `reaches_of_rank_descent`
joins that to a rank with exempt classes, and `Descent.bridge_spec` connects
the automata of the closed set to those of `B` from a finite check, when
both are in state 0 exactly on blank half-tapes. Nothing in it is particular
to this machine: it replaces the hand proof that `Exempt.lean` asks for,
whenever the exempt configurations recur a bounded number of times and a
finite-state count shows it.

`Decidability.M2N3.ZigzagOne.decided : MachineDecidedBy M decider`, with
`decider` the usual simulation until the machine halts or enters the closed
set. The module holds the closed set (3x2), the exempt marking, the 8-level
rank, the 60x55 automata and the count, all checked by `decide +kernel`; it
builds in 12 seconds. Axioms of the theorem and of the decider: `propext`,
`Quot.sound`. The line for the table is in
`decidability/data/2x3-proved-zigzag.tsv`.

To make the module again, from `decidability/docket2x3/zigzag/` (about ten
seconds; the three packed numbers come out the same):

    cc -O2 -o frontier frontier.c && cc -O2 -o shrink shrink.c
    ./frontier 7 7 L.txt R.txt
    ./shrink L.txt R.txt Ls.txt Rs.txt 300
    python3 emit_descent.py Ls.txt Rs.txt
    utmost rank '---2LB1RB_1LB2RB0RA' --exempt 'B:.*[0]' --lean ZigzagOne

A rank certificate of the usual kind over the same automata would also
exist (the count as a first level, then the 8 levels lifted, then a level
that is 0 on the frontier classes), at about 1.6 million units of weight;
`docket` with the two automata as `--lprod`/`--rprod` gets to 990 of 50,160
transitions in 17 levels and stops there.

### `1LB0LB---_2LA1RB0RB` and `1LB---0LB_2LA2RB0RB`

Not delivered by the routes of this section; both are decided by the margin
family, whose test the kernel evaluates on each
(`lean/Decidability/M2N3/Confined.lean`). That family is the confinement
route named at the end of this section, proved in general: a halting run
stays within a fixed distance of its input. What follows is what each does,
what was measured, and where the other routes stop.

**What they do.** Both sweep right in B and walk left alternating A and B.
The sweep stops at the first 0, writes a 2 there and turns: call B on a 0 a
*turn*, and write `u ^ v` for the tape at a turn. The walk then reads cells
in pairs, `x` under A and `y` under B, going left; `y = 0` becomes 2 and the
walk goes on, any other `y` ends it and the sweep starts back from the cell
of `x`.

In `1LB0LB---_2LA1RB0RB` A flips `x` (0 and 1; on a 2 it halts), the walk's
last `y` keeps a 1 and turns a 2 into 0, and the sweep keeps 1s and erases
2s. From one turn to the next, with `y` not 0 and `ȳ` its new value:

    u y 1 ^ v          →  u ȳ ^ 2 v                  the turn moves one cell left
    u y 0 ^ v1 0 v2    →  u ȳ 1 0 σ(v1) ^ v2         v1 over {1,2}, σ erases its 2s

and when the walk passes pairs `x_k 0 x_{k-1} 0 … 0 x_0` first, it flips all
the `x_i` and the sweep comes back to the leftmost of them that was a 1,
leaving `(1 0)…` on its left and `2 x̄ 2 x̄ … 2` on its right; if none was a 1
it runs on through `v` as in the second rule. Every 2 left of the turn is a
cell the head has never been on, because the sweep erases every 2 it passes
and the walk's 2s end up right of the next turn or erased. So the machine
halts exactly when a walk meets one of the original 2s under A.

In `1LB---0LB_2LA2RB0RB` the sweep ages what it passes, 1 to 2 and 2 to 0;
A turns 0 into 1 and 2 into 0 and halts on a 1; the walk's last `y` goes 1
to 2 or 2 to 0. The two rules become `u y 2 ^ v → u ŷ ^ 2 v` and
`u y 0 ^ v1 0 v2 → u ŷ 2 0 τ(v1) ^ v2`.

**Measured** (`tmp` probes of this session, all starts of a span, both
states and every head position; `turns.py` prints a run at its turns).

- A halting run is confined to the cells it started on and two more on the
  right. On the left, a head on a blank with only blanks further left never
  comes back (A and B write `…2121` forever). On the right, a halting run
  takes at most 2 blanks, for both machines and every start up to span 11;
  every run that takes a third goes on taking one about every five steps
  (at span 9, each of the 30,800 and 41,032 such runs has more than 780
  within 4,000 steps): a march to the right, in a loop.
- Within that window the number of turns grows with the span (12, 18, 27, 31
  at spans 7, 9, 11, 12 for the first machine, 10, 18, 24, 28 for the
  second), and so does every kind of turn sorted by the two cells next to
  it, except the turns that halt at once. The slowest halting runs take 117
  and 136 steps at spans 12 and 13 for the first machine, 109 and 143 for
  the second. The family `A: 2221022 1^n [1] 0001` of the first takes
  `117 + 19 n` steps, so time is linear along it.

**Where the routes stop.**

- *A rank.* With every turn exempted a rank of two levels exists at once
  (`utmost rank … --exempt 'B:.*[0].*'`), so all the difficulty is in a
  quantity that falls from one turn to the next under the rules above. With
  only the turns at the right end exempted, which is what settled
  `---2LB1RB_1LB2RB0RA`, no rank is found: 144 and 131 class transitions are
  left over the default closed sets (`utmost rank --exempt 'B:.*[0]'`), and
  windows of up to two cells on each side or three and one leave more
  (`docket --exempt`, added for this, at 150,000 conflicts). The right end is visited at most twice, so exempting
  it removes almost nothing; the count of `Utmost/Descent.lean` needs events
  that recur a bounded number of times, and here no kind of turn other than
  those does.
- *A bound on crossings.* The most crossings of one boundary grow with the
  span (15, 17, 17, 19, 21 at spans 9 to 13 for the first machine), so the
  tests of `Window.lean` for a constant bound do not apply.
- *Confinement.* The two facts of the first bullet above would decide both
  machines without any potential: a run that stays in a window of `w` cells
  and has not halted after `2 · w · 3^w` steps has repeated a configuration
  and never halts. The first fact is a closed set; the second is a count of
  the kind `frontier.c` computes (at most 2, outside a closed set that holds
  the march to the right). What is missing in Lean is the step from "the
  head stays in the window" to "the run is periodic or short", a pigeonhole
  over configurations with positions; `Crossing.lean` has the pieces for
  crossing sequences, not for this. This is the route I would take next. It
  gives a decider that is exponential in the tape, as `FirstVisit.lean` does.

Nothing here suggests a hard halting problem: both machines are
space-bounded on halting runs by the two measured facts, and those are
finite-state statements of the kind already checked for the first zigzag.
What is not understood is the quantity that makes the time linear.
