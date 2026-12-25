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

### `1LB1LA---_2LA0RB1RB` in detail (open)

A: 0 → 1LB, 1 → 1LA, 2 halts. B: 0 → 2LA, 1 → 0RB, 2 → 1RB.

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

**Rounds are linear** (run): at most `2(n − 3)` over words in `{0,1}^n`
(`1^k 000`: two rounds a 1, one turn far and one near), `2(n − 1)` with 2s.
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
not additive; none was found. Otherwise
the machine needs a theorem of its own: the potential above, its 58-state
check by `decide`, the round map for a start in mid-round (right of the head
a cell holds one more than after the sweep, and a 0 there is where a later
walk starts: the lookahead reads `1` as 0, `2` as 1, and at a `0` shifts in
a new walk), and `Crossing.machineDecidedBy_on` with a bound linear in the
span. That proof was not written.

### Two more of the same family (2, round map found, open)

`1LA2LB0RA_1RA1LA---` and `1LA2LB0RA_1RA2LA---`. A: 0 → 1LA, 1 → 2LB,
2 → 0RA. B: 0 → 1RA, 2 halts, and on 1 the first writes 1 and the second 2,
both going on left in A. Slowest halts at spans 7 to 10: 149, 236, 343, 470
and 139, 184, 233, 290. 24 of 38 transitions are left at the default.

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
2. A 2 is never made, so every 2 is passed at most once and a tape without
a 2 never halts. Between two 2s the word right of the rightmost 2 is over
`{0,1}` and plays the same game as the machine above: the place of the turn
depends on the parities of the runs to its right, the string behind the
turn is rewritten token by token, and turns near the frontier alternate
with turns far from it.

Not done: no potential was computed. The program of `walkpot.py` needs one
change here, since a round drops a cell (the walks after it do not see it,
and whether the cell read in the first half of a pair is dropped is known
one cell later, so the automaton carries a cell of delay). The argument
against a level above does not depend on the machine: a potential whose
left weights follow the phases of the coming walks is not a level here
either.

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
seven-state run-parity automaton), do not contain them (run). These two need
the non-halting set worked out by hand before any rank.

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
