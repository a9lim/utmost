# Machines that don't shuttle

Started 2026-12-28. Lane: architectures in which the head does not carry one
command per round trip from a program region to a queue: in-place sweeps
(CA-like on a finite growing support), iterated transducers, a driven
automaton that makes its own background, copy-from-distance, two letter
classes (`paradigms/README.md` §6 items 4 and 6). The question is whether
any of them has a control cost that fits `(4, 4)`, `(12, 2)`, `(2, 12)`,
`(7, 3)` or `(3, 7)`, and if not, why not.

Scripts: [`scripts/noshuttle/`](scripts/noshuttle/).
Marks: **[ran]**, **[hand]**, **[read]** (from a source opened here),
**[open]**, **[dead]** (with the point where it broke).

## Summary (end of lane)

No cell moves. What the lane found:

1. **The non-shuttle architectures collapse into two kinds.** In-place
   sweeps that change the word's length are queue machines doing a bounded
   number of steps per round (§3b), and those shuttle because the head is
   at once the cheapest writer at the back of the queue (§3a) and the
   cheapest courier (§3c). Length-preserving sweeps are cellular automata,
   which have no head and so need both a program stream at the front and a
   writer stream at the back, one from each side (§2). `PQ54` is already
   an in-place sweep (prefix XOR out, difference back, over the whole
   word); its one internal turn is the delete, which is the cheapest
   delete (§3).
2. **The CA route, measured on the machine side.** If Rule 110 makes its
   own backgrounds, the machine is `R110F`, 12 instructions at `(4, 3)`
   (11 read), exact on finite configurations (§7). If the machine feeds the
   program side with a register, it is `R110S`, 23 instructions at
   `(6, 5)`, exact against Rule 110 with a driven boundary (§7); with the
   ossifier side fed too and the tape's leftward drift, about 35 (§2, §6).
   So the CA route reaches an open cell only through a theorem that Rule
   110 (or some small CA) is universal on finite configurations, which is
   open.
3. **Rule 110 makes some background for free.** Its left edge on zeros is
   a triangular autonomous system that settles to period 32 or 64 (§1);
   against ether it is a gun of `A`-family gliders, about one every 32
   steps (§7). Ossifiers are made of `A`s, so a thinning-and-grouping
   gadget would make Cook's left side from nothing. Not looked for.
4. **The rest of the brief's list.** Iterated transducers: nothing known
   at this size scale; length-preserving sweeps are LBAs, and growth is
   bounded per round (§0 log, §3b). Clockwise machines are the queue made
   explicit; the conveyor that would avoid the carry costs 16 entries
   before any work (§4). Semi-weak machines plus a lazy background: every
   known one repeats the program, and laziness is cheap only for a
   background that encodes nothing (§5). Copy-from-distance is a tag
   system by another name (the queue length is the distance).

Open: the thinning gadget (§7), Rule 110 on finite configurations, and
Watanabe's `(7, 3)` background (§5).

## Log (appended as work proceeds)

- Read AGENTS.md, `README.md` (universality), `paradigms/README.md`,
  `register-transfer.md`, `collatz-route.md`, `5x4-architectures.md` §1–2,
  `design.md` §3.8–4, `echo2.md` §6.
- Observation before anything else **[hand]**: `PQ54` already turns only at
  the two blanks except for the delete (`Z` turns on the queue's first
  cell). So "shuttle" here is not "the head turns in the middle" but "the
  program sits in a region of its own and one command crosses to the queue
  per round". A non-shuttle machine is one where program and data meet
  locally, many times per pass, as in a cellular automaton.
- Neary & Woods, *Small weakly universal Turing machines* (FCT 2009,
  arXiv:0707.4489) **[read]**: `U2,4`, `U3,3`, `U6,2` simulate Rule 110 in
  8, 9 and 12 entries. Each traversal right-to-left then left-to-right is
  one CA step; the right-to-left pass remembers only the cell to the right,
  because `F(a, b, c)` ignores `a` except when `b = c = 1`; on `1 1` it
  guesses `F = 0` and comes back to fix the cell if the guess was wrong.
  The left word repeated forever encodes the ossifiers, the right word the
  appendants and leaders, both **independent of the input** (one fixed
  universal cyclic tag system). The region grows by one copy of the blank
  word per traversal, and copy `k` outward is written `k` steps ahead in
  time, so it is correct when it is reached. The machines do not halt.
- Cook, *Universality in elementary cellular automata* (Complex Systems 15,
  2004) **[read, §2–4]**: the tape is stationary `C2` gliders, front on the
  right. Leaders and table data come from the right, periodically; an `N`
  makes a rejector that wipes the appendant, a `Y` an acceptor that turns it
  into moving data (`E`-bar gliders) which cross the whole tape leftward and
  are turned into new tape data by ossifiers (groups of four `A4`) coming
  from the left, also periodically, with a fixed gap `A4 (6k+5) A4`, `k`
  large enough for the tag system's longest silence. So the tape is
  appended on the left and consumed on the right: it drifts left for ever.
- Literature scan through Gemini (job `gm-20261228-165728-fbca`; marks are
  Gemini's: "primary read" means it opened the page, I did not re-check
  except the two papers above):
  - *Iterated transducers.* Length-preserving deterministic sweeps are
    linear-bounded automata (Kutrib, Malcher, Mereghetti, Palano, IUFSTs,
    arXiv:2205.15631; a two-way-sweep variant, TCS 2023), so they compute
    only with growth at the ends, which is a sweeping TM. Sutner (Morita
    Festschrift 2018): invertible binary transducers "are length-preserving
    and thus do not admit universal computation"; his orbit problems are the
    decidable, algebraic ones. Iterated *nondeterministic* gsm mappings with
    4 states give RE (Manca 2001), with 3 non-recursive languages (Bordihn,
    Fernau, Holzer, Manca, Martín-Vide, TCS 2006); these count states with
    the alphabet free, so they say nothing about state times symbol. No
    small universal *deterministic* iterated transducer is known.
  - *Sweeping TMs.* No standard-model literature. Cook's weakly universal
    `(4, 3)` and `(3, 4)` (Cook 2009, *A concrete view of Rule 110
    computation*, arXiv:0906.3248, Fig. 4) turn only at the boundary
    markers of the background: pure sweepers. Neary–Woods's three back up
    one cell on `0 1 1`.
  - *Rule 110 on finite configurations over zeros:* not known. Cook 2009
    compiles both sides explicitly: the left is the block row
    `A^v B A^13 B A^11 B A^12 B` repeated, with
    `v = 76·#Y + 80·#N + 60·#nonempty + 43·#empty` appendants, the right is
    a string of blocks `H I J K L` compiled from the appendant list. Both
    depend on the cyclic tag system unless one universal system is fixed.
  - *Small CAs on a quiescent background* (finite configurations): radius 1
    with 9 states (Lindgren & Nordahl 1990, stated without the table), 13
    states explicit, 14 (Albert & Čulík); radius 1/2 with 40 (Smith 1971).
    Their famous 7-state and 4-state rules use a periodic background, and
    Ollinger–Richard's 4-state intrinsically universal CA does too.
  - *Since 2024:* no standard UTM below the antichain found anywhere;
    Yokoyama (arXiv:2611.00153, Nov 2026) Lean-checked small universal
    *reversible* TMs (the sibling reversible lane's ground); Noronha
    (arXiv:2610.09879) Rule 110 from three ECA rules alternating in space.

## 1. Rule 110's left edge makes its own background, the wrong one [ran]

`scripts/noshuttle/edge110.py`, `edge110b.py` (seconds). On an all-zero
left background the leftmost 1 moves left every step (`F(0,0,1) = 1`) and
the cell at offset `o` from it at `t+1` depends on offsets `o-2, o-1, o` at
`t`, so the edge is a triangular autonomous system: offset 1 is always 1,
offset 2 alternates, offset 3 is the running XOR of offset 2, and from
offset 4 on it is driven by the maps `id`, `set 1`, `not` that `F(a, b, ·)`
gives for `(a, b) = (0,0), (0,1), (1,1)`. A period can double at an offset
only where `(0, 1)` never occurs in the driving pair.

- 40 random seeds of 30 cells, 2,500 steps: the window of the first 120
  offsets has temporal period 32 (20 seeds) or 64 (20 seeds) in the edge's
  frame. Single cell: period 32 at every depth from 48 to 512 after 20,000
  steps; a random seed: 64 from depth 48 to 512.
- Ether would have period 14 in that frame (rows repeat after 7 steps, the
  frame moves 7 cells, the ether's spatial period is 14), so the edge's
  self-made background is not ether, and nothing in it is an ossifier
  stream. The right edge is the opposite: the rightmost 1 never moves
  (`F(·,1,0) = 1`, `F(1,0,0) = 0`), so a zero background on the right makes
  nothing at all.

So the one place where Rule 110 grows its own background for free grows a
fixed period-32/64 pattern, not the stream Cook's left side needs. An edge
seed that emits ossifiers would have to hold the period `v` of the left
side in an autonomous structure that only ever sees what is behind it.
**[dead]** as a free left side.

(2026-12-28, mid-lane: jobe on hold at a9's request; everything here runs in
seconds on the Mac.)

## 2. What Cook's background is, and what making it costs [read + hand]

**The two sides are the two ends of the queue.** A cyclic tag tape is a
queue: something must bring the program to the front and something must
write at the back. In Cook's construction the tables (leaders and
components) are the program arriving at the front, and the ossifiers are
the writers at the back: an `E`-bar of moving data only becomes tape data
where an `A4` group meets it. A shuttle machine has one agent for both
jobs, the head: it carries the command from the register to the queue and
it writes the appendant at the far end itself. A cellular automaton has no
head, so it needs both as streams from outside, one from each side, and
ossifiers cannot come from the program's side because they would have to
cross the tape, which Cook arranges never happens (an `A4` that meets tape
data wrecks it).

**Weak machines get both streams for nothing.** Neary–Woods's copies of the
blank word are written `k` steps ahead, so the `k`-th one is correct when
the growing region reaches it; Cook's `(4, 3)` and `(3, 4)` do the same.
This is the whole of the difference between `U2,4` (8 entries) and a
standard machine.

**A supply at a boundary, counted.** For a radius-1 rule, keeping a region
`[a(t), b(t)]` exact from one step to the next needs, at time `t`, the
values of the cells `b(t)+1 .. b(t+1)+1` (and the mirror on the left): one
value per step to hold a boundary still, two to advance it one cell per
step, none only when it recedes at speed 1. Values supplied wrong are not
forgiven: a wrong cell at the edge starts a disturbance that the rule
carries inward (Cook §3: no glider in ether is faster than `A` rightward
or the `B` forms leftward, and those still arrive), so the error reaches
the tape.

- The right boundary can stand still (the tape drifts away from it), so the
  program side needs one value per step: the background's column above a
  fixed cell, a periodic bit sequence. A register is a generator of exactly
  that: `PQ54`'s integrate-then-differentiate round gives any sequence of
  period `N + 1` and even weight (`5x4-architectures.md` §1). But the value
  has to arrive *at the boundary* every step, so the register sits beyond
  the boundary and its dropped bit is carried back to it: integrate out,
  turn, carry back, deliver. That is the full shuttle register of
  `8x3.md` §7 (6 entries for the sweep and turn, 4 for the carry back),
  about ten entries. A register that pops at its inner end and appends at
  its outer end needs no carry, but it walks outward one cell per round,
  and the region can only follow it by advancing one cell per step, which
  needs two values per step.
- The left boundary cannot stand still. Tape data is appended at the left
  and consumed at the right, so the tape drifts left without bound and the
  region has to advance after it: more than one value per step on average.
  A register that drops two cells per round needs two bits carried (two
  parities, or a parity and the dropped cell, since for period `N + 1` the
  second cell appended is a copy of the first one popped): four carrying
  states, or a pair alphabet.
- The one free supply, the zero background into which Rule 110's left edge
  grows at speed 1, makes the wrong pattern (§1).

**The count.** Core 8 (`U2,4`) to 12 (`U6,2`, Cook's `(4, 3)`); program
side about 10; ossifier side about twice that; a halt word (Cook's special
glider, read as a fixed word); the blank. About 35 entries: no open cell,
and not the antichain's cells either. Even the optimistic count, both
sides at one register's price and no drift, is `U3,3`'s 9 plus 2 × 6 on
two symbols each plus the blank, `(3, 8)` with no halt. **[hand]**

The trade, in one line: Rule 110 swaps the queue machinery of a shuttle
machine (about 14 entries in `PQ54`) for a CA core (8–12) and a second
generator (about 10, doubled by the drift). The generator costs what the
crossing costs, so there is nothing to gain, and the second side is a pure
loss. **[dead]** for the open cells.

## 3. Why the antichain shuttles [hand]

Four counts, each against a specific way of not shuttling.

**(a) A queue needs a writer at the back.** A tag system's word is read at
one end and grows at the other. The head of a shuttle machine is the writer:
it is already at the back when it appends, and the append is a chain of
blank entries (2–3 entries). Without the trip, the writing has to arrive as
a stream from the far side, which on a finite tape is a second generator
(§2: about ten entries, and the back drifts). This is the cleanest reason I
found: the shuttle is how one head does the work of Cook's two
backgrounds.

**(b) A sweeper grows by a bounded amount per round.** Each pass of a
machine that turns only at blanks is a letter-to-letter transducer, and the
word changes length only through chains at its two ends. So it runs a
bounded number of tag steps per round, whatever the layout. "A generation
per pass" (rewrite the whole word into the next one) needs insertion in
place, and a delay line inserting `j` cells in one pass carries a backlog
of up to `j` symbols in its state, so the states grow with the number of
productions in the word. In-place sweeps are therefore either
length-preserving (a CA, §2) or a shuttle in throughput.

**(c) The head is the cheapest courier.** One bit across a region of `a`
letters costs `2a` entries carried by the head (two carrying states). Carried
in the cells instead, one cell per pass, it needs a particle form of every
letter it can sit on (none, `m0`, `m1`: three forms of each) and the sweep
still holds it in its state for the one cell it moves, so at least `3a`
letters crossed by two states. Pipelining pays only when several bits must
be in flight at once, and a queue system has one command in flight per
step. Rule 110 escapes (c) because its particles are patterns over two
letters (that is why its core is 8 entries) and pays in (a).

**(d) Throughput across a cut is the same either way.** A head crosses any
cut with at most `log2 m` bits; a radius-1 CA moves a bounded number of
bits across a cut per step. Program bits stored on one side of the data
reach it at a bounded rate per pass in every architecture, so not
shuttling cannot save passes, and by (c) it does not save entries.

**`PQ54` is already an in-place sweep.** Its round is two letter-to-letter
transducers over the whole word, prefix XOR leftward (`A B`) and
difference rightward (`R E`), which together are a cyclic shift on the
register and a shift-and-pop on the queue, plus the chain at the left blank
and the turn at the right blank. The one place where it turns inside the
word is the delete `Z`, at the queue's front. Removing that turn is
register-transfer.md §4.1 (no delete state, sixteen entries at `(4, 4)`, all
decidable), and a delete that goes on through the queue instead of turning
needs a passive crossing out and a passive return that does not
difference: two states where `Z` is one. So the in-place sweep of the
brief is on the antichain already, at `(5, 4)`, and the shuttle that is
left in it is the cheapest form of the delete.

## 4. Clockwise machines and conveyors [read + hand]

`src/universal/clockwise.rs` (Neary–Woods 2009, Lemmas 2.1–2.2): a
clockwise machine has a circular tape and a head that moves only
clockwise, and a source machine's left move is a whole rotation (the
`Carry(x, s)` states shift the tape one cell). With the head at the front
the tape is a queue, so this is the queue model stated as a machine, and
on a line a rotation is the front-to-back carry: the shuttle, by
definition.

The non-shuttle way to run it is a conveyor: fold the circle into two
tracks, so the front and the back sit side by side at the fold, and move
the loop one cell per step. A pass moving left can shift a track left (it
writes at cell `i` the old value of `i + 1`, held in its state) but not
right (it would need the old value of `i - 1`, which it has not read), so
the two tracks need passes in opposite directions: two carrying states
over four pair letters for each, 16 entries, plus the fold, before anything
is read or written. `PQ54`'s difference pass is a one-track conveyor, which
is why its push pops for nothing; a second track would only bring the back
to where the head already is when it appends. **[dead]**

## 5. A semi-weak machine plus a lazy background [hand]

All three Woods–Neary semi-weak machines (`paradigms/README.md` §1) and
Cook's and Neary–Woods's weak ones use the **program** as their repeated
word, and each copy is consumed as it is read. A finite tape can only hold
finitely many copies, so a standard version needs a copy that is never
consumed (a template, which the reading states must tell apart from a
consumable copy: a second form of every program letter) and a copier. That
is the rotating program of `paradigms/README.md` §3 (about thirty entries)
or a register, which is the antichain's own answer. What lazy generation is
cheap for is a background of period one (the blank read as a letter, the
`(2, 13)` blank-as-`q` trick) or two (a phase bit in the outbound state):
a background that encodes *nothing*. No known weak or semi-weak machine has
one. Watanabe's `(7, 3)` (1972, 21 rules) is the one candidate whose
background I could not see; Neary and Woods could not find its details
either (`8x3.md` §6).

## 6. The Rule 110 route cell by cell [hand]

§2 priced the route at about 35 entries. Here the open cells are checked
against the most generous version: the best known cores, **one** register
per side at the cheapest layout, no charge for the drift, no halt. Every
cell still fails, by letters or by states.

Two facts about a supply register next to a CA region, used throughout:

- **Delivery.** The supply bit must be at the boundary when the update
  reaches it. If the pass that integrates the register runs *inward* (from
  the blank toward the region, as `PQ54`'s `A B` do), its parity arrives at
  the boundary as the state, which is exactly the "old value of the cell to
  the right" that Neary–Woods's leftward update carries. So on the program
  side the register costs an inward integrator (2 states) and an outward
  passer (1 state), ais523's three roles, with the integrator's two states
  turning into the updater's two states at the boundary. On the other side
  the update reaches the boundary going outward, before the register is
  integrated, so the bit arrives half a round late and has to be parked in
  a cell for the next round (the integrator writes it as it leaves).
- **The role switch needs a letter.** The updater is Rule 110's transducer
  and the integrator is XOR; they differ on the same letters, so a state
  that does both needs the register's cells in letters of their own, and
  two states that do one each need a separator to switch at. Either way the
  register costs at least one letter beyond the CA's, and two if it is to
  share states.

| cell | core | one register per side | count | verdict |
|---|---|---|---|---|
| `(4, 4)` | Cook's `(4, 3)` uses `0 1` and a marker; any core has `0 1` and the blank | shared states need 2 more letters, separate states need a separator and 2 + 2 + 1 roles | 5 letters, or 5 states, for one side | dead |
| `(3, 7)` | `U3,3`: 3 letters | 2 letters per side, disjoint because the two outward passes move in opposite directions on them | 3 + 1 + 2 + 2 = 8 letters | dead (`(3, 8)` before drift and halt) |
| `(2, 12)` | `U2,4`: 4 letters | with 2 states a register needs out-forms and in-forms of both bits (the same two states go out and come back), 4 letters, and the two sides cannot share them | 4 + 1 + 4 + 4 = 13 letters | dead |
| `(12, 2)` | `U6,2`: 6 states, cells as bit pairs | the register self-delimiting in pairs, about 4 states (`register-transfer.md` §6), times two sides | 6 + 8 = 14 states | dead |
| `(7, 3)` | Cook's `(4, 3)` or `(7, 2)`: 4–7 states on `0 1` (and `_`) | no third letter left for register cells, so each side's roles (integrator 2, passer 1) are states of their own, switched at a blank pattern that needs a look state | 4 + 2 × 3 = 10 states | dead |

The other cellular automata do worse: the smallest known ones that are
universal from a quiescent background (Lindgren and Nordahl's 9 and 13
states at radius 1) simulate a fixed universal machine, so a sweep through
them costs more than that machine. **[dead]** for every open cell.

## 7. Where the CA route's cost really sits: two benches and a gun [ran]

The tables of §6 charge the machine for making backgrounds. Two benches
measure the machine side directly, with the background question left to
the automaton.

**`R110F`: Rule 110 on finite configurations is 12 instructions at
`(4, 3)`.** `scripts/noshuttle/r110fin.py` (a second):

    R110F = 1LD1RA2RB_2LD2RA2RC_2LD2RA1RC_0RA1LD2LD

Symbols `0` blank (CA 0 outside the word), `1` CA 0 inside, `2` CA 1;
states `A` (old `x_i = 0`), `B` (old `x_{i-1} x_i = 0 1`), `C` (`1 1`), `D`
(return). It is Cook's weakly universal `(4, 3)` with the background
replaced by the blank: one rightward pass applies the rule with the output
one cell to the right (the state holds the two old cells to the left, and
`F` needs `x_{i-1}` only when `x_i = 1`), the right blank is the virtual 0
(write the last new cell and turn), `D` walks back. The output shift keeps
the left end fixed on the tape while the CA grows left at speed 1, so the
left blank costs one entry. 300 random seeds, 80 rounds each: the word
after every round is Rule 110's on `Z` with zeros, exactly. Eleven entries
are read; `(A, _)` never is, because the rightmost 1 of Rule 110 on zeros
never changes (`F(·, 1, 0) = 1`), so the update always reaches the right
blank in `B` or `C`. No halt: a spare entry is no use unless some event of
the automaton sends the machine to it. So **if Rule 110 is universal on finite configurations,
with a halting event a few entries can see, a standard machine near
`(4, 3)`–`(4, 4)` is universal**, and `(2, 4)`–`(3, 3)`-sized cores
(Neary–Woods) would put it lower still. That is the whole of the CA route
when the automaton makes its own backgrounds. It is an open question about
Rule 110 (Gemini found no result either way, and Cotler, Hongler and
Hudcová, arXiv:2510.08342, list stronger forms of Rule 110's universality as
open), not about tables.

**`R110S`: a register-fed right side is 23 instructions at `(6, 5)`.**
`scripts/noshuttle/r110std.py` (a second):

    R110S = ---1RA2RB1RD2RE_---2RA2RC2RD2RE_---2RA1RC2RD1RE_3LF------3RD4RE_4LF------3RE4RD_0RA1LF2LF3LF4LF

Symbols `0` blank, `1 2` CA 0 and 1, `3 4` register 0 and 1; states `A B C`
the update, `D E` the register's integrator (parity 0, 1), `F` the return.
The left side is the CA's own growth as in `R110F`; on the right, the
update reaches the first register cell, reads it as the old value of the
virtual cell past the boundary, writes the new boundary cell there (the
register pops into the region, which the output shift needs anyway),
integrates the rest of the register and appends its parity at the blank:
an LFSR queue, `s_(k+N) = s_k ^ ... ^ s_(k+N-1)`, any column of period
`N + 1` and even weight. This is the cheap way out of §2's delivery
problem: in the shifted frame the right boundary moves right one cell per
round, and so does a queue register, so the pop lands exactly where the
update writes. 300 random regions and registers, 80 rounds: region and
register both equal the reference (Rule 110 with the column past the
boundary driven by the register's output). The roles are update 3,
integrator 2, return 1, and I found no packing into `3 × 7` or `2 × 12`:
the cell the update pops and the cells the integrator crosses are the same
kind of cell a round apart, so either the integrator has states of its own
or the first register cell carries a letter of its own that someone has to
re-mark every round. With a halt it is `(6, 5)`-sized, 24 instructions:
no open cell, even with the left side free.

**The free left side is a glider gun.** `scripts/noshuttle/interface110.py`,
`track110.py`, `gun110.py` (seconds). Ether cut against an all-zero left
background, at any of the 14 phases or behind a random 20-cell seed: the
disturbance front moves right at `2/3`, the `A` speed. Behind it the ether
is intact except for a regular stream of defects about 53 cells apart, each
repeating after 3 steps two cells to the right (an `A`-family glider),
one emitted every 32 steps or so (spacing over relative speed `5/3`). So
the edge that §1 found making a period-32 pattern on its own, when it
borders ether, emits a steady stream of right-moving `A` gliders into it.
Cook's ossifiers are made of `A` gliders (four `A4` per ossifier), so the
left edge supplies the right raw material at the wrong spacing: far too
dense (Cook needs gaps `A4 (6k+5) A4` with `k` large) and not grouped. A
fixed Rule 110 gadget that thins and groups the stream would make Cook's
left side from nothing. Probably the stream itself is known (the
single-cell evolution of Rule 110 shows it); I did not look for a thinning
gadget. **[open]**

**What that leaves.** With the left side made by the edge, the program side
is still a periodic stream from the right, where Rule 110's zero background
is a wall that never moves (§1); a finite configuration would need a
program gun inside the region, which is a much bigger object than a
thinner. So the honest order is: `R110S` is what the machine pays if it
feeds the program (no open cell); `R110F` is what it pays if Rule 110
feeds itself (an open cell or two), and that needs Rule 110 universal on
finite configurations, which nobody has.
