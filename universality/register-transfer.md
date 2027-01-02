# Where the integrate-then-difference register pays

**Update, 2027-01-02.** [The three-state machine](3x7.md) shares the
left turn with the longer append. This resolves the blank-entry issue in
section 3 for the [shorter parity queue](7x3.md). The earlier search
below used different tokens.

Started 2026-12-28, the lane after `PQ54` ([`5x4-architectures.md`](5x4-architectures.md)).
The question: does the register of `PQ54`, or the idea behind it (the sweep
states carry the program, and the same states that rotate the program also
count the queue and pop it), move any other open cell: `(7, 3)`, `(3, 7)`,
`(4, 4)`, `(3, 5)`, `(12, 2)`, `(2, 12)`?

Scripts: [`scripts/regtransfer/`](scripts/regtransfer/).
Marks: **[ran]**, **[hand]**, **[open]**, **[dead]** (with the point where).

## Summary (end of lane)

No cell moves. The register is free in `PQ54` because of one exchange: the
register's own integrator counts the queue (so `M64`'s count states `P Q`
go), which forces a differentiating return (so `R` becomes `R E`), and that
return is what turns ais523's register into a cyclic shift and pops the
queue. The exchange needs a separator symbol that both passes read the
same way, and a fifth state for the delete. Each open cell fails one of
those, by hand:

| cell | what breaks | section |
|---|---|---|
| `(4, 4)` | the far end sees one bit and must tell three outcomes apart (delete, token 0, token 1), or the gap must divert the delete into a state of its own: five states. In this family `IPQ44`'s system is forced | 4 |
| `(7, 3)` | no separator symbol: every blank entry the shared passes would need at the gap is already needed at an end. Without sharing, the register costs ais523's 12 entries on `FOLD`'s layout, and it cannot replace ais523's in `FH73` (popped zeros next to it would be shifted into the program) | 2 |
| `(3, 7)` | three states: the register needs four symbols and 8 entries, and a design on the shared passes needs four jobs on blank entries (two chains, the turn, the halt) with three blank entries | 3 |
| `(3, 5)` | 15 entries; the smallest table in this family is `IPQ44`'s 16 | 5 |
| `(12, 2)` | pairs: 8 states of passes, 2 looks, a pop of 2, all 24 entries before the token writer | 6 |
| `(2, 12)` | the shared passes cost fewer symbols than ais523's register plus the crossing, but the prep trip that the pop's stop form needs cannot be a round of this register, since every round shifts | 6 |

Run here: the coordinate facts of sections 0 and 1 (`coords.py`). What is
new and might be of use elsewhere: the parity queue, read through suffix
XOR, is a front-reading tag system (section 1).

## 0. What the register costs, and when it is free [hand]

The round trip is a cyclic shift only because the two passes carry a bit
*in opposite directions*: the integrator's state is the running parity, the
differentiator's state is the last integrated cell it read. ais523's
register carries one bit one way (the integrator; in `PQ54`'s orientation
the command is the integrator's state at the gap and the return just
passes, one state). The cyclic register needs the return to carry a bit
too, so it costs one return state more than ais523's:

- with states to spare, four states: two left-movers, two right-movers;
- with three states or fewer, at least one state moves both ways, by symbol,
  so the register's bits take four symbols (plain and integrated), and the
  register alone is 8 entries (ais523's on the toggle layout of `T37PQ` is
  6 on two symbols).

What paid for the extra state in `PQ54` is that the same four states also
do the queue. `M64` at `(6, 4)` had six jobs (sweep 2, token count 2,
return 1, delete 1). If the sweep goes on through the gap it counts the
queue's parity itself, but it also integrates the queue, and something has
to undo that or the system becomes `IPQ44`'s. A differentiating return
undoes it with a shift, which is the pop of `P = A D`. So the count states
go (minus 2) and the return doubles (plus 1). That exchange needs:

1. a separator that both passes read *uniformly* (integrator: pass or
   divert to the delete; differentiator: reset and go on), distinct from the
   blank, because the blank entries are the chains and the turn. At
   `(5, 4)` that is `x`;
2. the queue in the register's symbols, crossed by the same transducers;
3. a fifth job for the delete, which is the one command that does not run
   the shift.

Three facts used below **[ran]** (`coords.py`, a second):

- On the register `r -> (r_1, ..., r_(N-1), parity r)`, the cell dropped in
  round `t` is the command of round `t + 1`. So in a layout where the
  register is swept *away* from the queue and the differentiator comes back
  toward it (the layout of `FOLD`), the differentiator arrives at the
  separator holding the next command, as `FOLD`'s carriers `R0 R1` do.
- After a push the differentiator reaches the gap holding the popped bit;
  `PQ54` throws it away with the reset.
- `T` (prefix XOR) and a pop commute up to a complement by the popped bit:
  `T(q)[1:] = T(q[1:]) xor q_0`.

## 1. Two other coordinates for the same system [ran]

Not a cell, but it reframes what the parity queue asks of a machine, and it
came out of looking at what the round trip delivers.

**`PQ54` is an inverting front-reading tag system.** Read `PQ54`'s tape bits
`z` through the suffix XOR `q = S(z)` (`q_j = z_j ^ ... ^ z_(n-1)`). Then
`q_0 = parity(z)`, and the fused command `P` is: *pop the front bit `b`; if
`b = 0` complement the rest and append `1 1 0`, if `b = 1` append
`0 1 1 0`.* `D` is a pop. 20,000 random queues, all equal.

**The parity queue reads its front bit and its length.** Upstream's queue on
plain bits `c`, through `q = S(c)`: a push appends `0 1 1` when
`q_0 xor (|c| mod 2) = 0` and `0 0 1 1` when it is `1`, and changes nothing
else (both of upstream's tokens have an even number of ones); a pop is a pop.
So `P = A D` pops the front bit and appends one of two tokens chosen by that
bit and the length parity. 20,000 random queues, all equal.

So "the parity of the zeros" is, in other coordinates, "the front bit, XOR
the length parity". The parity queue is a tag system with programmable
deletion (a group pops `k` bits) and one production per group whose type is
read off the first bit of the group. The `(7, 3)` tables `N1`, `M0`,... are
the dual shape: one bit read per run, `k` productions per run (`7x3-variants.md`
section 1). This does not make either cheaper on the tables found so far:
the length parity is a walk that toggles on every cell, the same cost as
the walk that toggles on zeros.

## 2. `(7, 3)`: no separator, and ais523's register is the better one there [hand, ran where marked]

### 2.1 `PQ54`'s layout in three symbols

With `x` gone the gap, the end mark and the popped cells have to be blanks
(or bits, 2.3). Every entry that read `x` then reads `_`, and each such
entry already had a job on the blank:

| entry | on `x` in `PQ54` | on `_` in `PQ54` |
|---|---|---|
| `(A, ·)` | pass the gap | chain, parity 0 |
| `(B, ·)` | divert to the delete | chain, parity 1 |
| `(R, ·)` | reset | turn |
| `(E, ·)` | reset | chain |
| `(Z, ·)` | cross the gap | halt |

Five collisions. A collision is resolved by a state that is only ever on
one side of the gap, and the shared passes come in pairs, so splitting the
queue's integrator from the register's costs two states, and the same for
the differentiator: `A B A' B' R E R' E' Z`, nine states, which is what
`FOLD`'s layout costs too (2.2). Seven states pay for one split, not two.
A gap of two blanks needs a look state at every arrival on a blank, which
is worse.

### 2.2 `FOLD`'s layout: the same 12 entries as ais523's

Register swept away from the queue (`FOLD`, `FH73`):

| part | ais523's (`FOLD`) | cyclic |
|---|---|---|
| sweep away, on `0 1` | `L0 L1`, 4 | integrator, 4 |
| turn on `_` | 2 (`L_p -> R_p`) | 2 (both turns to one differentiator state: a turn that kept the parity would write `parity xor parity = 0` into the far cell every round) |
| back toward the separator, on `0 1` | `R0 R1`, 4, cells unchanged | differentiator, 4, cells written |
| exits at the separator | 2 | 2 (the differentiator arrives holding the dropped cell, which is the next command, section 0) |

So nothing is saved on the register. The queue's half of `PQ54`'s trick
(integrate toward the far end, differentiate back) would need a right-going
integrator and a left-going differentiator of its own: the register's
differentiator goes the right way but is the wrong transducer, and the
left-going pair is an integrator, which agrees with a differentiator on
what it writes and differs in the next state. Nine states again.

`FH73` gets more out of ais523's register than the cyclic one could give
it: its carriers `C D` cross the register without writing, so the same
four entries also count the queue's zeros. A differentiator writes, and on
the queue it would difference it.

### 2.3 Popped cells as bits [ran]

`FH73` pops by writing a `0` over the separator, so popped zeros collect
between the register and the separator. ais523's register does not see
them: the sweep passes them in parity 0, and the carriers' toggling on them
is a fixed correction (`13x2.md` 6.3). For the cyclic register they are
cells of the register like any other. `coords.py`, `check_popped_zeros`:
with `k` popped zeros next to a register `r`, the commands delivered are
`0` (`k` times) and then `r`, on 2,000 random registers. So each pop would
insert a command into the program. The "no power of two" gain, which
would close the join gap of `13x2.md` 6.1 for the half-push tables, is
therefore not available on `FH73` as built either.

## 3. `(3, 7)`: four jobs on blank entries, three blank entries [hand]

On three states the cyclic register is direction by symbol: `B C` integrate
going right on plain `0 1` and differentiate going left on integrated
`0' 1'`, 8 entries on four symbols, where `T37PQ`'s register is 6 on two.
The mirror of `PQ54` on it:

- symbols `_ 0 1 0' 1' x x'` (all seven): `(B, x) = x' R B` passes the gap,
  `(C, x)` diverts to the delete, `(B, x') = (C, x') = x L D0` reset;
- `A` is the delete (`B C`'s entries on `0 1` are the integrator's, so the
  pop can only be `A`'s): crosses `x`, pops on `0 1`, halts on `_`;
- 16 entries so far; left are `(B, _)`, `(C, _)`, `(A, 0')`, `(A, 1')`,
  `(A, x')`.

Four jobs have to be blank entries: the chain at the far end in parity 0
and in parity 1 (the integrator meets the first blank in `B` or `C`), the
halt (`A` meets the blank behind an empty queue), and the turn at the
register's end (the differentiator meets the blank there in the state
`D0` that the last reset gave it). `D0 = B` or `C` collides with a chain,
`D0 = A` (so that `A` is also the zero-differentiator) with the halt.
A turn on a symbol instead needs an eighth symbol: an end mark in plain `x`
does turn (`(B, x) = x' R B`), but the sweep it starts leaves it as `x'`,
so the next round resets on it and goes on to the blank. Three states have
three blank entries, so this family is one short at `(3, 7)` before any
token is written, a different shortage from `T37PQ`'s (which has its blank
entries and lacks a halt entry).

## 4. `(4, 4)`: five jobs, and the four-job tables cannot halt usefully [hand, ran where marked]

### 4.1 Without the delete's state

The integrator and the differentiator are four states, so a `(4, 4)` table
on the cyclic register has no state for the delete. The far end then sees
one bit (the integrator's state) and would have to tell three outcomes
apart (delete, token 0, token 1), so the delete has to be settled at the
gap, by `(B, x)`, in one of the four states:

- `x L A` or `x L B`: the delete goes on into the queue as a push does, and
  the far end sees `parity xor command`; every command appends
  (`5x4-architectures.md` 5);
- `x R R` (or `x L R`, which reads the front cell and comes back): the
  delete is a no-op on the queue, and the only pops are `P`'s;
- `x R E`: the register's far cell gets `parity xor 1 = 0` on a delete,
  and the reset gives it `parity = 0` on a push, so the program drains to
  zeros;
- writing `_`, `0` or `1` on the gap merges the regions.

So the queue never shrinks, and the halt cannot be the pop of the empty
queue. **[ran]** `scripts/regtransfer/nodelete.py` tries all 32
values of `(B, x)` (write, move, next state) in `PQ54` without `E`: on 200
random programs and queues of up to 30 commands each, none ever lowers the
number of bit cells (`3RA` runs away on most). **[ran]** The no-op table
`1LD1LA2LB3LA_1LA2LB1LA3RC_0LA1RC2RD3RC_1RD2RC1RD3RC` (`PQ54` without `E`,
`(B, x) = x R C`) reads all 16 of its entries (300 random runs of 40
commands), so a halt has to replace one of them. Each choice makes the
system decidable:

- an entry on a register cell (`A0 A1 B0 B1 R0 R1 E0 E1`), the turn, or
  `(A, x)`: it is read at a time the program alone fixes;
- a chain entry (`A_`, `B_`, `E_`): from then on only one token kind is
  appended, so after the initial word the queue is one token repeated, a
  counter with a finite control;
- the reset at the gap after a `P` (`R x`, `E x`): a halt on popping one bit
  value `v`. Every cell appended is eventually popped, so a run that does
  not halt appends only tokens without `v`; if both tokens contain `v` every
  run with a `P` halts, and if one does not, the run appends only that one,
  which is the case before.

The same holds with `(B, x) = x L B`
(`1LD1LA2LB3LA_1LA2LB1LA3LB_0LA1RC2RD3RC_1RD2RC1RD3RC`, all 16 entries read
on the same bench; the same three reasons). So in this family `(4, 4)` needs the fifth job.

### 4.2 With ais523's register, `IPQ44`'s system is forced

With a plain return the four states are `A B` (integrate), `C` (return),
`D` (delete), which is `IPQ44`. The queue has to be crossed by `A B`, and
`(4, 4)` has three non-blank symbols, two for the register and one for the
gap, so the queue's cells are register symbols and `A B` integrate them; a
count that leaves them alone would be a different transducer on the same
symbols. `C` is one state and cannot undo the integration. So `IPQ44`'s
integrating parity queue (or its mirror, with differences in place of
prefix XORs) is the system any `(4, 4)` table of this shape runs, and its
universality is the `(4, 4)` question for the family. **[open]**

What I can add about it **[ran, `coords.py`]**: `T` and a pop commute up to
a complement by the popped bit, `T(q)[1:] = T(q[1:]) xor q_0`, so between
pushes the pops act on the integrated queue as pops followed by complements,
and the complements themselves get integrated by later pushes (into the
rows of Pascal's triangle mod 2, `T^k(1^n)_i = C(i + k, k) mod 2`). And
`T^(2^K)` acts on blocks of `2^K` cells as a prefix XOR of the blocks, so
the integration is self-similar across scales. I did not find a compile
from upstream's queue; the two facts above say what one would have to
control.

## 5. `(3, 5)` [hand]

Fifteen entries. On three states the cyclic register alone is 8 entries on
four symbols, and in this family the smallest table with a halt is
`IPQ44`'s 16. Not pursued.

## 6. `(12, 2)` and `(2, 12)` [hand]

**`(12, 2)`.** In two symbols the register has to be self-delimiting, so in
pairs `1 b` (the `(13, 2)`'s `U V W X`, four states). For the sweep to
count the queue the queue has to be in pairs too (`12x2-2x12-ideas.md`
section 3 ran into the same pairs and found the parity walk free but the
token long). Then: integrator 4 states, differentiator over pairs 4
(previous value times slot), and the exits `U0`, `W0` each serve the gap
and the far end (a `0` in a marker slot is the only signal two symbols
have), so a look state each, 2; the differentiator's marker-slot exits
serve the gap and the register's end, which the reset can merge into one
look at best. That is 10 states and 20 entries before the pop, and a pop
in pairs (cross the gap, blank two cells, see the empty queue) takes two
states more: 24 entries, all of `(12, 2)`, before the token writer, which
for `P` writes four to six cells. No better than the `(13, 2)`'s 13.

**`(2, 12)`.** Here the cyclic register helps on one line of the count.
On two states both states move both ways, and with the queue in the
register's symbols the register and the queue's crossing share `0 1 0' 1'`
and 8 entries, where `2x12-parity.md` section 5 has the register (3
symbols, 5 entries) and the letters' cross and transit forms (4 symbols, 8
entries) separately. But the floor there comes from the pop: a pop needs a
state that stops at the front, so at pop time every letter is in a stop
form, and a push needs a prep trip `T0` that converts stop form to cross
form before the counting trip. A round of the cyclic register cannot be
that prep trip: whatever it converts on the way out, the differentiator
coming back shifts, so `T0` would pop. With ais523's register the prep
trip is the command-0 trip and its spurious `T1`; the cyclic register has
no spurious trip. So the stop forms, the prep trip and the far end's three
arrivals stay, and the shortage of section 5 there (two symbols, four
entries) does not obviously shrink. Not costed to the end **[open]**.
