# Where the integrate-then-difference register pays

Started 2026-12-28, the lane after `PQ54` ([`5x4-architectures.md`](5x4-architectures.md)).
The question: does the register of `PQ54`, or the idea behind it (the sweep
states carry the program, and the same states that rotate the program also
count the queue and pop it), move any other open cell: `(7, 3)`, `(3, 7)`,
`(4, 4)`, `(3, 5)`, `(12, 2)`, `(2, 12)`?

Scripts: [`scripts/regtransfer/`](scripts/regtransfer/).
Marks: **[ran]**, **[hand]**, **[open]**, **[dead]** (with the point where).

## 0. What the register costs, and when it is free [hand]

The round trip is a cyclic shift only because the two passes carry a bit
*in opposite directions*: the integrator's state is the running parity, the
differentiator's state is the last integrated cell it read. A pass that
carries nothing is a cell-by-cell map, and a one-way two-state pass followed
by a cell-by-cell map is a one-way two-state transducer; none of those is a
cyclic shift (the bit that leaves at one end would have to re-enter at the
other). So the register needs a bit carried each way:

- with states to spare, four states: two left-movers, two right-movers;
- with three states or fewer, at least one state moves both ways, by symbol,
  so the register's bits take four symbols (plain and integrated), and the
  register alone is 8 entries.

What made it free in `PQ54` is that the same four states also do the queue:
the integrator goes on through the gap and arrives at the far end holding
the queue's parity (the token choice), and the differentiator coming back
undoes it with a shift (the pop of `P = A D`). That sharing needs a
separator that both transducers read *uniformly* (integrator: pass or
divert; differentiator: reset and go on), distinct from the blank, because
the blank is where the chains and the turn are. At `(5, 4)` that is `x`.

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
