# Building the trit orbit test one letter at a time

[Overview](../README.md) · Run commands from [checks](../checks/).

There is a binary word Y(x) for each successful T19 ternary input x.
Begin at **001**. Read x from left to right with the rules below. Here
J is the [ordinary two-rule operation](T19Power.md), including blank
reads. A transition using J requires an ordinary word answer. A stop
or absence of any result leaves the history undefined.

| Current word | Appended trit | New word |
| --- | --- | --- |
| 0u | 0 | 000u |
| 1u | 0 | 1 J(u) |
| y | 1 | J(y) |
| y | 2 | J(1y) |

Then Y(x) exists exactly when the [T19 orbit](TriJoint.md) on x reaches
hit. The number of calls needed is

    a(x) = length(Y(x)) − width(x) − 2,

with trit weights 2,2,3. Equivalently start a at 1 and add the number
of fresh right blanks used by each J call. The only possible costs
come from Y with an odd number of leading ones for trit 1, an even
number for trit 2, and a positive even number for trit 0. If the
current history has no leading ones, only trit 2 can cost anything.

[TriOnline.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/TriOnline.lean) proves iff_accept and History.gap.
This is a second presentation of the open decision question. J itself
is partial. A bound on the number of these calls alone gives no
computable bound on their individual costs.

## Meaning of the history

Every Y(x) has the form 1^k 00 s. For **both endpoint choices**, run
the joint interpreter from N(xz) on a(x) binary zeros followed by an
arbitrary program p. The full answer including missing results is
exactly that from running s p after H(q^k z).

This is Log.effect. It explains the exceptional trit 0. At k = 0,
H(0z) adds two ticks to H(z). At positive k,

    q^k(0z) = q^(k−1)(1 q(z)).

By [the transposition](TriCross.md) this strips one leading 1 from
the history, executes the remaining program on N(q(z)), and puts
one 1 back on the next answer for that carry. The other two cases
use 1z and 2z = q(1z). The first k where the T19 program succeeds
cannot fall on appending data, by suffix propagation. The additional
budget is therefore exactly what the new J needs.

## Example

The ten-blank trit word in [joint.log](../checks/joint.log) has positive
increments only at the following positions.

| Trit position | Trit | Increase | New total |
| --- | --- | --- | --- |
| 3 | 2 | 1 | 2 |
| 4 | 2 | 1 | 3 |
| 15 | 1 | 4 | 7 |
| 30 | 2 | 2 | 9 |
| 41 | 0 | 1 | 10 |

All three commands matter. The final history has 109 bits and the
trit input has width 97. The 98-bit binary encoding in the example
has one extra initial carry. Its final J answer is 1 followed by the
history and has length 110.

Run python3 tricontrol.py to compare this with the independent
pending-call computation on all 88,573 trit strings of length at most
ten and to print the example. There are 15,790 successful inputs and
8,796 distinct binary histories among them.
