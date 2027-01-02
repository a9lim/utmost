# Cycles of any period on M7

[Overview](../README.md) · Run commands from [checks](../checks/).

There is a second way to look for cycles of the [arithmetic map
B](M7Double.md). Use the M7 endpoint H+ of the [trit
interpreter](TriJoint.md). Define a partial function Next by the two rows

    Next(1x) = y     if H+(x) = D(y)
    Next(0x) = y     if H+(x) = N(z) and H+(z) = D(y).

Every other case is undefined, including a divergent subcall. Whenever
Next(X)=Y, the evaluation of H+(X) reaches the call H+(Y) with a single
turn pending. Thus H+(X)=turn(H+(Y)) as sets of answers, even when
both are empty. The width |X| counts 0,1,2 with weights 2,2,3.

**For every m>0 the following existence questions are equivalent.**

* Does B have a cycle of least period m consisting of positive even integers?
* Does Next have a cycle of least period m?

The restriction to positive even values is essential. On M7, zero
represents a failed return and an odd value means a halt. Every cycle
of Next describes a nonterminating computation with a growing stack.
The case m=1 gives the [bijection for fixed points](TriRotate.md).

Moreover a positive even B cycle contained below 2^L gives a Next
cycle of the same least period **entirely in widths less than L**.
The two implementations below find only 19 fixed points through
width 49. Thus the positive even B cycles contained below **2^50**
are precisely the fixed points

    3 · 2^(12+2j) − 1092,       0 ≤ j ≤ 18.

This excludes all lengths of cycles inside that interval, regardless
of how long it takes to enter them. The search is external to Lean.
The equivalences and the reduction of the bound are proved in Lean.
Cycles leaving the interval and aperiodic orbits remain open.

## Why turns count the period

In [the trace semantics](TriRotate.md), entering a call with k
pending turns from a call with empty program is exactly k applications
of Next. For the forward direction, expand the first trit. The new
program ends in 10 or 00. To change the final 0 to a 1 the machine
must reach N(Y) with only that zero left, and tick it. On 10 this
means the nested call returned D(Y). On 00 it returned N(z) and
the tick on z produced N(Y). Once the final turn has been inserted
it can be dropped from both ends of a trace between calls. Consuming
it would leave a finished data state. This proves the claim by
induction. See [TriCut](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriCut.lean) and [TriNext](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriNext.lean).

A binary restart is P(w)=1v, and v has length length(w)+1. Every
positive even B cycle of period m therefore becomes a sequence of
m restarts from w to w 1^m. Choose w ending in 0, which represents
the starting integer as twice the value of its complement, low bit
first. Every restart corresponds to a visit to a marker H(2 0^a),s
with v=1^(2a+1)00s, as long as another restart is possible. The
first marker has total length(w)+2. Each further marker increases
the total by one. Conversely on a computation without finite answer,
a marker of total length(w)+m+1 recovers the m-th restart.
See [TriLap](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriLap.lean).

Cut the binary cycle just as the last 0 of w is consumed, at a call
H+(X) with one turn pending. Following the trace round to the same
cut gives a repeat of H+(X) with m turns. In the other direction,
such a repeat increases the total by m and must traverse a marker.
Restarting from that marker gives a binary cycle with m turns appended.
See [TriPeriod](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriPeriod.lean).

This works even for multiples of the least period. Along a trace
with only turns pending at the designated calls, the turn counts
order the calls and each count identifies at most one argument.
Thus two periodic arguments visited from the same integer share all
their periods. Inserting a repeat of length r into a binary cycle of
length m gives a cycle of length m+r. Cancel m to get a period r.
Conversely cutting a binary cycle gives that period on the trit side.
See [TriAlong](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriAlong.lean) and [TriLeast](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriLeast.lean), especially
periods and least_period.

## Transferring a bound

Suppose all B iterates are positive even and below 2^L. Choose a
shortest initial binary program w, so its length is less than L.
Suppose a call H+(Y) is reached with k+1 turns pending and |Y| ≥ L.
The total there is |Y|+k+2. The preceding marker, at total |Y|+k+1,
corresponds to a binary program of length |Y|+k. As its integer is
below 2^L, at least k+1 of its final bits must be 1. Those turns
would also be pending at the marker. Removing them from the segment
from the marker to the designated call gives a nonempty trace entering
a call with **empty** program. No productive step can do this.

This bounds every argument on the Next cycle. At a local maximum of
the B cycle the correspondence gives equality of bit length minus
one and trit width. See Cycle.peak in TriPeriod and Cycle.capped,
OnlyFixed.cycles and Known.classify in [TriWidth](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriWidth.lean).

## Finite search

Next itself may be partial, but Next(X)=Y with |Y| ≤ W can be tested
using only bounded computation. Both data answers in the second row
have scores at most W if the final one does. During each call the
total can only increase, by one unit per carry past the endpoint.
Prune on overflow of W. Alternatively [TriCapped](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriCapped.lean)
gives a depth bound of 2W+2. In [TriNext](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriNext.lean), toward_iff
uses |destination|+remaining turns, since a step loses at most one
unit of width.

Enumerate a vertex X of maximum width W, so Next(X) must fit in W.
In either row this requires data from H+(x) of score at most |x|+2.
On the first implementation the [short return rule](TriFold.md)
computes these using the total negative interpreter H−. In the second
row, if H−(x)=N(z) with k pending carries, a required H+(z pad(k))
has score at most |z|+k+2, so the same test applies again.
A permanently incompatible tag or an output beginning with 2 prunes
that entire prefix. Follow each surviving candidate by bounded Next
steps. A larger vertex or a cycle avoiding X eliminates the candidate.

The independent implementation starts at the first 2 of x and grows
the argument on the left. It uses positive small steps with one
extra unit of total allowed. If H+(x) cannot give data within that
budget, no prepended string of 0s and 1s can do so. Each such trit
adds at least two to the score of any data return. The second program
checks each maximum even in case of ties. The first breaks ties by
the packed trit integer.

    bash check-lean.sh
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror lap.cpp -o lap
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror lapstep.cpp -o lapstep
    ./lap 49 >lap49.log
    ./lapstep 49 >lapstep49.log
    python3 check_lap.py

[lap.cpp](../checks/lap.cpp) with [its positive evaluator](../checks/lap_eval.hpp) and
[lapstep.cpp](../checks/lapstep.cpp) agree at every width, including the number
of tests with a first step of equal width. See [lap49.log](../checks/lap49.log)
and [lapstep49.log](../checks/lapstep49.log). Both searches take a few minutes
on one core, with storage independent of the number of input words.

[The run invariant and an arithmetic exclusion](TriFixedShort.md)
classify every fixed point of B outside multiples of sixteen, with
no upper bound on the number of bits.
