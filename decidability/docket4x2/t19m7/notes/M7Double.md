# M7 and T19 reflected in a power of two

[Overview](../README.md) · Run commands from [checks](../checks/).

As in [the arithmetic problem for T19](T19Double.md), write E for the
positive integers with an even exponent of 2. This includes all odds.
Here is the M7 counterpart of the partial T19 function A.

    B(0)    = 0
    B(2n+1) = 2 B(n)
    B(2n)   = 4n−1         for n in E
    B(4n)   = 2 B(B(n))    for n in E

This one is total. On a positive argument n its value is strictly less
than 2n, by induction. In the last equation the intermediate argument
B(n) is smaller than 2n and hence smaller than 4n.

**M7 halting on arbitrary finite starts is equivalent to deciding
whether the B orbit of a natural number ever visits an odd number.**
Zero means a right sweep. A forever positive even orbit gives infinitely
many restarts. Deciding between these alternatives remains open.

For the [common program w](T19Sister.md) start M7 in A on
1[1] complement(w). Take m to be twice the unsigned value of
complement(w), low bit first. The inner return on 0 complement(w)
exists exactly when B(m) is positive. Its value is 2B(m). Removing
the initial bit leaves B(m). An odd result halts and a positive even
one restarts with that number. Theorems read, realize, physical,
decided and of_decided in [M7Double.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Arithmetic/M7Double.lean) check this
description and the decider conversions both ways.

## Reflection

Take n > 0 and m ≥ 0 with n+m = 2^k. For every j ≥ 0,

    B^j(m) > 0   iff   A^j(n) returns y < 2^(k+j).
    In this case       B^j(m) + y = 2^(k+j).

A stop, a nonreturning evaluation or a value beyond the cutoff all
correspond to zero. The test only needs the final cutoff. Each
successful A call more than doubles its input, so all earlier cutoffs
follow. When k > 0 the orbit of m reaches an odd value iff some A
iterate returns an odd value below its cutoff.

For matching inputs take n = 2c(w), m as above, and k = length(w)+1.
The identity holds even with leading zeroes on the high end of either
integer. Theorems mirror, threshold, reflectSteps, oddMirror and viaA
in [M7Mirror.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Arithmetic/M7Mirror.lean) prove the result without assuming
totality of A.

## The drifting families

The known M7 glider and all of its suffixes have simple orbits. Set

    d = 2^(14+2j)          r = 3·2^(12+2j) − 1092.

Then for every i,t ≥ 0,

    B^i(r + d·t) = r + d·2^i·t
    A^i(d − r)   = d·2^i − r.

The first line follows from the existing tape calculation M7.returns.
It gives both fixed points and unbounded even orbits. The second follows
by reflection at t = 0. See ray and perturbed in M7Mirror.lean.

**Within n ≡ 444 mod 512, the fixed points are exactly these r.**
This is the entire prefix 00 11110 11 in M7 tape order. The proof in
[M7Fixed.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Arithmetic/M7Fixed.lean) uses the fact that B(v)=2x+1 forces
v=x+1 and v/2 in E, with v even. Also a positive even B value forces
its argument to belong to E.

Here is the arithmetic of the proof. A positive fixed point must be
4k with k in E and B²(k)=2k. This requires B(k)=4p with p in E and
B²(p)=k. For k=4u+3 we have B(k)=4B(u) and the unique predecessor of
4u+3 gives B²(u)=2(u+1). For k=16d+15 this reduces to B³(d)=4(d+1).

The indicated prefix gives d=2(2z+1) with z odd. For t in E we have
B²(2t)=4B(t−1). If B³(2t)=2s > 0, peeling that factor of four gives
B³(t−1)=s. Use this twice to obtain

    B³(2z)  = 8z+6
    B³(z−1) = 4z+3.

Thus B²(z−1)=2z+2 with z+1 in E. In particular z ≡ 3 mod 4.
Writing q=(z−1)/2−1 gives B(q)=q+2 with q even. Then q=4a and
B²(a)=2a+1 so B(a)=a+1. Repeated halving on odd a ends at 2, the
only even solution. Hence a+1=3·2^h. Since (a+1)/2 belongs to E,
h is odd, giving q+4=24·4^j. Substitution gives n=r as claimed.

The separate [graph search](../checks/bcheck.cpp) finds precisely seven positive
even cycles **contained** in 1 through 134,217,728. All are fixed points,
from 11,196 to 50,330,556. [The trit search](TriPeriod.md)
classifies all positive even cycles contained below 2^50. Allowing
[arbitrary pending bits](TriDrift.md) also classifies the positive
even cycles of B reduced to 48 bits at each step. [The gap
criterion](TriGap.md) characterizes orbits that admit any fixed
width bound. Whether every live orbit admits one remains open.

## Checks

    bash check-lean.sh
    python3 doubled7.py
    g++ -std=c++20 -O3 -Wall -Wextra -Werror bcheck.cpp -o bcheck
    ./bcheck 134217728

[The Python checks](../checks/doubled7.log) cover all 131,071 words through length
16 against the explicit word evaluator, 163,217 reflected iterations,
and prefixes of the first forty drifting families. The larger C++ run
uses one 32-bit entry per argument. See [bcheck.log](../checks/bcheck.log).

See [single higher bits](TriSeed.md) for a reduction in both directions
between a first-return problem here and arbitrary T19 halting, and
[gap bounds](TriGap.md) for a conditional M7 decider.

[The run invariant and an arithmetic exclusion](TriFixedShort.md)
classify every fixed point of B outside multiples of sixteen, with
no upper bound on the number of bits.

[Any odd term at index four or later](TriAfter.md) forces an infinite
arithmetic continuation with a universal six-gap cycle, on both
A and B. All positive cycles of B are even throughout. The finite
test for a prescribed gap bound now covers every natural input.

[Iterating P with no deletion](TriWhole.md) gives two exact reductions.
Reaching a leading zero is equivalent to M7 halting. Eventual failure
is equivalent to B reaching zero. An infinite orbit avoiding both exits
is a sample of a live M7 orbit after at most two steps.

[Positive rational cycles](TriFraction.md) classify all periodic
B gap sequences, preserving the least period. Exactly one cycle
contains odd numerators. A q-step numerical return on T19 certifies
a cycle if the odd part of its increment is below 2^q.
