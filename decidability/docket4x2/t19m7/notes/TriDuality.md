# T19 cycles at the two boundaries

[Overview](../README.md) · Run commands from [checks](../checks/).

Compare [the T19 arithmetic recursion A](T19Double.md) with the
[T19 trit orbit](TriJoint.md). Define two partial steps

    a → b      when A(a)=4b
    X → Y      when H−(X)=D(Y).

The arithmetic step is exactly the transition between secondary
calls at 4a and 4b when both are recursive. An arithmetic cycle
automatically satisfies the required even valuation at every vertex.

**For every period m>0 and every bound L**, a trit cycle of least
period m with all widths at most L exists iff an arithmetic cycle
of least period m with all vertices below 2^L exists. On connected
cycles the **maximum width equals the maximum bit length**. The
fixed points are in bijection. The known pair is

    A(5)=20,        H−(2)=D(2).

This is specific to the trit orbit of T19. For M7 the corresponding
[period theorem](TriPeriod.md) concerns recursive calls with pending
turns. For **totality of T19**, see [TriSettled](TriSettled.md), which
also covers aperiodic orbits.

## A step changes the starting state

Keep the notation for [small steps](TriRotate.md). A trit call H(x)
has mass |x|+1. D(x) has mass |x| and N(x) has mass |x|+1. Add the
number of pending binary instructions for the total. Restarting at
H(x) from D(x) with empty program adds one. Along any trace from H(x)
the total can decrease only by one, at a site of the form

    Site(j,s) = (H(2 0^j),s)  →  After(j,s) = (D(2 1^j),s).

Such a decrease is a carry past the T19 endpoint. D data reached
from a call always contain a nonzero digit. An all-zero D state
would allow a different way to lose one.

Let c(w) denote one plus the little-endian value. From D(0) on
a binary program w, a visit to Site(j,s) at total length(w)+1
is equivalent to

    A(c(w)) = c(1^(2j+2) 00 s).

Here length(1^(2j+2) 00 s) must equal length(w)+1. To prove this,
write w=0^r 1 v. The required arithmetic return means P(v) is
explicitly defined and prefixing its result by r ones gives the
target word. Lift the [trace of P](TriCross.md) from empty data
to q^r(0). For a prefix of 2j+2 ones the lifted call has data
q^(2j+2)(0)=2 0^j. A shorter return to the same total at another
site is impossible because the first site forces a strict decrease.
An odd number of ones reaches a call on 1 0^j, which hits. In the
absence of an explicit P return the trace finishes with data before
any site at this total can be passed. [TriDual.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriDual.lean)
proves site_iff, including all-zero input.

## What is recorded at a site

Give Site(j,s) the index a=c(1^(2j) 00 s 1). Its bit length equals
the total at After(j,s). Reading 1^(2j) 00 from D(0) reaches this
same D state. At a top call a turn followed by k zeros implements k
restarts and leaves one turn. Reversing this construction uses the
fact that the last tick must have been applied in N, since applying
it in D would finish the program.

Consequently, a trace from After(j,s) of index a to a site of index b
with no intervening decrease exists precisely for A(a)=4b. The
number of restarts between them is then

    1 + bits(b) − bits(a).

In particular a direct fixed point corresponds to a single
restart, giving uniqueness in both directions. [TriMinus](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriMinus.lean)
and [TriDuality](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriDuality.lean) prove the fixed point bijection,
including the shape and uniqueness of the binary representatives.

## General periods

Every vertex in an arithmetic cycle has even 2-adic valuation since
its answer is a multiple of four. It is also in the image of A,
since every even answer can be halved to get another answer.
An odd answer is 4r+1 with r positive. This proves that every such
vertex has an index of the required form.

The number of restarts on a closed trajectory equals the number
of site visits by telescoping the size formula. The two ways of
cutting a trajectory preserve all periods. To check the least
period, take a path from a call to a site and back, and insert a
repeat at either end. Cancel the original period on the other
side using determinism. For the bound, the total at a site is
at most the total at the preceding top call. Every top call leads
to a site with at least its own total by waiting until the first
decrease. See [TriRide](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriRide.lean), [TriRoute](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriRoute.lean),
[TriRounds](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriRounds.lean) and [TriMax](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriMax.lean).

## Searching maxima

At a point X of maximum width on a cycle take its shortest prefix
u returning data, with H−(u)=D(v). Write X=uz. The successor is
v q^k(z) where k=|u|+1−|v|. Unless z consists solely of zeros, the
carry increases its width by exactly k, contradicting maximality.
For a nonempty all-zero suffix and k>0 exactly one carry is lost.
A leading 2 can occur in a cycle only on the word 2, since q^m
has no nonempty fixed word for m>0. These facts are proved in
[TriPeak](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriPeak.lean).

The two C++ programs enumerate the shortest returning prefixes
independently. They both test 33,355,321 candidates through width
50 and find only 2. One breaks ties at the maximum by packed order.
The other follows the orbit from every candidate until it leaves the
interval, repeats, or stops. The counts at each width agree.

    g++ -std=c++20 -march=native -O3 downsteps.cpp -o downsteps
    ./downsteps 50 >downsteps50.log
    g++ -std=c++20 -march=native -O3 downrec.cpp -o downrec
    ./downrec 50 >downrec50.log
    python3 check_down.py

The log checker also reads the two runs in [TriSettled](TriSettled.md).
