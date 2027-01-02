# Rotating an M7 fixed point into a trit loop

[Overview](../README.md) · Run commands from [checks](../checks/).

Use the total arithmetic function [B](M7Double.md), the finite binary
return P and the [positive trit interpreter](TriJoint.md). The following
three sets are in bijection.

* Positive integers n with B(n)=n.
* Binary words w ending in 0 such that P(w)=1 w 1.
* Trit arguments X for which H+(X) reaches the **same call** with a
  single turn pending.

The maps have no ambiguity from leading or trailing padding. Read
the complement of w least significant bit first, then double, to obtain
n. To get X, start at N(ε) and read all but the last 0 of w. This
terminates at N(X). The remaining 0 calls H+(X) with one turn pending.

    2^|X| ≤ n < 2^(|X|+1)       |X| = length(w)

For instance, using j ≥ 0,

    w = 1000010001 0^(2j+1) 10
    X = 1 0^j 10102
    n = 3 · 2^(12+2j) − 1092

At j=0 the three values are 1000010001010, 110102 and 11196.
All suffixes of this binary prefix drift forever on M7. The
corresponding trit recursion on T19 hits. The full classification of
the positive fixed points is equivalent to showing that these are the
only solutions of [Around](TriFold.md).

## Proof of the correspondence

For a successful P, the binary output has length length(w)+2. Its
complement has value B(n) in the same bit order. Failure gives B(n)=0.
The required output 1 w 1 has exactly the right length and value, so
positive fixed points force equality of words. Every positive fixed
point is even. Removing trailing 1s from a representing word preserves
the value and gives its unique shortest representative ending in 0.

Write a small-step configuration as a state and a pending program.
Use states H(x), D(x), N(x) of mass |x|+1, |x| and |x|+1 respectively.
Add the number of pending bits to obtain the total. These are the
productive steps on M7.

    H(0x),s → H(x),00s               H(1x),s → H(x),10s
    H(2x),s → D(2q(x)),s
    D(x),1s → N(x),s                 N(x),1s → D(0x),s
    D(x),0s → D(q(x)),s              N(x),0s → H(x),1s

A repeat means a finite trace from H(X),ε to H(X),1. Any such trace
is a [path of cost one](TriFold.md). For X=1x it is equivalent to
Direct(x). For X=0y it is equivalent to H+(y)=N(x), H+(x)=D(0y).
Here the placement of the cut matters. A paired loop passes through
a grouped call to H(1x) in the recursive equations. The small steps
go straight to H(x),10 there. The repeated argument is **0y**.

### From the trit call to the binary return

Starting at a call H, all data states D or N reached in these steps
have a nonzero trit. The total is nondecreasing. Its only possible
increase is the marker step out of H(2 0^a),s, and that adds exactly
one. A repeat therefore has precisely one such step.

Cut the trace at that marker. Starting instead at N(ε) and reading
1^(2a+1) 00 gives the very same D state as the marker step. Put
w=1^(2a+1) 00 s. Following the rest of the trace from N(ε),w reaches
H(X),1. Continuing around to the marker leaves s1 pending.

Why must P(w) be 1 w 1? The computation has no finite answer by the
cycle. Every binary program with no answer has a successful P of
the form 1^(2b+2) 00 v, whose positive interpreter visits H(2 0^b),v
at total length(w)+2. This follows by lifting the first hit of the
negative interpreter to the positive endpoint, counting the lost
units of width as carries. The marker we found also has this total.
Two markers of equal total on one run must coincide since the next
step strictly increases it. Thus b=a and v=s1.

### From the binary return to the trit call

Write w=p0. If P(p) succeeded, P(p0) would end in 0 by extension.
Thus P(p) fails and p produces a data return. A data return on w is
impossible since P(w)=1 w 1 equates the results on w and w1, and
a turn changes the tag. Therefore p ends at N(X), and the
[score formula](TriBudget.md) gives |X|=length(w).

The leading run of ones of w has odd length 2a+1 and is followed by
00. Write w=1^(2a+1) 00 s. Starting at N(ε),w reaches H(X),1. It
also reaches H(2 0^a),s1 by the P return. Both states have the same
total, so the marker cannot strictly precede H(X),1. Removing the
last pending turn from this segment gives a trace from H(X),ε to
H(2 0^a),s. The marker step now enters the state produced by
1^(2a+1) 00, which takes us back to H(X),1.

Finally the marker on this repeat determines a unique word. In the
reverse construction no program ending in 1 can reach H(X),1, since
dropping the trailing turn would leave a trace entering H(X),ε,
which has no incoming step. Hence the two constructions are inverse.

## Consequence for the search bound

Every X from a positive fixed point has one of the two forms above.
Write L for the number of trits of x in Around(x). A data call on x
requires at least one 2, hence |x| ≥ 2L+1. In the direct case
|X|=|x|+2. In the paired case H+(x)=D(0y) implies |x| ≤ |y|+1,
so |X|=|y|+2 ≥ |x|+1. Thus if L>k then n ≥ 2^(2k+4).

The [search through 22 trits](TriFold.md) consequently gives **all
positive fixed points below 2^48**, the displayed family for
0 ≤ j ≤ 17. This conclusion uses the C++ enumeration. Lean proves
the implication for every k. Longer cycles and nonperiodic orbits
are separate questions.

## Checked results

Run `bash check-lean.sh` for the local Lean modules.

* [TriTravel](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriTravel.lean) and [TriSpine](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriSpine.lean) give
  productive traces, extension, dropping a turn, and the active path.
* [TriLift](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriLift.lean) proves recover, identifying the correct marker.
* [TriWave](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriWave.lean) gives rotateTrace and wave_iff.
* [TriRotate](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriRotate.lean) gives fromWave and unique.
* [TriFixed](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriFixed.lean) proves fixed_call, code_only and covered.
* [TriBiject](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriBiject.lean) proves both existence and uniqueness
  statements for Joined, the bounds, direct_iff, pair_iff and classification.

[The run invariant and an arithmetic exclusion](TriFixedShort.md)
classify every fixed point of B outside multiples of sixteen, with
no upper bound on the number of bits.

[One trit hit on T19](TriResidue.md) gives another exact test of
positive M7 fixed points. The pending binary record determines at
most one fixed point, even when the initial run and penultimate
bit are unknown.
