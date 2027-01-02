# The arithmetic continuation of M7 and T19

[Overview](../README.md) · Run commands from [checks](../checks/).

Use the total function [B](M7Double.md) and its partial reflection
[A](T19Double.md). Number the starting input as index 0. For B use
the gap 2x−B(x), and for A use A(x)−2x.

**If an odd term occurs at index j≥4, all subsequent terms exist.**
The odd terms from j onward occur at j,j+3,j+6,… . From j+18 onward
the gaps are repetitions of

    10, 5984, 1, 46, 23938, 1

or the same sequence rotated by three places. The physical M7 execution
halts at the first odd result. The subsequent B values belong to the
arithmetic extension alone. On A the theorem gives actual finite
derivations at every later index.

An early odd value can behave differently. Taking B from 42 gives
42,83,88,175,304,0. For B starting at 5390, the odd term at index 4
is 45039. The next 18 gaps are

    46,90466,1   10,96344,1   766,383018,1
    10,314,1     10,1376,1    46,5506,1

and then the repeated sequence starts with 10. Thus six triples are
sometimes needed before the first full triple in the final pattern.
The last gap of every previous triple is already 1.

## Four runs

Write bits low first and allow high padding by zeros. Write L(a) for
2a+2 ones followed by zero, and D(b) for 2b+1 ones followed by zero.
Call an integer ready if its representation starts with

    L(a) D(b) D(i) D(j).

A B output which is odd and preceded by two even **outputs** is ready.
This uses the [M7 run invariant](../../../targets/4x2-gliders2.md)
at the input of the halting return. In particular this covers a first
odd result at index 3 when the first two outputs are even.

Every odd output at index at least 4 has these two even predecessors.
Consecutive odd terms are impossible by B(2t+1)=2B(t). To exclude a
separation of two beginning at index 2 or later, suppose B²(n) is odd.
Then B(n)=2t and B²(n)=4t−1 with t in E, the positive numbers of even
valuation at 2. Also t is a B output by cancellation of even factors.
For t in E in the image of B, **B(t−1) is in E**. For odd t this
uses t=3 mod 4, so B(t−1) is odd. For t divisible by four use
B(t−1)=4B(t/4−1) and induction on the valuation. Thus
B³(n)=4B(t−1) is in E and B⁴(n) is even.

On a ready x we have B³(x)=B(4x)−1. Applying the covered run
rules to 4x gives the following **complete** transition on four
parameters. Input beyond them does not affect the row.

| a | Parameters of B³(x) |
|---|---|
| 0 | (b,1,i,0) |
| 1 | (0,b,1,i) |
| 2 | (0,0,b,1) |
| 3 | (0,0,0,b) |
| ≥4 | (0,0,0,0) |

Every row stays ready. Starting with two zero parameters takes at
most three triples to reach (0,1,1,*) or (1,1,1,*). Starting with
a≥2 takes at most four. Starting with a=0,1 takes at most five,
six respectively. The two eventual patterns alternate.

## Two arithmetic residues

The first pattern forces x≡3003 mod 4096 and the other forces
x≡12015 mod 16384. Both entire residue classes work. For a,b≥0 the
first three B steps on each are as follows.

| Input | First | Second | Third |
|---|---|---|---|
| 3003+4096a | 5996+8192a | 6008+16384a | 12015+32768a |
| 12015+16384b | 23984+32768b | 24030+65536b | 48059+131072b |

This follows by the [truncation identity](TriGap.md) from just the
two smallest inputs. In particular, six steps on the first class
give 64x−144133 and on the second give 64x−396497. Both increase x.

No positive B cycle can contain an odd number. An arbitrarily late
occurrence of it would force unbounded growth along a subsequence.
The [positive even cycle correspondence](TriPeriod.md) therefore
covers **all** positive B cycles, including cycles of arbitrary period.

## The gap test without a liveness assumption

For **every** natural n the following conditions are equivalent.

* The B gaps are bounded.
* They are eventually periodic.
* Starting at B⁴(n) gives a zero, an odd term or a live M7 orbit
  with bounded gaps.

More precisely, for D=2^k with k≥1 and d<D, all gaps are ≤d iff the
**first D+27 gaps** are ≤d. Inspect D terms starting at index 4.
A zero by the end makes the remainder zero. An odd term at j in
this interval gives a period of six starting by j+18. Otherwise
this is a positive even block to which the [D-step test](TriGap.md)
applies. Thus a failure of eventual periodicity gives a live M7
counterexample after at most four initial terms.

The assertion that every B gap sequence is eventually periodic is
equivalent to NoWild and remains open.

## Transfer to A

Suppose A^j(n)=m odd with n>0 and j≥4. Choose k with n+m<2^k.
Then r=B^j(2^k−n) gives m+r=2^(k+j) by reflection. It is odd
and ready. Every B iterate of r is positive by the forced parity
pattern. Reflection now gives all the A values explicitly,

    A^(j+i)(n) = 2^(k+j+i) − B^i(r).

Subtracting twice each term from its successor gives the B gap at
the matching point. In particular the universal six gaps hold with
the opposite sign convention on A. This is a result on iteration of
A. The initial evaluation of A itself still has the open totality
problem with the known stops.

## Checks

* [TriAfter](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriAfter.lean) and [TriAfterAll](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriAfterAll.lean) prove
  the run rules, image_pred and all_parity.
* [TriAfterPhase](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriAfterPhase.lean) proves reach. [TriAfterGaps](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriAfterGaps.lean)
  checks the smallest examples in the kernel and proves both
  residue transitions, universal and the two six-step jumps.
* [TriAfterPeriod](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriAfterPeriod.lean) gives finite_test, all_periodic
  and no_wild_iff. [TriAfterCycle](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriAfterCycle.lean) proves cycle_iff.
* [TriAfterMirror](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriAfterMirror.lean) proves continuation and alwaysA.
* [check_after.py](../checks/check_after.py) independently evaluates B through
  16384 and A through 8192, taking odd terms at indices 4 to 13 and
  verifying 36 further iterations. See [the log](../checks/after.log).

    bash check-lean.sh
    python3 check_after.py

[Positive rational cycles](TriFraction.md) classify all periodic
B gap sequences, preserving the least period. Exactly one cycle
contains odd numerators. A q-step numerical return on T19 certifies
a cycle if the odd part of its increment is below 2^q.
