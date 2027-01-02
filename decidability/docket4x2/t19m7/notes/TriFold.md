# Finding a repeated trit call on M7

[Overview](../README.md) · Run commands from [checks](../checks/).

Use the [joint interpreter](TriJoint.md), writing H− for T19 and H+
for M7. Width counts a 0 or 1 as two units and a 2 as three. A data
answer D(x) has score |x|, and N(x) has score |x|+1.

## Counting pending bits

Put a directed edge from a call to each of its immediate recursive
calls. Label it with the number of bits the parent leaves pending.

| Parent | When | Child | Pending bits | Cost |
| --- | --- | --- | --- | --- |
| 0x | always | x | 00 | 2 |
| 1x | always | x | 10 | 2 |
| 0x | H+(x) = N(y) | 1y | empty | 0 |
| 1x | H+(x) = D(y) | y | 1 | 1 |

The zero-cost row groups a call to y followed by 10 as a call to 1y.
A parent has a finite answer (including hit) exactly when this relation
is well-founded below it. A positive-cost cycle rules out every finite
answer, by [TriEdge.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriEdge.lean).

An individual **path query** is decidable. Given x,m,z, does a path of
total cost m lead from x to z? Each edge of cost j satisfies
|parent| ≤ |child|+j. In particular every intermediate argument on a
candidate path fits in width |z|+m. Searching for the second child may
appear to require solving arbitrary H+ calls. But every data answer of
score at most L has a derivation of depth at most 2L+2. Prune evaluation
there and keep only data answers. Zero-cost edges always go from a 0
to a 1, so at most 2m+1 edges need be tried per path. See
[TriCapped.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriCapped.lean), especially sufficient and check_iff.
This leaves the question of an unbounded search for a cycle open.

## One pending turn

Every cycle of cost one has a rotation starting at 1x, of one of
the following two forms, collectively called Around(x).

    Direct   H+(x) = D(1x)
    Paired   H+(x) = D(0y)  and  H+(y) = N(x)

One can check these using only H−. Write pad(k) = q+^k(ε).

    pad(0)    = ε
    pad(2j+1) = 1 0^j
    pad(2j+2) = 2 0^j

If H−(x) gives data v, H+(x pad(k)) gives v with the suffix
pad(|x|+k+1−score(v)) appended, by [suffix propagation](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/TriSuffix.lean).
If H−(x) hits, any data answer from H+(x pad(k)) has score
**strictly greater than |x|+k+2**. The second assertion follows
by induction on the hit derivation. At the empty word, only a pad
beginning with 2 can give data, and the marker forces another carry
past the endpoint. See [TriLimit.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriLimit.lean), beyond and
decideLimited. A return this large cannot participate in Around.

Consequently [TriFold.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriFold.lean) gives an exact test. Compute
the following partial function with the total interpreter H−.

    Fold(x) = z   when H−(x) = D(1z)
             = z   when H−(x) = D(0y) and H−(y) = N(z)
    undefined     in all other cases

Always |z| < |x|. Then **Around(x) holds exactly when Fold(x) erases
the last nonzero trit and all trailing zeros**. In symbols, x is
z 1 0^j or z 2 0^j. The erased suffix is pad(k), k=|x|−|z|−1.

A defined Fold(x) rules out Around(xu) for every nonempty u. Indeed
extension would require xu = z q+^k(u), so q+^k would have to add k+1
units to the width of u. This requires at least one carry and u all
zeros. The output would then end in 1. See properFold and mismatch
in [TriClass.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriClass.lean).

## What the call does on longer data

If Fold(x)=z, for **either** endpoint the set of answers satisfies

    H(1 x u) = turn(H(1 z q^k(u)))        k = |x|−|z|−1.

This includes the possibility of no answer. For a solution of Around,
H−(1x) always hits. Otherwise the shorter H−(1z) would have a data
answer with the same tag by extension and the opposite tag by turn.
There is also a row identity for arbitrary solutions and arbitrary u.

    H(1 x 0 1^m u) = turn^(2m)(H(1 x 0 u))

On data this just prepends m zeros. See negativeHit, turnBack and asRow.
For Direct, leading zeros of x can be freely added or removed.
If x has at most three 1s before the first 2, the only Direct solutions
are **0^j 10102**. This includes arbitrary tails after the first 2
in the hypothesis. See strip0 and few in TriClass.lean.

## Finite search

[trifold.cpp](../checks/trifold.cpp) visits trit prefixes until the first Fold
answer or a permanently incompatible data tag. At D(0y) it switches
to computing H−(y) with the accumulated suffix carries. The
[independent version](../checks/fold_direct.cpp) evaluates H− from scratch
on packed trits and uses the same mathematical pruning criterion.

    c++ -O3 -std=c++20 trifold.cpp -o trifold
    c++ -O3 -std=c++20 fold_direct.cpp -o fold_direct
    ./trifold 22 > trifold22.log
    ./fold_direct 22 > fold_direct22.log
    cmp trifold22.log fold_direct22.log

Through length 22 the [first run](../checks/trifold22.log) visits 3,009,494,218
prefixes. Of the minimal Fold answers 7,934,732 use the first clause
and 844,140 the second. In only 208 cases is z even a prefix of x.
Exactly 18 close, one for each 0^j 10102 with 0 ≤ j ≤ 17. All are
Direct. The [independent run](../checks/fold_direct22.log) agrees byte for byte.
The enumeration is a separate calculation outside Lean.

[Rotating the cycle](TriRotate.md) gives the arithmetic meaning of
these tests and a bound on all possible new M7 fixed points.
