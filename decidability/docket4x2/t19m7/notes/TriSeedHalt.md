# Two optimal M7 tests for an ordinary return

Use [M7 program coordinates](T19Sister.md). For a binary word w,
let M(w) mean that M7, started in A on 1[1] complement(w), halts.
Let P be the finite first return on w, with no implicit blanks.

    P(w) succeeds   iff   M(w) or M(101w)
                    iff   M(11w) or M(101w).

In physical tape coordinates the extra prefix 101 is 010 after the
bracketed cell. Both statements are exact for arbitrary binary w,
including the empty word. In a positive case one of each pair halts
within two returns, so it is enough to observe one restart.

For **T19** the same pairs apply with appended blanks.

    J(w) returns within k extra blanks
       iff  M(w 0^k) or M(101w 0^k).

Consequently J(w) has an ordinary answer iff some k makes one of those
two machines halt. The minimum successful k is the exact blank cost.
The choice of k is unbounded. For trit input use the single bit in
[TriSeed](TriSeed.md) instead of appending k program zeros.

## Why these prefixes work

Write n for twice the little-endian value of complement(w).
A positive B(n) means P(w) succeeds. An odd iterate halts M7.
For t=B(n), the other test starts at 8n+4 and

    B(8n+4) = 2 B(2t).

If t=0 both runs sweep. If t has odd 2-adic valuation then B(t)=2t−1
is odd. Otherwise t is positive of even valuation, so B(8n+4)=2(4t−1)
has odd valuation. One more evaluation gives an odd result. In the
first case the alternative 11w works too. Its start is 4n. If n has
odd valuation then B(4n) is odd. Otherwise B(4n)=2 B(t) has odd
valuation. Conversely a failed word also fails under 11.

See [TriSeedHalt](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedHalt.lean) for soon, any_word, budget and
unbounded, and [TriSeedSharp](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedSharp.lean) for doubleOr.

## Why one prefix cannot work

No single fixed word p of any length can satisfy either identity
for all w.

    P(w) succeeds   iff   M(pw)
    J(w) succeeds   iff   some k gives M(pw 0^k).

For the first identity test ε, 0, A=1010 and B=100101010. The three
nonempty words all have a first return. The [joint interpreter](TriJoint.md)
must finish reading p to accept p0. It cannot reach hit on p since
P(ε) fails. It cannot end at D(x) either, because 0 there just changes
the data. That leaves N(x).

From N(x), A calls H+(1 q(x)) and turns the result. If q(x) starts
with 2, this ends in D. From N(x), B calls H+(110 q²(x)) and turns
the result. If q²(x) starts with 2, this ends in N. At least one of
these obstructions applies for every x. Indeed q(x) starts with 2
if x starts with 1. In every other case q(x) starts with 1, including
q(ε)=1 on M7.

For the second identity, p cannot halt by itself, since J(1) fails
and an already reached hit persists on extension. The success of
J(ε) requires acceptance on p followed by some number of zeros.
This again forces N(x). Now test A and B1. The additional turn on B
leaves D in its obstructed case. Both obstructions therefore persist
through any number of extra ticks.

[TriSeedSharp](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedSharp.lean) proves impossible, and
[TriSeedPad](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedPad.lean) proves impossible_pad.

## Optimality among all families using at most three prefix bits

All the working families in either problem are exactly

    {ε,101},    {11,101},    {ε,11,101}.

For soundness the inputs ε, 10 and 1001010 rule out every prefix
through three bits except ε, 11 and 101. For unbounded padding replace
ε by 1. Neither ε nor 11 works on B in the first problem or on B1 in
the second. The prefix 101 fails on A. The theorems all_short and
short_pad check the classification, with the finite tests evaluated
by Lean's kernel.

This rules out a single **fixed prefix** for these disjunctions.
Other ways to transform a word before testing M7 remain possible.
The older [paired marker construction](T19Relay.md) also controls the
specific returned prefix and works inside a particular common family.

[Two unary prefixes](TriTimer.md) simulate any given number of M7
restarts by two first returns on the same suffix. They determine
halt, sweep or the exact remaining word.
