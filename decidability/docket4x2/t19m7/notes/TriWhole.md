# Keeping the whole output of the two-rule evaluator

[Overview](../README.md) · Run commands from [checks](../checks/).

Use just the finite operation [P](T19Sister.md) on supplied bits,
without fresh blanks. It is defined by two rules with failure on a
missing bit or failed subcall.

    P(1^(2r) 0 u)            = 0^(2r+2) 1 u
    P(1^(2r+1) 0^(s+1) 1 x) = 1 P^(r+1)(1^s P(x))

Start with an arbitrary finite word w. Keep **all** the bits returned
by each call. There are two different decision questions.

* **Front** asks if some P^i(w) begins with 0, including i=0.
  It is equivalent to halting of M7 from arbitrary states and tapes.
* **Dies** asks if some call fails. It is equivalent to reaching
  zero in the total arithmetic recursion [B](M7Double.md).

Both questions remain open. The events exclude one another since
P^k(0x)=0(01)^k x. A third outcome, **stable**, means every iterate
exists and starts with 1. This is possible, for example on
111000010001010, which just acquires two final ones each time.

## From M7 to a whole P orbit and back

Let m(x) be the unsigned value of the complement of x, low bit first.
For a word starting with 1, set n=m(x) and start the iteration on 1x.
Write n_i=B^i(n). Then

    Front(1x)  iff  some n_(2i+1) is odd
               iff  n₁ or n₃ is odd, or M7's arithmetic test Hits(n₄)
    Dies(1x)   iff  n₁ and n₃ are even and some B iterate of n₄ is zero.

Hits(y) means some iterate including y itself is odd. The empty
word fails immediately. A word beginning with 0 is already at Front.

For the converse, run actual M7 on 1[1] complement(w) and now take
n=2m(w). Its halting criterion is exactly

    B²(n) is odd   or   Front(11w).

The first disjunct matters. On w=1010 we have n=20, B(n)=22,
B²(n)=43. But P(111010)=10010101 and the next call fails. Another
example is n=54612, for which B²(n)=218411 is odd but the P loop
from 11w is stable.

To test B for reaching zero from arbitrary n, take x representing
the complement of B³(n) and ask Dies(1x).

### How it works

The quantity 2m(w) changes by T(y)=2B(y) on a whole P step. Failure
is represented by 0. For the input 1x this quantity starts at 4n.
If B(n) is even then T(4n)=4B²(n). Otherwise T(4n) is 2 mod 4, so
the output begins with 0 and stays in that branch forever. The
odd-indexed outputs of B thus detect the first transition to a
zero prefix. An odd term at index at least 4 makes every third
subsequent term odd by the [late parity theorem](TriAfter.md).
So it forces a later odd index too and rules out hitting zero.
This leaves just the two early odd indices for the failure test.
Shifting the B orbit forward by three guarantees that both indices
are late, giving the converse reduction for Dies.

## The exact relationship on infinite orbits

If w is stable, then P²(w)=11v for some v. M7 on v restarts forever,
and for every k≥0

    P^(k+2)(w) = 11 v_(2k),

where v_i is its actual restart word at index i. In fact on any
live program v we have P^k(11v)=11 v_(2k) from the start. In the
example 1010101011100, the first two powers are 100101101011100 and
11100000010100010. Waiting two steps can be necessary.

For M7 on an arbitrary w, infinite restarts are equivalent to
stability of 11w **and** P(11w) beginning with 11. The latter test
excludes the early odd term at index two. For another criterion on
all the powers see [the padding calculation](TriBuffer.md).

## Regularity is precisely the insertion test

Put L(w)={P^i(w) for all successful i}, including w. The following
are equivalent.

1. L(w) is regular.
2. Either some call fails, or L(w) contains two words uv and uzv
   for one nonempty block z.

In the insertion case let d be the difference of the two indices.
Then |z|=2d and **P^d(u)=uz**. Every suffix works. After this point
each residue class modulo d is a language of the form a z* v. A
nonregular L(w) contains no infinite regular sublanguage.

The pumping argument uses [truncation](TriGap.md). For L≥1 put
r=y mod 2^L. Then T^j(r)=max(0,T^j(y)−4^j(y−r)). Take L=1+|u|
at uv. The unchanged suffix v cancels and leaves the arithmetic
value of uz. If u has only ones, strict decrease of T(y) relative
to 4y gives a contradiction. So uz has positive value, and equality
of length and value proves the claim. In the other direction the
first two powers can be discarded when testing regularity. At a
live program the two leading ones can also be discarded when
testing for an insertion, so the [M7 insertion theorem](TriInsert.md)
applies.

More exactly, L(w) is **nonregular iff P²(w)=11v and v gives a
live M7 orbit with unbounded gaps**. Consequently

    Every individual L(w) is regular   iff   NoWild.

Under this proposition the gap search decides all M7 inputs. The
decider needs neither regular expressions as input nor a uniform
procedure producing them.

## Checks

* [TriWhole](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriWhole.lean) and [TriWholeReg](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriWholeReg.lean)
  prove truncate, insertion, regular and immune.
* [TriWholeLive](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriWholeLive.lean), [TriWholePair](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriWholePair.lean)
  and [TriWholeWild](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriWholeWild.lean) prove shift, sample,
  iff_live, the executable conditional decider, exceptional and
  equivalent.
* [TriWholeReach](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriWholeReach.lean) gives at_odd, accepts,
  decided and of_decided. [TriWholeZero](../../../../lean/Decidability/M4N2/Gliders/T19M7/Iteration/TriWholeZero.lean)
  gives dry_filter and both conversions of the decision procedure.
* [check_whole.py](../checks/check_whole.py) checks all words through length
  16 and the [19-restart input](T19Common.md). Among those 131,072
  tests it certifies 31,019 failures, 99,858 reaching a zero prefix
  and 195 stable words. It also checks 4,096 physical M7 runs and
  compares failure with B reaching zero through input 16383.
  See [the log](../checks/whole.log).

    bash check-lean.sh
    python3 check_whole.py
