# Constraints on a first T19 failure

Consider [the arithmetic recursion A](T19Double.md) with stops at
1 and 20. A missing result means there is no finite derivation of
either a number or a stop. See [TriSettled](TriSettled.md) for its
equivalence with the program problem.

## The arithmetic side

If there is any missing result, let N be the least such input.
[TriMinimal](../../../../lean/Decidability/M4N2/Gliders/T19M7/Settlement/TriMinimal.lean) proves

    N = 4r,    r in E,    A(r)=4p,    p≥r,    p in E.

Here E means a positive integer with even 2-adic valuation. Also
4p has a missing result, p is a numerical output of A, and r is
the **least preimage** of 4p. More generally, if any number of steps
x → y defined by A(x)=4y lead from s to r, then s≥r.

The first recursive argument is smaller except at 1, which already
has a stop. Thus failure must come from the second call. Its argument
is even. An even input with odd valuation would be a base case, so
the argument has to be 4p with p in E. Every even numerical output
can be halved to get another output. A smaller preimage of 4p would
give an earlier missing result by taking four times that preimage.
The same reasoning propagates back through any chain of arrows.
See First.arrow and First.noEarlier.

The least preimage condition survives the primary calls
2k−1 → k and 4k → k. Moreover at a half step k cannot be A(j) for
j in E. Otherwise A(4j)=2 A(k)=A(2k−1), with 4j < 2k−1. In
particular k cannot be 2^h (4a+1) for h≥1 and a in E. This follows
by starting with A(2a)=4a+1 and doubling the output repeatedly.
See LeastPre.half, LeastPre.quarter and LeastPre.gap.

In low-bit-first coordinates for r−1 this removes an initial 0
or an initial 11 until an odd run of ones reaches the base case.
At a removal of 0 the remaining prefix cannot be

    1^h 0^(2b) 1      h ≥ 1, b ≥ 1.

The restriction is on the primary path. It does not impose that
pattern exclusion at every position in a word.

## The trit side

Every trit input containing a nonzero digit has the form x T(j),
where T(2k)=1 0^k and T(2k+1)=2 0^k. Its suffix T(j) has width
j+2. Score D(y) by |y|, N(y) by |y|+1. A nominal data return on
X has score |X|+1. Here |·| is trit width.

If H−(x) returns data v, put d=|x|+1−score(v). Then both H− and
H+ on x T(j) give v with T(j+d) appended to its data. This return
is nominal. The reason is that a carry on T(j) always produces
T(j+1), independently of the boundary.

There is an exact converse. If H−(x) hits, a data return on x T(j)
has score **below** nominal on T19 and **above** nominal on M7.
On the latter a call may also fail to return. Thus the existence
of a nominal return on either boundary detects precisely a data
answer on the shorter T19 input. See hit_iff in
[TriBand](../../../../lean/Decidability/M4N2/Gliders/T19M7/Settlement/TriBand.lean).

Applying this at every step gives the following rule on both
boundaries. There are k successive nominal D steps from x T(j)
iff there are k successive D steps from x on T19. If the short
orbit ends at y, the long one ends at

    y T(j+|x|+k−|y|).

The lengths telescope. See lift_path, down_path and paths_iff.
This separates the part of an orbit shared by both boundaries
from the first occasion when a boundary can change the answer.
