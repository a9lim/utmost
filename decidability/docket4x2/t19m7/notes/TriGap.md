# Which M7 programs use bounded trit arguments?

Use the [arithmetic](M7Double.md) and [program](TriJoint.md)
coordinates of M7. Write n₀ = n, nᵢ₊₁ = B(nᵢ), and

    g(n) = 2n − B(n).

The gap g is positive at every positive argument. Call the orbit
live if all nᵢ are positive even. This is the case of infinitely many
restarts. An odd number halts the machine, and zero means a sweep.

**On a live orbit the following conditions are equivalent.**

* The widths of all trit arguments H+ ever entered are bounded.
* The gaps g(nᵢ) are bounded.
* The sequence of gaps is eventually periodic.
* There is a fixed L such that truncating to the low L bits after
  every step, starting with n mod 2^L, gives a live orbit.
* There are i, L and q>0 such that r = nᵢ mod 2^L is positive,
  r through B^(q−1)(r) are even, and B^q(r) mod 2^L = r.

The last condition is a finite witness. L need not be the bit length
of nᵢ. In the fourth condition the bound on actual trit widths is
**exactly L−1** in the sense that the test at L succeeds iff all
widths are at most L−1. The pending binary program may grow forever.

[TriWindow](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriWindow.lean), [TriClip](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriClip.lean),
[TriClipCheck](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriClipCheck.lean) and [TriGapCycle](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriGapCycle.lean)
prove keeps_iff, safe_iff, testClip_program, bounded_iff, periodic_iff
and renewal_iff. The equivalences hold at all sizes with no search
hypotheses. The [finite M7 search](TriDrift.md) further identifies the
eventual behavior of all programs passing the test through L = 48.

## A truncation identity

For **every** input, including a failed return, and every j, set
r = n mod 2^L. For L ≥ 1 we have

    B^j(r) = max(0, B^j(n) − 2^j (n−r)).
    g(r)   = min(g(n), 2r).

To drop just the top set bit, compare the two reflections of the same
A argument x = 2^k − r in 2^k and 2^(k+1), with 0 ≤ r < 2^k.
They give B(r) = max(0, B(2^k+r) − 2^(k+1)). Strip all the high bits
for j = 1. If B(r) is positive, it gives the low L+1 bits of B(n).
If B(r) is zero, later answers remain zero and B(y) ≤ 2y suffices.
See top, truncate and truncate_nth in [TriTruncate](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriTruncate.lean).

Consequently a live orbit passes the fixed L test iff at every time

    g(nᵢ) < 2 (nᵢ mod 2^L).

This is safe_gaps. In particular g stays below 2^(L+1). The test only
needs 2^(L−1) consecutive positive even values of the truncated map.
There are 2^(L−1)−1 possible states of this form. testClip uses early
exit at a fixed point as well.

## Why this is the exact width test

Write n as twice the unsigned value of complement(w), first bit low.
Truncation to L bits takes the first m = L−1 bits of w. Let a restart
be a successful prefix call producing 1v with the first 1 removed.
When a prefix suffices for a restart, adding a suffix to the input
adds the same suffix to the output.

Suppose a live program never enters an argument wider than m. If its
first m bits fail to return, they reach a data state of score at least
m+2 when they contain a zero. To continue forever, some later tick
from N(x) must enter a call. Even the earliest possible such call
would have width at least m+1. With only ones the prefix can instead
have score m+1. In that case the only way to avoid an increase before
the call is to call on all-zero data, which hits. Both cases are
impossible. The same bound transfers over a restart. The marker at
each restart and the program with its leading header read reach
exactly the same state.

Conversely, if the first m bits always suffice, use the trace on
that prefix up to the marker for the next restart. The total there
is at most m+2. Before reaching it the total can only increase.
Every entered call has at least one pending bit and contributes one
unit in addition to its trit width. Thus the width is at most m.
Appending the unused suffix preserves that trace, so the argument
can be repeated from the next marker.

The finite witness in the last condition comes from a repeated
truncated state. In the other direction it gives a repeating binary
prefix with q new bits per lap. [TriGap](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriGap.lean) proves that a
width bound then holds on the whole suffix cylinder. The finite
transient only adds finitely many calls.

## Why bounded gaps suffice

Here is the useful uniqueness statement from
[TriGapUnique](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriGapUnique.lean). If x and y agree mod 2^L, B(x)
and B(y) are positive, and both gaps are below 2^L, **the gaps must
be equal**. Use the recurrences with E denoting even 2-adic valuation.

    g(2x+1) = 2g(x)+2
    g(2x)   = 1                      for x in E
    g(4x)   = 4g(x)+2g(B(x))         for x in E

Arguments in different even cases must agree with zero mod 2^L.
The last case would then give a gap of at least 2^L. In matching
nested cases, apply induction first to the two quarter inputs at
L−2, then to their images at L−1. The latter agree to that precision
because the first gaps agree. Thus every step with small gaps adds
one bit of agreement to the next pair of inputs.

Now suppose g(nᵢ) ≤ d < 2^L on a live orbit. Two values at i and i+q
agree mod 2^L for some q>0 and i+q ≤ 2^(L−1). All later pairs with
that separation have equal gaps. This gives eventual periodicity.
The converse follows by taking a maximum over the initial part and
one period.

For the width bound put D = 2^(L+q), Q = 2^q. From time i+q on,
x = nₜ and y = nₜ₊q agree mod D. Summing the gap bounds gives

    Qx − D < Qx − (Q−1)d ≤ y < Qx.

Let r = x mod D. If B(r)=0 then y ≤ Q(x−r). As Q(x−r) is a multiple
of D and y has residue r, this forces y ≤ Q(x−r) + r − D unless
r=0 and y=Qx. Both alternatives contradict the displayed bounds.
Thus each such prefix suffices, and taking more bits covers the
finite transient. In Lean, Bounded.safe gives the explicit width
bound max(k,L−1) + 2^(L−1) for n < 2^k.

This leaves two separate possibilities beyond the known M7 family.
Another bounded recursion would give a finite periodic certificate.
A live orbit evading every such certificate must have unbounded gaps
and must call on arbitrarily wide trit data.

## Certifying a gap bound without knowing a period

Take D = 2^L with L≥1. **D consecutive successful even inputs with
all D gaps below D force the entire future to be live with gaps below
D.** More generally, if all those gaps are at most d<D, the same d
bounds all future gaps. The last output only needs to be positive.
See block_iff in [TriGapPump](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriGapPump.lean).

Here is a shorter certificate useful in practice. For q>0 suppose
the first q inputs from x>0 are even and y=B^q(x). Check

    y ≡ x mod D,        2^q x < y + D.

Then the orbit is live and the gaps repeat from the start with
period q. Write r=x mod D. The two inequalities from the truncation
argument give B^q(r)>0. It agrees with r modulo D, so the repeating
prefix proves liveness. Both x and y extend the same live prefix.
Thus all their future gaps agree by the truncation identity.

For the D-step test find two matching residues at positions i and
i+q with i+q≤D/2, using evenness. The q-step blocks starting at those
positions have identical gaps by gap uniqueness. So positions i+q
and i+2q agree modulo 2^q D. The total deficit over that second block
is at most (2^q−1)d < 2^q D. This is the shorter certificate with
modulus 2^q D. The period is made up of gaps already observed.

## Decision procedure and the remaining inputs

[TriGapDecision](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriGapDecision.lean) implements the doubling test.
Inspect D=2,4,8,… steps on the original input. An odd term proves
halting and a zero before one proves nonhalting. A whole block as
above proves nonhalting too. For any one input **the procedure runs
forever iff the orbit is live with unbounded gaps**. Write Wild for
this case. Every block of D consecutive steps of a Wild orbit has a
gap at least D, at every such scale. See wild_iff and Wild.high.
Under the hypothesis that every input passes some test, solve gives
a halting decider, lifted by decided to arbitrary states and tapes
on the original M7. This hypothesis is equivalent to NoWild, which
is open.

It suffices to check NoWild on a much smaller family of inputs.
Take a successful [T19 history](TriOnline.md) Y(x) and use as the
M7 binary program

    1^j Y(x) 0^d          for j,d ≥ 0.

For **each** live input there is such a live program whose entire
gap sequence agrees with a suffix of the original gap sequence.
So any counterexample has one on these programs. To see it, the
[seed lemma](TriSeedSearch.md) gives a live low-bit prefix r with
r+s=2^k and s in the [distance language](TriSeed.md). A pure power
s is impossible by reflection. T19 on s would either stop or give
an odd answer. Thus s is a shifted history and expanding the binary
digits gives the claim. See suffix_gap and wild_reduction in
[TriSeedWild](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedWild.lean).

[Two unary prefixes](TriTimer.md) simulate any given number of M7
restarts by two first returns on the same suffix. They determine
halt, sweep or the exact remaining word.

[A single unary prefix](TriTimerOne.md) now suffices. For fixed
starting word w, the language of [surviving outputs](TriInsert.md)
is regular exactly when the gap procedure finishes. A single block
inserted between two restart words certifies bounded repetition.

[Any odd term at index four or later](TriAfter.md) forces an infinite
arithmetic continuation with a universal six-gap cycle, on both
A and B. All positive cycles of B are even throughout. The finite
test for a prescribed gap bound now covers every natural input.

[The three suffix types](TriBandGap.md) give a single finite graph
for all inputs at a prescribed gap bound. The same graph covers
the reflected partial map A. Both binary languages are regular.

[Positive rational cycles](TriFraction.md) classify all periodic
B gap sequences, preserving the least period. Exactly one cycle
contains odd numerators. A q-step numerical return on T19 certifies
a cycle if the odd part of its increment is below 2^q.
