# M7 cycles that can leave arbitrary bits pending

[Overview](../README.md) · Run commands from [checks](../checks/).

For M7 use the [trit interpreter H+](TriJoint.md) and its total
[arithmetic rule B](M7Double.md). There are three different finite
search conclusions.

* All positive even B cycles **contained below 2^50** are the 19
  known fixed points. See [TriPeriod](TriPeriod.md).
* All positive even cycles of **B reduced mod 2^48 at every step**
  are the 18 known fixed points below 2^48. There is no period limit.
* Suppose n has L bits, n through B^(q−1)(n) are even, q>0 and
  B^q(n) mod 2^L = n. If L+q ≤ 49 then n is a known fixed point.

The last two results use the larger search here. They allow bits
other than zero to be emitted on the high end of the number. The
fixed points are rⱼ = 3 · 2^(12+2j) − 1092 starting at j=0.
For the 48-bit test, every positive even orbit of the truncated map
eventually reaches some rⱼ. At that time the **full** orbit reaches

    rⱼ + 2^48 k,   rⱼ + 2^48 · 2k,   rⱼ + 2^48 · 4k,   …

for some k ≥ 0. Thus the bound applies also to infinitely many full
orbits growing to infinity. [TriGap](TriGap.md) characterizes exactly
which programs are covered as the bit bound increases.

## Renewal on a prefix

A successful restart on a binary program w returns 1v and continues
at v, with length(v)=length(w)+1. Write W(w,p) if length(p) such
restarts send w to wp. In arithmetic use n = twice the value of the
complement of w, read low bit first, L = length(w)+1 and q = length(p).

For n>0 there exists such a p of length q iff the first q inputs are
even and B^q(n) mod 2^L = n. Each t ≥ 0 then satisfies

    B^q(n + 2^L t) = n + 2^L (value(complement(p)) + 2^q t).

For q>0 every such starting value gives infinitely many restarts.
See low_iff and cylinder in [TriLow](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriLow.lean), using Writes.affine
and Writes.forever in [TriDrift](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriDrift.lean).

## All dependencies

Here are the edges out of a trit argument. A label gives the number
of pending bits added. Include the first calls even when the second
call exists.

| Parent | Child | Label | Condition |
| --- | --- | ---: | --- |
| 0x | x | 2 | Always |
| 1x | x | 2 | Always |
| 0x | 1y | 0 | H+(x) = N(y) |
| 1x | y | 1 | H+(x) = D(y) |

The zero edge groups a visit to H+(y) with 10 pending into a visit
to H+(1y). A positive edge always ends at an actual call. A cycle
must have a positive edge, so rotate to place it last. Now H+(X)
returns to H+(X) with q extra pending instructions. Cutting the
trace at a marker yields W(w,p) with length(p) = q.

Conversely, W(w,p) with q>0 gives a marker of the form
(H+(2 0^j),s) revisited with s replaced by sp. Remove equal final
bits and rotate p until the final 0 of the initial program becomes
a 1. That tick, performed in N(x), calls H+(x) and leaves a turn.
Cutting there gives a repeat of H+(x) with a rotation of p pending.
The chain of active calls recovers a dependency cycle of total label
q. See [TriPump](../../../../lean/Decidability/M4N2/Gliders/T19M7/Cycles/TriPump.lean) and writes_iff in TriDrift.

## Bounds used for the last two conclusions

For W(w,p), a marker can already be chosen at w. Up to the next visit
its total never exceeds length(w)+q+1. No call reached from the marker
can have an empty pending program. From the next visit on, p remains
untouched below the active computation. Removing it puts us back in
the same situation with a shorter pending program. Every actual
argument thus has width less than length(w)+q. Allow two more units
for a grouped visit. A self-edge can only be the last row of the
table, so all q pending bits must be turns, and the number returns
exactly. All its intermediate values have fewer than L+q+1 bits
since B(x)<2x. See [TriLimitDrift](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriLimitDrift.lean) and
low_classify in [TriSmallDrift](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriSmallDrift.lean).

For an L-bit truncated cycle, start at a member r below 2^L.
The actual calls have width at most L−1 by the exact test in
[TriWindow](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriWindow.lean) and [TriClip](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriClip.lean). This
bound also survives stripping common suffix bits at the cut.
The dependency cycle now fits in width L+1 regardless of q.
If it has only self-edges the real orbit is periodic. On a
successful truncated orbit, an actual value at least 2^L would
increase strictly forever. Thus all phases are below 2^L.
See Safe.classify in [TriClipLoop](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriClipLoop.lean) and
Safe.drift in [TriClipCheck](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriClipCheck.lean).

## Reproducing the search

The reductions above are in Lean. The large enumerations are
**external**. [TriChoice](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriChoice.lean) proves how to look for
cycles with maximum width W. An edge entering a maximum must be in
one of the last two rows. Evaluate the first call with a score limit
of W. If a second child fits, the first has returned, so cannot be
on a cycle. Otherwise follow the first child. A terminal result can
stop the walk. Neither an unbounded evaluation nor an oracle for H+
is needed.

[lapall.cpp](../checks/lapall.cpp) builds an input leftwards from its first
2 using [recursive calls](../checks/lap_eval.hpp). It breaks ties at maxima
by the packed trit integer. [lapallstep.cpp](../checks/lapallstep.cpp) builds
rightwards using [negative steps](../checks/down_vm.hpp) until a data prefix
or suspension, then [positive steps](../checks/lap_vm.hpp) with a spill cutoff.
It checks all ties. Repeated states during a walk are recognized
using checkpoints at powers of two. Both programs abort on exceeding
the emergency walk limit. The longest observed walk took 65 steps.

    bash check-lean.sh
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror lapall.cpp -o lapall
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror lapallstep.cpp -o lapallstep
    ./lapall 49 >lapall49.log
    ./lapallstep 49 >lapallstep49.log
    python3 check_all.py

[First log](../checks/lapall49.log), [second log](../checks/lapallstep49.log) and
[comparison](../checks/check_all.log) give the same **233,677,208** candidates
through width 49, with 3,840,899,705 and 3,847,746,808 walk steps
respectively. The only cycles are single calls at 1 0^j 10102 for
0 ≤ j ≤ 18. [check_all.py](../checks/check_all.py) also visits both children
of the explicit graph through width 24 and checks the boundary
projection on short inputs.
