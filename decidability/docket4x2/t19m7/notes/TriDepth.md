# Which T19 orbits admit finite loop certificates?

[Overview](../README.md) · Run commands from [checks](../checks/).

Use the [trit interpreter](TriJoint.md) with the T19 carry. Write x → y
if H(x) = D(y). Stop on hit or N. Keep following a leading 2 when
defining the orbit. Width counts a 0 or 1 as two and a 2 as three.

For any step from x, its **depth** is the least width of a prefix
u of x for which H(u) already returns D. A step on a leading 2
always has depth three, even on an indefinitely growing word.

## Main test

On **every infinite orbit**, the following statements are equivalent.

* Depths are bounded.
* At some visit with word ur, a nonempty sequence of steps sends the
  prefix u to us. The suffix s is allowed to be empty.
* Two observed words are equal, or two observed words are ur and usr
  in this order, with the width of s equal to the elapsed step count.
* The decrements n−f(n) along the [golden-ratio orbit](T19Gold.md)
  from the code of x are bounded.
* These decrements are eventually periodic.

There is also a regular language criterion below. None of these
conditions requires the full word to repeat. If the second test
succeeds, every extension of the input runs forever.

Dovetail simulation with a search for the second certificate. Return
yes on hit and no on N or a certificate. An executable version and
its correctness are [in Lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthDecision.lean). It gives a
decider on arbitrary states and finite tapes **if** every infinite
orbit has bounded depth. This hypothesis remains open. It is weaker
than asking for [settlement](TriSettled.md) in the sense that it also
allows new cycles and indefinitely growing prefixes that certify
nontermination.

Write *deep* for an infinite orbit of unbounded depth. If one exists,
then every later word and every extension of each of these words
starts a deep orbit. Such an orbit avoids a leading 2 forever. Any
deep orbit would defeat this particular search. Its existence alone
would leave universality open.

## Why the test is finite at a fixed depth

Let cut(k,x) take the shortest whole-trit prefix reaching width k, or
all of x when shorter. In the clipped orbit, cut at the start and
after every step. Once a prefix has given a D step it propagates to
every suffix. In fact for **j** steps u → … → v, the same steps on
ur end at v q^l(r), with l = |u|+j−|v| ≥ 0. See
[route_lift](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepth.lean).

To test for depth at most d keep k=d+1. If all steps so far have
depth at most d, the clipped orbit still has a prefix of each real
word, reaching width k or equal to that word. Indeed when clipping
has dropped data, the stored prefix has a nonempty suffix beyond
the part needed for a step. On any nonempty suffix r the width of
q^l(r) is at least |r|+l−1. Thus the stored width cannot shrink.
This proves the exact test in [TriDepthWalk](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthWalk.lean)
and [TriDepthFinite](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthFinite.lean).

The number C(k) of possible clipped words is at most

    C(0) = 1
    C(k+1) = 1 + 2 C(max(0,k−1)) + C(max(0,k−2)).

Checking the first C(d+1) steps for depth at most d suffices. A
repeated clipped state produces a prefix u → … → us. Conversely a
return in j steps on a prefix u bounds all subsequent depths by
|u|+j, since each step grows by at most one. Every stretch of C(d+1)
steps on a deep orbit must therefore include a step of depth >d.
See [TriDepthKey](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthKey.lean) and [TriDepthHigh](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthHigh.lean).

## Detecting the certificate on whole words

Suppose u returns to us in j>0 steps. If |s|=j, the rule on all
suffixes is ur → … → usr. If 0<|s|<j put l=j−|s|. The next round
on us gives us q^l(s). As soon as s contains a nonzero digit the
new block has width j. For s made of zeros the new block contains
a nonzero digit, so at most one extra round is needed. If s is empty,
u alone repeats. On a nonempty suffix the next round starts it with
a 1 or 2, and every two rounds thereafter insert j zeros directly
after that digit. See [TriDepthGrow](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthGrow.lean).

Conversely if ur becomes usr in |s|>0 steps, every step has maximum
growth. By [projection through the last nonzero digit](TriMinimal.md)
one can delete the last nonzero digit and following zeros at both
endpoints, retaining a path of the same length. Continue while r
contains a nonzero digit. If r is all zeros, one more projection
gives a prefix return since peeling the last nonzero digit preserves
prefix order. The proof in [TriDepthPeel](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthPeel.lean) applies
even to an insertion within a long, unchanged suffix.

## A language for each fixed input

For the word y at visit j, form

    y # .^l       l = |x|+j−|y|.

Use all visits, including the last if the orbit is finite. The language
is regular exactly when the search on x finishes. A finite orbit gives
a finite language. A literal cycle gives a ray of dot lengths at each
phase. An insertion gives a regular expression u (s)* v for each
phase, with constant l. Conversely a regular language with arbitrarily
long words contains two words differing by one nonempty insertion.
This follows directly by induction on regular expressions. The
separator forces that insertion to affect either the dots only
(a literal return) or the trits only (a maximum-growth insertion).
On a deep orbit even an infinite regular sublanguage is impossible.
See [TriDepthText](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthText.lean), [TriDepthPack](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthPack.lean)
and [TriDepthReg](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthReg.lean).

**No padding is necessary if we choose the last digit.** Let U(x)
be the ordinary set of trit words on the orbit, without any separator
or dots. Then

    the search on x finishes  iff  U(x1) or U(x2) is regular.

If x hits, at least one of x1,x2 hits. In the [history](TriOnline.md)
with k initial ones choose the digit on which q^k produces 1 followed
by zeros. If x exits at N or has a certificate, both extensions
inherit that outcome. Regularity of the ordinary words follows by
erasing the padding. For the other direction, a deep x remains deep
on any extension. Appending a suffix with a nonzero digit forces
maximum growth at every step. Even one insertion between two of
these ordinary words is impossible. No infinite regular sublanguage
can occur. See [TriDepthPlain](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthPlain.lean) and
[TriDepthErase](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthErase.lean).

Consequently each of the following **global** statements is equivalent
to completeness of the search.

1. For every x, U(x) is regular.
2. Every finite trit prefix has some extension y with U(y) finite or
   containing at least one insertion pair.

The second condition uses existence alone. No algorithm finding the
extension or giving a regular expression is needed.

## Scalar version

Use p(n)=floor(φn), q(n)=p(n+1)−1 and the scalar map G(n)=p(f(n)).
For a trit word x put N(x)=core(value x) as in [TriJoint](TriJoint.md).
Write δ(x)=N(x)−f(N(x)). The following laws hold for all trit x,z,
using standard Fibonacci numbers F₀=0,F₁=1.

    F_(|x|+4) < N(x) < F_(|x|+5)
    N(xz) = N(x) + q^(|x|+3)(value z)
    δ(x) = min(δ(xz), N(x)).

The second formula follows by q²(n)=q(n)+n. If H(x) gives data,
[the suffix law](TriJoint.md) adds the same term to the scalar output
as to the input. If H(x) hits, the output on xz is at most the added
term. Induct on the hit derivation using p(n)≤q(n).

For a continuing step, the determining prefix is exactly the first
prefix u with N(u)>δ(x). Thus a step of depth ≤d has δ(x)<F_(d+5),
and δ(x)≤F_(d+4) implies depth ≤d+2. The argument includes all
words, even empty ones, when making the cut. For **every** scalar
start n the decrements along G are bounded iff eventually periodic.
A prefix return gives periodicity because the scalar decrement is
independent of the unused suffix. On N exit the subsequent scalar
orbit has constant decrement 1. At a hit the scalar reaches 0.
Every scalar orbit enters one of these forms after one step.
See [TriDepthGold](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthGold.lean), [TriDepthScale](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthScale.lean)
and [TriDepthGaps](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthGaps.lean).

## How often a long prefix is necessary

For each j let D be the smallest possible maximum depth of j consecutive
D steps ending outside the leading-2 trap. Let D₊ require additionally
that the input eventually hits. These are **weighted widths**, whereas
[TriCylinder](TriCylinder.md) counts whole trits. The table gives bounds
for arbitrary finite inputs, including inputs much wider than 50.

| j | D | D₊ |
|---:|---:|---:|
| 1 | 7 | 7 |
| 2 | 9 | 9 |
| 3 | 19 | 23 |
| 4 | 24 | 25 |
| 5 | 31 | 32 |
| 6 | 35 | 35 |
| 7 | 47 | 48 |
| 8 | 48 to 51 | 48 to 51 |
| 9 | 48 to 53 | 48 to 105 |

In particular **every seven steps on an unsettled orbit require at
least one step of depth 48 or more**. For a finite hit this is sharp.
The word 1001200012202002210 has depths 11,9,24,45,11,48,11 before hit.
Allowing an eventual exit, 10012000121001111201 attains depth 47.

Here is why finite enumeration suffices. If j steps have depths at most
d, the same is true on cut(d+1,x), of width ≤d+3. Ending outside the
trap is preserved on taking this prefix, as is eventual hit. Moreover
if x is unsettled and every input through d+3 is settled, the prefix
**must** hit. It cannot reach a certified stop, as that would stop
the original word too. These are sample, sample_hit and unknown in
[TriDepthSample](../../../../lean/Decidability/M4N2/Gliders/T19M7/Depth/TriDepthSample.lean). Use the [settlement check through
50](TriSettled.md) and d=47 to get the seven-step bound above.

The two independent implementations agree exactly. On the prefix
tree, visit children of hits only. A non-hit in this search stops at
a fixed number of continuing steps on every extension. For each j
record the first prefix supporting j continuing steps. These depths
do not change on an extension. Thus no later extension can improve
the result for that j. For D₊ only record a prefix that hits.
[depth_scan.cpp](../checks/depth_scan.cpp) resumes the suspended computation,
evaluating depths on any candidate small enough to improve the bound.
[depth_verify.cpp](../checks/depth_verify.cpp) uses the direct recursive rules in
[downverify.cpp](../checks/downverify.cpp), starts each orbit from scratch, and
computes all candidate depths by binary search. The first seven rows
are sharp by the sampling bound. See the [first](../checks/depth50-min.log) and
[second](../checks/depth50-ver.log) logs and the [direct checks](../checks/check-depth.log).
The last upper bound uses the [ten-call input](TriOnline.md).

    bash check-lean.sh
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror depth_scan.cpp -o depth_scan
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror depth_verify.cpp -o depth_verify
    ./depth_scan 50 > depth50.log 2> depth50-min.log
    ./depth_verify 50 > depth50-ver.log
    python3 check_depth.py 50 26

The depth enumerations and numerical tables are external checks.
The Lean proofs of the reductions have no dependence on these numbers.

[Reflection at two consecutive Fibonacci numbers](TriFib.md) detects
bounded positive M7 returns with two total T19 evaluations. It also
gives a truncation law for arbitrary T19 scripts.
