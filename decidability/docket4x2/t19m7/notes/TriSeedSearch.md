# All M7 orbits of gap below 2^48

[Overview](../README.md) · Run commands from [checks](../checks/).

Let nᵢ₊₁=B(nᵢ) and g(n)=2n−B(n). A live orbit has only positive
even terms. We checked the following statement for **every** initial
size, with no bound on the number of steps before a repeat.

If the orbit is live and all gaps are strictly below 2^48, there are
i≥0, 0≤j≤17 and a≥0 such that, for every t≥0,

    nᵢ₊ₜ = rⱼ + 2^(14+2j) · 2^t · a,    rⱼ = 3 · 2^(12+2j) − 1092.

These are precisely the known [drifting families](M7Double.md).
All later gaps equal rⱼ. For a=0 this is a fixed point. The conclusion
also applies if just a suffix has all gaps below the bound.

The mathematical reduction to two finite checks is in Lean. The large
enumerations ran outside Lean with two implementations. The statement
leaves open larger eventual gap bounds and live orbits with unbounded
gaps. The [width test](TriDrift.md) through 48 bits alone would not
give this result, since a gap can be small while the program needs
many high bits to make a positive return.

## Two finite tests suffice

Fix D=2^K. Let S be the set of [single-bit distances](TriSeed.md),
generated from 1 by s ↦ 2s and s ↦ 2A(s) for numerical T19 results.
Only s<D will be needed. Call a residue recognized at width L if for
some j with 14+2j≤L it is rⱼ modulo 2^(14+2j).

1. For 1≤L≤K and s in S with s<2^L, start at 2^L−s. Apply B, truncating
   to the low L bits after every step. Require that every live case
   reaches a recognized residue at width L.
2. For s in S with s<D, start at 2D−s. Apply B with no truncation.
   Require that every live case of gap below D reaches a recognized
   residue at width K.

The checks can discard a positive argument of odd 2-adic valuation.
Its next B output would be odd, also after truncation. Test 2 can
also discard any orbit as soon as one gap is at least D. Neither
check treats a timeout as a successful test.

For the first test assume the K-bit truncation is live and choose
the least L≤K for which this holds. At some time B fails on the low
L−1 bits but succeeds on the low L bits. Otherwise all the L−1 bit
steps would work. Thus the L-bit input needs its single highest bit
and the positive output is 2^L−s with s in S. Recognition on the
suffix carries to the full input by [truncation](TriGap.md).

For the second test suppose the full orbit is live with gaps below D
but K-bit truncation fails. Take the first failing residue u=nᵢ mod D.
Add just the next higher set bit of nᵢ to u. Since the gap is small,
this suffices for a positive return. If the bit is at position l,
the return is both 2^(l+1)−s and 2(u+2^l)−g(nᵢ). Thus

    g(nᵢ)=2u+s,     nᵢ₊₁ ≡ −s mod 2D,    s<D.

The low K+1 bits of nᵢ₊₁ therefore form 2D−s>D. This residue itself
has a live orbit with the same gaps. Indeed a q-step deficit is at
most (2^q−1)(D−1), strictly below 2^q(2D−s). Now apply test 2.

These are seed_visited, restrict_live and wide_seed in
[TriSeedClip](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedClip.lean), then covered and Found.drift in
[TriSeedRay](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedRay.lean). Without any width or gap bound we still
have live_seed in [TriSeedAll](../../../../lean/Decidability/M4N2/Gliders/T19M7/Seeds/TriSeedAll.lean). Every live orbit
eventually has a live low-bit prefix of the form 2^L−s with s in S.
The width of this prefix may have to grow with time.

## Implementations

[gap_direct.cpp](../checks/gap_direct.cpp) uses B. To generate a V child below
D, test B(D/4−s) for s<D/4. Reflection gives exactly 2A(s)=D−2B(D/4−s)
when this return is positive. Test 1 uses B modulo 2^L and test 2 uses
B on the full integer.

[gap_seeds.cpp](../checks/gap_seeds.cpp) uses only A. Calculate a positive
gap f(s)=A(s)−2s up to a strict bound, returning zero if no numerical
answer lies inside. For u of even valuation in the last two equations,

    f(2u−1)=2 f(u)+2       for all positive u with an answer
    f(2u)=1
    f(4u)=4 f(u)+2 f(A(u)).

The strict bounds on the recursive gaps decrease, so this procedure
terminates even if a full arithmetic call has no answer. In test 1
store a=2^L−n and require f(a)<2(2^L−a), then reduce A(a) modulo 2^L.
The residue 0 means the next clipped n is zero. In test 2 start a=s
and update a to A(a), requiring f(a)<D on every step. At step t the
complement is in 2^(K+1+t), by induction using f(a)<D. Thus the gap
and parity tests are exactly those for B. Recognize a ray by testing
whether a−1092 is 2^(12+2j) times a positive integer congruent to
1 modulo 4.

| K=48 | Generation paths | B or A steps | Max steps | Paths reaching a ray |
|---|---:|---:|---:|---:|
| Test 1 at L=48 | 970,692,222 | 728,738,914 | 15 | 55,247,863 |
| Test 2 | 970,692,222 | 728,642,920 | 15 | 55,240,655 |

Both implementations also run test 1 at every smaller L. Different
paths can generate the same seed. The two logs agree on every count
and maximum, including counts for each individual ray. A maximum-depth
witness need not be the same because the orders differ.

    bash check-lean.sh
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror gap_seeds.cpp -o gap_seeds
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror gap_direct.cpp -o gap_direct
    ./gap_seeds 48 >gapseeds48.log
    ./gap_direct 48 >gapdirect48.log
    python3 check_gap.py

The [audit script](../checks/check_gap.py) compares [the A log](../checks/gapseeds48.log)
with [the B log](../checks/gapdirect48.log). It reconstructs paths to each
maximum-depth witness by the finite inverse recursion, checks those
paths forward and repeats the tests on them. At 20 bits it enumerates
trit histories independently and checks every starting residue directly,
giving 982 live starts and four fixed points. See [check-gap.log](../checks/check-gap.log).
Both programs were also run at 20 bits under the undefined-behavior
sanitizer, followed by python3 check_gap.py 20 20.
