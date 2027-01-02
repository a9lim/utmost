# One finite machine for bounded gaps of T19 and M7

[Overview](../README.md) · Run commands from [checks](../checks/).

Take the partial arithmetic map [A](T19Double.md) and its total
reflection [B](M7Double.md). For A record A(x)−2x on numerical
answers only. For B record 2x−B(x), including a zero return.
Fix D=2^L with L≥1.

**There is one finite computation for both maps using states
0 through 3D−1.** It reports the exact gaps below D and the parity
at each input up to and including the first failed test. For B,
failure means a gap at least D. For A, a stop or a missing answer
also fails. It never has to resolve an unbounded A computation.

In particular for each d<D the following two languages are regular.

* In M7 tape coordinates read the unsigned input m, low bit first.
  Keep words for which the B gaps never exceed d.
* In T19 coordinates read the unsigned input plus one, n.
  Keep words on which A can be iterated forever with every gap ≤d.

Every infinite sequence of such gaps on A occurs on B with all
values positive and conversely. Every such sequence occurs already
for **1≤n≤2D** on A and **D≤m<3D** on B. In fact there are at most
D sequences, since equal low L bits on B determine all gaps among
successful positive runs. No upper bound on the actual inputs
is assumed.

## States and transitions

Define τ(0)=0. For a positive t put τ(t)=1 when the number of
factors of two in t is even and τ(t)=2 when it is odd. Start at

    B    m=r+Dt,      0≤r<D        state r+D τ(t)
    A    n=Dt−r,      0≤r<D        state r+D τ(t).

On either side call B on the state, read its gap, and stop if
the bound is exceeded. Otherwise take the B starting state of the
result and repeat. In the first row the state detects a zero exactly.
In the second row it always stays at least D until failure. Besides
repetition of a state, one can use the general
[D+27 step test](TriAfter.md) to certify all future gaps ≤d.

For B the suffix test after L bits looks for the first 1 and counts
the preceding zeros modulo two. For A it looks for the first 0 and
counts preceding ones modulo two. Supply an implicit 0 beyond the end.
The A formula uses the unsigned value **plus one**, even with high
zero padding. These descriptions also yield the regular languages
for any Boolean test of the compressed initial state.

### Proof of one step

Suppose first B(r)>0. Then all suffixes give the same gap
by [truncation](TriGap.md). If B(r)=0 and t>0, write
t=2^h(2u+1). A gap below D forces a successful return already
on r+2^(L+h), by truncation. By the [single-bit rule](TriSeed.md)
the gap is 2r+s with s positive. The allowable parity of L+h
is fixed. Since s<D, every position of this parity at least L
works. All longer extensions still give this same gap. This proves
exactness of the test based on τ(t), including when it fails.

For a small gap g the next value is 2Dt+2r−g. Its high quotient
is one of 2t−1, 2t, 2t+1. Either odd case has type 1, and doubling
interchanges types 1 and 2, fixing 0. So the compressed state
determines the next state exactly.

For A, reflect n in a power D·2^j large enough that m=D·2^j−n≥D.
The high quotient 2^j−t of m has the same type as t. A numerical
step of gap g<D is equivalent to that same B gap on m, by
[reflection](M7Double.md). The new reflected value stays at least D.
This proves the assertion at the next step too.

To realize a positive B profile using a high type, if m<D add D.
Truncation preserves all the gaps because the original orbit never
reaches zero. The high representatives r+D and r+2D correspond
to A on D−r and 2D−r respectively. Uniqueness for a fixed r
follows by iterating gap_unique in [TriGapUnique](../../../../lean/Decidability/M4N2/Gliders/T19M7/Gaps/TriGapUnique.lean).

## Counting programs

For each even low residue and each positive tail type, the census
below classifies the M7 execution until an odd term, an infinite
even orbit within the bound, or a gap at least D. An odd input
to a step counts as a halt before inspecting that step's gap.
A repeated positive state with only even terms gives infinite
restarts. The unresolved category has no implication about later
behavior.

Take a uniformly chosen binary program w of length tending to infinity
in the physical start A on 1[1] complement(w). Equivalently take a
uniform even integer below a growing power of two. The limiting
weights of the two positive tail types are 2/3 and 1/3 for each low
residue. The zero tail has limiting weight zero. These are exact
counts with denominator 3D/2, in the limit.

| L | Halt | Infinite restarts | Unresolved | Denominator |
|---:|---:|---:|---:|---:|
| 12 | 5,084 | 0 | 1,060 | 6,144 |
| 14 | 20,620 | 16 | 3,940 | 24,576 |
| 18 | 338,676 | 584 | 53,956 | 393,216 |
| 22 | 5,527,072 | 15,288 | 749,096 | 6,291,456 |
| 26 | 89,896,776 | 334,132 | 10,432,388 | 100,663,296 |

The last row certifies **89.3044% halting** and **0.3319% live**
with **10.3636% unresolved**. It does not give the true limiting
frequency of halting. For every finite length with j high bits,
among 1,…,2^j there are (2^(j+1)+(−1)^j)/3 of type 1, and all
others are type 2. Use these counts for A. For B replace the last
entry, of type 1+j mod 2, by a zero. This also accounts for sweeps.

## Verification

* [TriBandGap](../../../../lean/Decidability/M4N2/Gliders/T19M7/Windows/TriBandGap.lean) and [TriBandStep](../../../../lean/Decidability/M4N2/Gliders/T19M7/Windows/TriBandStep.lean)
  prove compression, exact propagation, the first failure and
  the test on B. [TriBandMirror](../../../../lean/Decidability/M4N2/Gliders/T19M7/Windows/TriBandMirror.lean) and
  [TriBandAll](../../../../lean/Decidability/M4N2/Gliders/T19M7/Windows/TriBandAll.lean) prove the signed coordinates, the
  actual A evaluations on each successful run and eventual periodicity.
* [TriBandRun](../../../../lean/Decidability/M4N2/Gliders/T19M7/Windows/TriBandRun.lean) gives executable runA and runB,
  [TriBandWords](../../../../lean/Decidability/M4N2/Gliders/T19M7/Windows/TriBandWords.lean) the regular expressions,
  [TriBandUnique](../../../../lean/Decidability/M4N2/Gliders/T19M7/Windows/TriBandUnique.lean) the shared set of sequences
  and [TriBandCount](../../../../lean/Decidability/M4N2/Gliders/T19M7/Windows/TriBandCount.lean) the exact finite weights.
* The counts are separate C++ computations. [band_count.cpp](../checks/band_count.cpp)
  uses B. [band_mirror.cpp](../checks/band_mirror.cpp) independently uses
  saturated T19 gaps only and counts the two positive types.
  Both continue past odd values to check the arithmetic classification.
  In the [B log](../checks/band_count.log) and [A log](../checks/band_mirror.log),
  large and zero indicate no earlier odd value, odd_large and
  odd_zero indicate one. Six counts cycles containing odd terms.
  Live and odd_live are eventually even with no previous odd or
  at least one previous odd respectively.
* [check_band.py](../checks/check_band.py) compares all rows, validates
  1,048,576 individual comparisons with A and B, and checks
  long suffixes and all three bands through D=4096 by uncompressed
  arithmetic. See [check-band.log](../checks/check-band.log).

    bash check-lean.sh
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror band_count.cpp -o band_count
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror band_mirror.cpp -o band_mirror
    ./band_count 26 > band_count.log
    ./band_mirror 26 > band_mirror.log
    python3 check_band.py
