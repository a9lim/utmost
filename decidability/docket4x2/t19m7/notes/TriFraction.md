# Periodic programs as positive rational cycles

[Overview](../README.md) · Run commands from [checks](../checks/).

For the arithmetic [M7 function B](M7Double.md), write nᵢ=Bⁱ(n) and
g(n)=2n−B(n). A period of gaps may involve drift in the values.
A small change of domain turns **every** periodic sequence of gaps
on a positive trajectory into an actual cycle, preserving the least
period. It also gives an exact test on [T19's A](T19Double.md).

## An increment test

Consider any q>0 numerical steps of A from m>0 to y. Remove all
factors of two from y−m. If the remaining odd number is **below 2^q**,
the increment certifies a periodic B gap sequence. All such sequences
occur this way. For the physical M7 loop require that every phase be
even, as detailed below.

Write y=m+Dt for a power of two D and 0<t<2^q. The test allows t to
be even too. Growth gives y>2^q m, hence m<D automatically. Put
b=2^q−1, n=D−m. By reflection

    B^q(n) = n + D(b−t),          0<n<D.

Thus all starts n+Dh have the same repeating gaps from the first
step. Reversing this calculation turns any such low-bit return into
a short increment. The case t=b is an exact B cycle. For period one
the increment must be a power of two. For period two its odd part
must be 1 or 3.

For example, A(5188)=21572, with difference 16384, gives B(11196)=11196.
Also A⁶(1093)=214085, with difference 52·4096 and odd part 13. This
gives B⁶(3003)=48059, with difference 11·4096. That orbit includes
odd numbers and belongs to the arithmetic extension past halting.

## Rational coordinates

Use nonnegative rationals with odd denominator b. Evaluate by keeping b
fixed and updating the numerator x to R(b,x). All subtractions below
truncate at zero. The valuation is the number of factors of two.

| x | R(b,x) |
|---|---|
| 0 | 0 |
| odd | 2 R(b,(x−b)/2) |
| odd valuation | 2x−b |
| positive even valuation at least 2 | 2 R(b,R(b,x/4)) |

The strict bound R(b,x)<2x for x>0 proves totality. Rescaling by any
positive odd factor rescales the result by that factor. On integers
this function is B.

**Integer prefixes.** Fix D=2^k, 0≤n<D and x≡bn modulo D. The two
inputs n and x/b have the same low k bits. Write xᵢ=Rⁱ(b,x). For
every i, compare the smaller input with the larger one by

    x ≤ bn       xᵢ = max(0, b nᵢ − 2ⁱ(bn−x))
    x ≥ bn       b nᵢ = max(0, xᵢ − 2ⁱ(x−bn)).

In particular no bound x<D on the numerator is required. Until the
smaller one reaches zero the gaps and parities agree. To prove this,
first truncate high multiples of D from a numerator below a fixed odd
denominator, by induction in the recursion. Then choose a common
longer integer prefix and truncate twice. For any x,b one can take
D>x and n the unique residue x/b modulo D. Then bn≥x.

## From gaps to cycles and back

Let q>0 and b=2^q−1. For a sequence of gaps with period q starting at
n>0, put

    X = 2^q n − n_q = sum of 2^(q−1−i) g(nᵢ) over 0≤i<q.

Periodicity forces n_(q+i)=nᵢ+2ⁱ(n_q−n). This implies n_q≥n since a
negative difference would cause an infinite strict descent along
multiples of q. At those multiples

    b n_(jq) = X + 2^(jq)(n_q−n).

For large j the power exceeds X. Truncating to X gives R^q(b,X)=X.
The identity at every phase gives

    Xᵢ = 2^q nᵢ − n_(q+i),      X_(i+1) + b g(nᵢ) = 2 Xᵢ.

Conversely, for a positive q-cycle at X/b take n<D with X+Dh=bn
and h≥0. The comparison gives n_q=n+Dh. Such an n exists whenever
D>X, often much earlier. Every extension n+Du gives the same gaps.
For this lift all phases nᵢ have the parity of Xᵢ. On an arbitrary
original integer trajectory with pure periodic gaps, Xᵢ has the
parity of n_(q+i). Its initial parity may differ.

For an arbitrary odd denominator a, a positive q-cycle at x/a has
a dividing (2^q−1)x by comparison with an integer lift for q steps.
Thus its reduced denominator divides 2^q−1. For the same profile the
weighted sums X for two different periods give the same rational
value. Each gap can be recovered by the second formula above, so
**all** periods agree on both sides. A T19 increment as above has
X=y−2^q m.

## The odd case is closed

There is exactly one positive rational cycle containing an odd
numerator. In lowest terms its denominator is 63. Its numerators are

    144133 → 287636 → 198280 → 396497 → 790096 → 72098 → 144133.

Its least period is six. With odd denominator preserved, each
rotation has a shortest integer prefix that satisfies X+Dh=63n:

| X | D | n | h | m=D−n | t=63−h |
|---:|---:|---:|---:|---:|---:|
| 144133 | 4096 | 3003 | 11 | 1093 | 52 |
| 287636 | 8192 | 5996 | 11 | 2196 | 52 |
| 198280 | 8192 | 6008 | 22 | 2184 | 41 |
| 396497 | 16384 | 12015 | 22 | 4369 | 41 |
| 790096 | 32768 | 23984 | 22 | 8784 | 41 |
| 72098 | 2048 | 1502 | 11 | 546 | 52 |

Indeed a recurring odd numerator forces arbitrarily late odd terms
on the integer lift. The [four-run argument](TriAfter.md) then
forces a six-periodic tail. Periodicity moves this information all
the way back to the start, pinning the two possible odd phases.
Lean checks all six transitions by kernel reduction.

Every positive rational fixed point is integral. Every other
possible new cycle is even throughout, so an integer lift gives
infinitely many restarts of M7. The [external gap search](TriSeedSearch.md)
at width 48 rules out any new cycle whose every gap is below 2^48.
In particular it covers all positive rational cycles staying at or
below 2^47, with **no** bound on denominator or period. At the gap
bound the fixed points are 3·2^(12+2j)−1092 for 0≤j≤17.
The height bound keeps 0≤j≤16.

## Verification

* [Arithmetic](../../../../lean/Decidability/M4N2/Gliders/T19M7/Rational/TriFraction.lean), [truncation](../../../../lean/Decidability/M4N2/Gliders/T19M7/Rational/TriFractionCut.lean),
  [integer comparison](../../../../lean/Decidability/M4N2/Gliders/T19M7/Rational/TriFractionPrefix.lean).
* [Periodic gaps](../../../../lean/Decidability/M4N2/Gliders/T19M7/Rational/TriFractionPeriod.lean), [integer lifts](../../../../lean/Decidability/M4N2/Gliders/T19M7/Rational/TriFractionLift.lean),
  [all periods](../../../../lean/Decidability/M4N2/Gliders/T19M7/Rational/TriFractionRatio.lean), [short increments](../../../../lean/Decidability/M4N2/Gliders/T19M7/Rational/TriFractionDelta.lean).
* [Odd phases](../../../../lean/Decidability/M4N2/Gliders/T19M7/Rational/TriFractionOdd.lean), [classification](../../../../lean/Decidability/M4N2/Gliders/T19M7/Rational/TriFractionSix.lean),
  [bounds assuming the finite seed check](../../../../lean/Decidability/M4N2/Gliders/T19M7/Rational/TriFractionBound.lean).
* [Independent tests](../checks/check_fraction.py) compare both truncation
  directions and the increments with A and B. [Log](../checks/check-fraction.log).
  A [bottom-up scan](../checks/fraction_scan.cpp) finds all positive cycles with
  every numerator ≤2^20 at odd denominators up to 127. [Log](../checks/fraction-scan.log).

    bash check-lean.sh
    python3 check_fraction.py
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror fraction_scan.cpp -o fraction_scan
    ./fraction_scan
