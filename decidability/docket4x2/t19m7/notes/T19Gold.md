# A total integer map equivalent to T19

[Overview](../README.md) · Run commands from [checks](../checks/).

Let φ be the golden ratio and p(n) = floor(φ n). The following
recursion is **total** on the natural numbers.

    f(n) = 0                              if n ≤ 2
    f(n) = n−1                            if n > 2 and p(n+1)−p(n−1) ≠ 4
    f(n) = p(f(p(f(f(m)))))              otherwise, with m = 2n−p(n).

Use the orbit map **G(n) = p(f(n))**. The following two problems give
one another by effective reductions, both checked in Lean.

* Decide whether the orbit n, G(n), G²(n), … ever includes 0.
* Decide whether T19 halts on any given finite start, in any state.

The orbit question remains open. The function f is computable without
a halting oracle or a guessed cutoff. All calculations, including the
floor, use integers. In particular p(n) = (n + isqrt(5 n²)) div 2.

## From a T19 word to a natural

For [the ordinary return problem](T19Live.md), start at **4** and read
the word left to right. Each 1 applies p and each 0 applies G.
After reading the word, run G as many more times as needed. Zero is
absorbing. An ordinary answer from J exists exactly when zero is reached.
For example the word 1001 gives 4 → 6 → 8 → 11 → 17, and G(17) = 17.
The [nine-blank example](T19Live.md) gives 251443684003243.

This is the reflection of [M7's scalar interpreter](M7Golden.md). The
M7 function Z(n) = floor(φ n)+1 has Z(−n) = −p(n) for n positive.
An infinite stretch of ones to the left in M7 coordinates represents
the blank left half of T19. Its D code is −2. A left sweep is now a
successful scan return. Complementing the input exchanges 0 and 1.
The equations above use magnitudes, with 0 for having reached the
sweep. T19's extra right blanks keep supplying the G instruction.

The proof works with natural numbers directly. [T19Gold.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Tiles/T19Gold.lean)
shows p²(m) = n in the recursive case, with m ≥ 2. Every nonzero f(t)
lies between 2 and t−1. Thus the first two arguments are at most m,
and the third is at most p(m), all strictly below n. The finite
approximations stabilize at depth n.

[T19GoldTape.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Tiles/T19GoldTape.lean) checks the reversed tile rules
directly against T19's transition table. Starting in B with a single
left blank and right word 11w, a left sweep occurs iff the scan
returns properly. Theorem success gives the exact equivalence with
J(w) returning a word. Theorem decided constructs a T19 decider
from any orbit test.

## From an arbitrary natural back to T19

Every p(k) for k ≥ 3 is reachable by a finite word from 4. Set
v = p(k)−k+1 for k > 3. Then 3 ≤ v < k. If p(v) = k, append a 1
to the word for p(v). Otherwise p(v) = k+1 with f(k+1) = k, so
append a 0. The base k = 3 uses the empty word.

Given n, compute f(n). If it is 0, the answer is yes. If it is 2,
the orbit hits the nonzero fixed point 3. Otherwise use the word
for p(f(n)) and consult the T19 return test. [T19GoldOrbit.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Tiles/T19GoldOrbit.lean)
proves encode_ok and oracle_of_decided, including these two boundary cases.

## Checks

    bash check-lean.sh
    python3 check_gold.py
    python3 check_gold.py 1001

The Lean reductions use only propext and Quot.sound. The Python check
compares against the finite and ordinary word operations and tests
the inverse encoding. It also checks the physical T19 examples in
[check_relay.py](../checks/check_relay.py).

[One ternary program for T19 and M7](TriJoint.md) gives both halting
reductions with identical instructions and two boundary choices.

[T19GoldRays.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Tiles/T19GoldRays.lean) gives two explicit families of
nonzero orbits. Both A(A(n)) and A(B(A(B(n))−1)) advance by replacing
n with A(n)−1. The respective differences x−f(x) are 1 and 6.
The second family includes the fixed point 17. On the image of G,
if f(x) > 0 and x−f(x) ≤ 12 then the orbit avoids zero (Rays.small).

[Reflection at two consecutive Fibonacci numbers](TriFib.md) detects
bounded positive M7 returns with two total T19 evaluations. It also
gives a truncation law for arbitrary T19 scripts.
