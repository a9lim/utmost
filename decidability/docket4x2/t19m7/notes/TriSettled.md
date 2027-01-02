# Exactly what remains open for T19

[Overview](../README.md) · Run commands from [checks](../checks/).

Use the [trit interpreter](TriJoint.md) with the T19 endpoint, q(ε)=ε.
A single H call always terminates. Iterate it on data as follows.

* A hit means an ordinary answer.
* An N answer or a word starting with 2 means a **certified stop**.
* On D(y) continue from y.

Call the input settled if one of the first two outcomes occurs in
finitely many steps. In particular 2 itself is settled. The third
possibility is an infinite sequence of D steps avoiding a leading 2.

For every k ≥ 0, the following statements are equivalent.

1. Every trit word of weighted width at most k is settled.
2. Every [J](T19Power.md) input of length at most k+1 has a finite
   derivation of either an ordinary answer or a stop.
3. Every [A(n)](T19Double.md) with 1 ≤ n ≤ 2^(k+2) has a finite
   derivation with the stops at 1 and 20.

This concerns **initial** sizes. There is no restriction on the
size of a later argument, number of rewrites, or use of fresh blanks.
In particular, the first failure at trit width k would mean the first
failure at binary length k+1. The unbounded form of (1) is equivalent
to T19 scan totality. It would suffice for decidability of T19.
Failure of (1) alone would leave decidability open.

[TriHeader.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Settlement/TriHeader.lean) proves words_iff, arithmetic_iff,
and all_iff_scan. The two directions use different properties of the
trit interpreter.

## One arithmetic stack

Give an argument n to [A](T19Double.md). After it returns m, apply
the trits x from left to right, using the following three operations
on the running number.

    0    m odd  ↦ 4m−3             m even ↦ 2 A(m)
    1           ↦ A(2m)
    2           ↦ A(4m)

A certified stop propagates immediately. Write S(x,m) for just the
trit operations from m. Equality below concerns the status of the
calculation. It preserves ordinary return, certified stop and absence
of a finite answer. Numerical answers may differ by a power of two.

The key identities are

    S(0x,A(n)) ≃ S(x,A(4n))
    S(x,2m)    ≃ S(q x,m).

The first follows by cases on the valuation of n. For n in E (even
valuation), A(n) returns an even number if it returns at all. The
identity uses the nested rule A(4n)=2 A(A(n)). For n=2r with r in E
it uses 4(4r+1)−3=16r+1. The second follows by induction on x using
the first one. Unrolling at 20 is valid since A(5)=20 and A(20)
itself has the stop derivation. See [TriCPS.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Settlement/TriCPS.lean).

Take n to be one plus the little-endian value of the remaining
binary program. Interpret D(x), N(x) and a pending H(x) by

    D(x)    S(x,A(n))
    N(x)    S(x,A(2n))
    H(x)    S(x,4n−3).

Each trit interpreter step preserves the status. For example the
marker H(2x) gives S(x,A(4(4n−3))). The odd rule gives
A(4n−3)=4 A(n), so the nested rule and the carry identity turn this
into S(2 q(x),A(n)). This is D(2 q(x)).

With no program left, D means A(1), hence a stop. N(x) means
S(x,5). Starting with a 2 immediately calls A(20). Otherwise H(x)
runs with residual argument 2, producing an ordinary answer at hit,
a stop via A(4) on N, and S(y,5) on D(y). This proves the arithmetic
meaning of any settled orbit. See [TriCPSRun.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Settlement/TriCPSRun.lean)
and [TriSettled.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Settlement/TriSettled.lean).

## Why a certified stop is always detected

Call the end state of a binary program dead when it is D, or N(x)
and x reaches a leading 2 or an exit. Death propagates backwards over
any number of extra ticks. It also persists when data are appended
on the right. To see the latter, use the [suffix law](TriJoint.md)
until the same exit tag or the same leading 2 occurs.

Induct on a derivation of J(w)=stop. A last odd run ends in D.
The special program 1001 ends in N(2). In an odd recursive case,
an inner stop works on arbitrary surrounding data by the suffix law.
If the inner call succeeds, supply exactly its fresh blanks. The
[transposition](TriCross.md) turns its result into the program for
the remaining calls. Their stop gives a dead state, and the extra
ticks can now be removed. This is Reject.enter and reject in
[TriStop.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Settlement/TriStop.lean). Theorems stop_iff and return_iff give
the exact classification for every program.

## The length conversion

A program reaching N(x) from N(ε) can consist entirely of turns.
Then x consists of zeros and H(x) hits immediately. Otherwise the
first tick must be applied in D, since ticking N on all zeros hits.
The tick changes 0^j to 1^j without gaining width. Every other
instruction increases the score by at most one. Since N has score
|x|+1, the program has at least |x|+1 bits.

Conversely, construct D(x) for any nonempty x by turns and D ticks.
D(0u) comes from turning N(u). For a nonzero leading digit, undo q
and insert a tick. The predecessor has strictly smaller width except
at 1^j, which has predecessor 0^j reached by 2j−1 turns. Append a
final turn to get N(x). The program fits in |x|+1 bits and uses exactly
that many if x contains 1 or 2. Finally J(w) is A(2c(w)), where c(w)
is one plus the value of w. For A on an odd input use the half rule.
The extra bit in the arithmetic bound accounts for this factor of two.

## Exhaustive check through width 50

The [small-step search](../checks/downall.cpp) resumes an unfinished H call
when another digit is appended, keeping just the instruction stack
and carry count. On each completed D step it continues the orbit.
A failure by exit or leading 2 prunes all extensions since they fail
at the same step. A hit stops this input and retains the suspended
call for further digits. [The independent implementation](../checks/downverify.cpp)
recomputes each orbit by the original recursive equations.

| Outcome | Inputs of width at most 50 |
| --- | ---: |
| Hit | 8,181,120,498 |
| Exit | 11,477,582,171 |
| Leading 2, tested on the next D result | 13,292,577,430 |
| Total | 32,951,280,099 |

The largest number of continuing steps before a terminal result is
nine, attained for example on 1001200012002000101020 of width 48.
Thus the binary check reaches length 51, and the arithmetic check
covers every positive integer through **2^52**. This finite enumeration
is external to Lean. The reduction of sizes is a Lean theorem.

    bash check-lean.sh
    g++ -std=c++20 -march=native -O3 downall.cpp -o downall
    ./downall 50 >downall50.log 2>downblanks50.log
    g++ -std=c++20 -march=native -O3 downverify.cpp -o downverify
    ./downverify 50 >downverify50.log

[check_down.py](../checks/check_down.py) compares both logs and the two
[cycle searches](TriDuality.md). It also checks the header, stack,
trit and binary answers directly on small inputs.

The separate [hit histogram](../checks/downblanks50.log) yields a
[sharp bound on one extra bit on M7](TriSeed.md).
