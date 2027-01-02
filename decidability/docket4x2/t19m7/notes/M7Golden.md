# M7 on one integer

[Overview](../README.md) · Run commands from [checks](../checks/).

[M7Golden.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Tiles/M7Golden.lean) proves that a single integer suffices as
the state between instructions in [the tile interpreter](M7Tiles.md).
The stack of suspended calls during an instruction is still unbounded.

Write φ for the positive root of φ² = φ+1. Use

    p(n) = floor(φ n) = (n + isqrt(5 n²)) div 2
    Z(n) = p(n) + 1.

Read a binary program from left to right, starting at **1**. On a
0 replace the state n by Z(n). On a 1 first run F(n), then apply Z
to its answer. Reaching zero accepts immediately. At the end of the
program a positive state implies a right sweep.

The definition of F allows divergence. A halt inside a call propagates
out of every surrounding operation, including Z. For n positive,

    F(1) = halt
    F(n) = n+1                              if p(n+1)−p(n−1) ≠ 4 and n > 1
    F(n) = Z(F(Z(F(F(m)))))                 otherwise, with m = 2n−Z(n).

Lean represents halt by 0 and propagates it by liftZ. In the last case
Z²(m) = n. The first call is smaller. A later one may exceed the original
argument. Every completed positive result is strictly larger than its
input, by F.grows. For example F(289) needs F(310) and returns 776.

## Why these formulas

Give the physical left bits Fibonacci weights 1, 2, 3, 5, 8, … with
the least significant bit nearest the head. Prefixing R or P to the
tiles acts on this value by the two functions

    A(t) = p(t+1)         B(t) = A(t)+t+1.

The empty word has value 0. Every natural occurs exactly once
(cover, V_unique, fibonacci). D(x) has code A(value(x)) and C(x)
has code B(value(x)). The integer square root and all rounding facts
are proved directly in Lean. In particular

    A(A(t)) = B(t)+1         A(B(t)) = B(t)+A(t)+1
    Z(A(t)) = B(t)           Z(B(t)) = A(B(t)).

Among numbers > 1, the guard p(n+1)−p(n−1) = 4 picks out precisely
A(B(t)), the physical prefix 101. Its first subcall is on A(t).
The carry increases the value by one. The two remaining subcalls
come from executing two 1s on the return value. Theorems h_iff and
exec_iff give both directions on actual inputs and results, including
absence of a finite result.

## Example of a pending loop

The [smallest member of the self-call family](M7Tiles.md) has code
2140. Here m = 817, F(m) = 818 and F(818) = 1322. Then Z(1322) = 2140,
so the third call asks for the original answer again. No finite
answer exists. Each pending call leaves another Z to execute.

Theorems machine, decided and oracle_of_decided give reductions
in both directions between acceptance and M7 on arbitrary finite
starts. They do not decide whether a call always returns or encounters
a repeated active argument.

[The reflected version](T19Gold.md) turns T19 into iteration of a
total function using the same rounding test.

## Checks

    bash check-lean.sh
    python3 fibscalar.py
    python3 fibscalar.py 2140

The script checks 24,000 arguments, 20 self-calls and all 32,767
binary programs through length 14 against the tile equations.
Its depth and work limits are diagnostic, with a separate result for
an inconclusive test.

[One ternary program for T19 and M7](TriJoint.md) gives both halting
reductions with identical instructions and two boundary choices.

[Reflection at two consecutive Fibonacci numbers](TriFib.md) detects
bounded positive M7 returns with two total T19 evaluations. It also
gives a truncation law for arbitrary T19 scripts.
