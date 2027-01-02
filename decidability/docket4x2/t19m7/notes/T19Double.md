# T19 as a nested arithmetic recursion

[Overview](../README.md) · Run commands from [checks](../checks/).

Let E be the positive integers whose exponent of 2 is even. This includes
all odd numbers. Define A on positive integers by finite evaluations of
the following equations, propagating a stop through all pending calls.

    A(2n−1) = 2 A(n)
    A(2n)   = 4n+1           for n in E
    A(4n)   = 2 A(A(n))      for n in E

Stop at 1 and 20. Both have literal self-calls if expanded. The first
equation at 1 asks for A(1). Since A(2) = 5, A(3) = 10 and A(5) = 20,
the last equation at 20 asks for A(20). Neither self-call can give a
finite numerical result. Totality with the two stops remains open.

The question of whether an input gives a **number** is equivalent to
T19 halting from arbitrary states on finite tapes. A stop and a call
that never returns both count as no. A separate equivalence identifies
totality with the two stops with totality of the original T19 scan.

## Conversion

Use the [word evaluator J](T19Power.md). Let c(w) be one plus the
integer with bits w, first bit least significant. In particular

    c(ε) = 1      c(0w) = 2c(w)−1      c(1w) = 2c(w).

Then A(2c(w)) gives exactly c(J(w)) on numerical results and stops
exactly on the certified stops of J. Appending zeros to w has no effect
on this equivalence. For example J(101) = 100101 and A(12) = 42.
The word 1001 gives argument 20.

To see the equations on all inputs, extend the word operation by

    K(0w) = 1 K(w)     K(1w) = J(w)     K(ε) = stop.

Then c(K(w)) is A(c(w)). The first arithmetic equation is K on an
initial zero. If the run of ones in w is even, including zero, J(w)
increments the integer represented by w and puts two zeros before it.
That gives the second equation. With the same parity condition on w,

    K(11w) = 1 K(K(w)).

When w begins in zeros the inner K replaces them with ones and calls J
on the tail after the next one. When w starts in two ones the outer K
implements one more iteration in the odd rule of J. This proves the
third equation, including the case of a word of zeros with no next one.

[T19Double.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Arithmetic/T19Double.lean) proves both translations, including
the result and stop cases, in forward, backward and scan. The theorems
total, decided and of_decided give the totality equivalence and both
executable conversions using [the two marker tests](T19Live.md).

## Where a direct self-call could occur

Except at 1, the first subcall is strictly smaller. The second subcall at
4n repeats its parent exactly when n is in E and A(n) = 4n.
**The only odd solution is 5.** Any other solution has the form 4k
with k in E and k itself a numerical output of A.

Indeed every even output can be halved to get another output. The only
odd outputs are 4k+1 with k in E, reached only from 2k. If
A(2i+1) = 4(2i+1), then A(i+1) = 2(2i+1), so 2i+1 is an output and
i is even. Thus A(i/2+1) = 2i+1, forcing i/2+1 = i. This gives i = 2.

A larger second call can still return. For example A(9) = 40 and
A(36) = 2 A(40) = 162.

## A finite test for equality

Every numerical A(n) exceeds 2n. It follows that if A(n) ≤ 4n then
every proper subcall at t has result strictly less than 4t, and every
child argument is smaller than its parent. In the nested case with
x = A(t), z = A(x), if 2z ≤ 16t then 2t < x < 4t and z < 4x.
The odd case follows by halving directly.

So a table can keep only positive answers at most 4n, using 0 elsewhere.
At 4n with n in E, use the stored answer x at n only if 0 < x < 4n.
Then double the stored answer at x and apply the cutoff. The result
decides equality even if some evaluations diverge. An entry 0 can mean
a large finite answer, a stop or absence of any result.

[T19DoubleLoop.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Arithmetic/T19DoubleLoop.lean) proves direct, grows, exact_tab
and equality. The independent C++ run through **134,217,728** finds only
n = 5. See [dcheck.log](../checks/dcheck.log). This is a finite check on immediate
self-calls. It does not exclude longer dependency cycles or infinite
paths with distinct arguments.

## Checks

    bash check-lean.sh
    python3 doubled.py
    g++ -std=c++20 -O3 -Wall -Wextra -Werror dcheck.cpp -o dcheck
    ./dcheck 134217728

The Python check compares all 131,072 words of length 17 with J, all
262,144 small table entries with the direct recursion, and the nine-
and ten-blank examples. See [doubled.log](../checks/doubled.log). The Lean
conversions and the table test use only propext and Quot.sound.

[The M7 recursion B](M7Double.md) reflects A in a power of two.
A final cutoff describes any number of iterates. This also produces
infinite families of explicit A trajectories.

[The arithmetic cycle correspondence](TriDuality.md) extends the
check through 50-bit cycle vertices. [The totality test](TriSettled.md)
covers all initial arguments through 2^52. A [least preimage
restriction](TriMinimal.md) applies to any first missing derivation.

[Any odd term at index four or later](TriAfter.md) forces an infinite
arithmetic continuation with a universal six-gap cycle, on both
A and B. All positive cycles of B are even throughout. The finite
test for a prescribed gap bound now covers every natural input.
