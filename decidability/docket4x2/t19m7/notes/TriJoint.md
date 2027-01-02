# The same ternary program on T19 and M7

[Overview](../README.md) · Run commands from [checks](../checks/).

There is a single program model for both machines, with **two boundary
choices**. For M7 a single recursive call can already diverge. For T19
each call terminates, and the open question concerns an orbit of calls.

## A program

Use binary instructions on states D(x), N(x) and hit, where x is a
finite word on **three** letters 0,1,2. Begin in N(ε). Read the program
left to right in T19 coordinates.

    1 = turn       D(x) ↦ N(x)        N(x) ↦ D(0x)
    0 = tick       D(x) ↦ D(q x)      N(x) ↦ turn(H(x))

Hit absorbs both instructions. The recursive call H on
**ternary data** uses exactly those same two instructions.

    H(ε)  = hit
    H(0x) = tick(tick(H(x)))
    H(1x) = tick(turn(H(x)))
    H(2x) = D(2 q(x))

The carry q has three fixed equations and one boundary equation.

    q(0x) = 1 q(x)       q(1x) = 2x       q(2x) = 10x
    q(ε)  = ε on T19,    q(ε)  = 1 on M7.

Here 0x denotes prepending one trit, and H(2x) prepends a 2 to q(x).
Only finite derivations count. In particular a pending infinite call
cannot be made to accept by any later instruction.

* For **T19** the program w succeeds if for some k ≥ 0, reading w
  followed by k zeros reaches hit. This means exactly that J(w) returns an ordinary
  word y. The **least** such k equals |y|−|w|−2, the number of fresh
  right blanks consumed. Theorem Joint.at_most gives the exact threshold.
* For **M7** the finite program w must reach hit on its own. This is
  equivalent to halting from A on 1[1] complement(w), with brackets
  marking the head. See Joint.physical.

In each case deciding the program question suffices for arbitrary
states and finite tapes. The reverse directions use the actual starts
in [T19Live](T19Live.md) and [T19Sister](T19Sister.md).

## An orbit without instructions for T19

On the T19 convention, q increases weighted length by at most one,
where |0| = |1| = 2 and |2| = 3. If H(w) = D(u) then |u| ≤ |w|+1.
If H(w) = N(u) then |u| ≤ |w|. To see totality, expand the instructions
to the following recursive cases. The two columns refer to H(x).

| Input | D(u) | N(u) |
| --- | --- | --- |
| 0x | D(q²u) | H(1u) |
| 1x | turn(H(u)) | D(1 q(u)) |

The second recursive argument has strictly smaller rank
2|w| + [w begins with 0]. The bounds and termination are proved in
[T19Ternary.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/T19Ternary.lean).

After w, further zeros in state D can never reach hit. In state N(x)
just iterate H from x, continuing at D(u) with input u, accepting at
hit and rejecting at N(u). A word beginning with 2 stays in that
class forever. This **orbit problem on all ternary words** is equivalent
to T19 halting, by Tri.iff_hits, Tri.decided and Tri.of_decided.
The open issue is deciding the infinite iteration.

[The integer coordinates](T19Gold.md) use the bijection from ternary
words to naturals obtained by evaluating ε as zero and prefixes
0,1,2 as B(n)−1, B(n), A(B(n))−1, respectively. Here
A(n) = floor(φ(n+1)), B(n) = A(n)+n+1. D and N have codes A(A(n))
and A(B(n)). The trit carry is A(n)−1. For [M7](M7Golden.md),
exchange the meanings of 0 and 1 in the bijection. The D code becomes
B(n), N stays A(B(n)), and the carry becomes A(n).

## What the boundary can change

For example H(110102) requires turn(H(11010 q²(ε))).
T19 takes the inner call on 11010 and hits. M7 takes it on 110102
again, with one more turn pending. This is precisely the self-call
on integer 2140. Appending a 0 to this ternary word makes M7 hit.
The distinction between appending a data trit and appending a program
bit matters here.

## Checks

    bash check-lean.sh
    python3 check_joint.py
    python3 check_joint.py 1001

[T19Ternary.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/T19Ternary.lean) and [M7Ternary.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/M7Ternary.lean)
prove the two translations for H. [TriJoint.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/TriJoint.lean) proves
the program semantics and both machine reductions. The Python check
compares 12,000 calls to their scalar versions and all 65,535 binary
programs through length 15 with the word evaluators. It also checks
a 98-bit program that needs ten additional T19 blanks. Its orbit and
answer are in [joint.log](../checks/joint.log).

## Exactly what depends on the suffix

Write w·x for trit concatenation. If T19 has H(w) = D(u), then for
**either** boundary convention and any suffix x,

    H(w·x) = D(u·q^k(x)),        k = |w|+1−|u|.

If T19 has H(w) = N(u), the same rule holds with N on both sides
and k = |w|−|u|. Lengths here have weights 2,2,3. This follows by
induction on a derivation after proving the corresponding assertion
for q. The boundary value q(ε) can even be an arbitrary fixed word.

In particular the successful ternary T19 inputs are prefix closed.
Taking a prefix can only reduce the number of calls needed. Any
nonempty chain of D steps from w to w·x rules out success on every
extension of w. This is a sufficient certificate. Its completeness
is open.

On a binary program p that finishes with T19 data before any blank
padding, M7 gives the same tag, with q^k(ε) appended to the data.
Here k = length(p)+1−score, where D(u) has score |u| and N(u) has
score |u|+1. This includes a proof that M7 acceptance implies hit
on the unpadded T19 program. See extend, prefix_le, no_extension,
run_pair and finite_imp in [TriSuffix.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/TriSuffix.lean).

## A loop and a row of data

Set L = 1 0^a 1010 for any a ≥ 0. [TriLoop.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Trits/TriLoop.lean)
proves, for either endpoint and with equality of finite answer sets,

    H(L 2 x)       = turn(H(L q²(x)))
    H(L 20 1^m x)  = turn^(2m)(H(L 20 x)).

The first recursive call is direct and the second identity iterates
it. Each pair of turns prefixes a 0 to returned data and preserves
the tag. This reads through a row of m ones and returns a row of m
zeros. For empty x in the first equation the M7 child equals its
parent. Induction on the supposed derivation rules out every finite
answer. T19 hits instead, and M7 hits on L 20.

[Transposing a full call](TriCross.md) identifies the returned bits
with the residual trit computation. One leading trit applies P to the
program. There is also a six-block transducer with an exact copy rule.

[The online test](TriOnline.md) generates the entire ternary acceptance
language from 001 with three commands. The successive J costs add.

[An oldest-bit reader](TriRegister.md) gives six settings on the same
row and a complete formula for the first returned binary word.
[Restart counting](TriBudget.md) recovers the number of M7 restarts
from every finite data return.

[One reader over several passes](TriRecycle.md) gives three full
rewrites of an arbitrary binary row on M7. Another header uses the
first bit on the second pass to choose between halt and infinite drift.

[Counting every recursive cycle](TriDrift.md) permits arbitrary
pending bits. [Bounded widths on M7](TriGap.md) correspond to
bounded arithmetic gaps and finite low-bit certificates.

[The T19 totality test](TriSettled.md) and [boundary projection](TriMinimal.md)
describe the orbit on the negative convention.

[Padding arbitrary trit data](TriBuffer.md) tests M7 divergence by
one family of finite negative runs, including any pending binary
program. For binary w, this uses all positive powers of P on 11w.

[Every bounded-depth infinite T19 orbit](TriDepth.md) has a prefix
return. This characterizes completeness of the prefix test and gives
a regular language criterion for each fixed input.
