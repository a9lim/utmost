# Reading M7's program from the other end

[Overview](../README.md) · Run commands from [checks](../checks/).

M7 has a second exact interpreter. It reads a finite right program
in order and stores tiles on the left. A call can suspend itself,
run on new data and resume. One family repeats an identical recursive
argument forever. On a longer input the same loop reads through
arbitrarily many stored tiles and restores them on return.

## Two tiles and two instructions

Use the physical M7 bits, nearest cell first on each side.

    R = 1        P = 01

Write H(x) for entering A on a 1 with tiles x to the left. The result
is a halt, a return C(x) or D(x), or no finite result. In C(x) the
left side is 01 followed by the tiles x. In D(x) it is 1 followed by x.
The head is on the first cell to the right of that left side.

The code of M7 is 255486813, with table ---1LB_1LA1RC_1RD0LC_0RC0LA.
Start in C on a blank with no cells to the left and a finite binary
program to the right. One step puts the machine in D(ε). Read the
program **one bit at a time**. Use Z for instruction 0 and B for 1.

| Instruction | C(x) | D(x) |
|---|---|---|
| Z | D(P x) | C(x) |
| B | C(R x) | Z(H(x)) |

The remaining program is untouched at each completed instruction.
A halt or a missing finite result propagates. Reaching the end of
the program with C or D causes an infinite right sweep.

A simple call on the left is the carry K, given by

    K(ε)   = D(ε)
    K(P x) = D(R x)
    K(R x) = Z(K(x)).

The full evaluator has three rules.

    H(ε)   = halt
    H(R x) = Z²(K(x))
    H(P x) = B²(H(x)).

For example, the last rule follows because A on 101 moves two cells
left, leaves two ones to execute, then starts A again.
The carry can also be understood as [Fibonacci addition](M7Fib.md).

[The Lean proof](../../../../lean/Decidability/M4N2/Gliders/T19M7/Tiles/M7Tiles.lean) checks every rule against the transition
table. In particular H.sound and required handle both directions.
If H(x) has no finite evaluation, no continuation to the right can
make this call halt. Theorem test_left identifies an H halt with
physical halting in A on that left argument with blank right side.

**Deciding program acceptance is equivalent to deciding M7 on all
finite starts.** Theorems program, guard_of_decided and decided give
the two reductions. To recover the [other interpreter](T19Sister.md)
on input w, use program 00 complement(w). The H here acts on left
tiles. It is separate from the T19 crossing called H in the other notes.

## Running a whole block

Let x be empty or begin with P, and let f(x) replace its first P by R,
leaving ε unchanged. For n,r nonnegative,

    H(P^n R^(2r+2) x) = C(R^(2n) P^(r+1) f(x))
    H(P^n R^(2r+1) x) = B^(2n)(D(P^(r+1) f(x))).

A word of only P's halts. In the second line, each B on D evaluates
H on the data. A C return gives new data beginning with an additional
P, ready for the next B. A D return enters C and all remaining B's
just prepend R. [fibloop.py](../checks/fibloop.py) implements these equations
with a table of completed calls and a stack of active ones.

## An exact self-call

For every i ≥ 0 let

    L(i) = P R^(2i+1) P RR P RR P R
    Y(i) = P^(i+1) RRR P RR P R.

The first B in H(L(i)) acts on D(Y(i)). The next calculation is

    H(Y(i)) = C(R^(2i+1) P RR P RR P R).

Thus the first B returns D(L(i)). The second B calls H(L(i)) again
with the same argument. Each time another pending 0 is left on the
right. No finite stack bound is implicit here. See loop, forever and
access_iff in [M7Recursive.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Tiles/M7Recursive.lean).

## What the loop does on data

Let t be empty or begin with P. Define u = R^(2k) t and
v = P^k f(t). [M7Pass.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Tiles/M7Pass.lean) proves

    H(L(i) u) = Z(H(L(i) v)).

Here equality includes the possibility that neither side returns.
The new argument is a direct child in the recursive evaluation.
For the proof use pass_even followed by pass. With k = 0 and t
empty, this is precisely the self-call.

Now add PR to the loop header, writing A(i) = L(i) P R.
The next two calls consume one P from a row.

    A(i) P x  →  L(i) RR P x  →  A(i) x

They leave Z² to execute on the answer, which prepends P while
retaining C or D. Thus for **every** suffix x and every n,

    H(A(i) P^n x) = pad(n, H(A(i) x)).

Here pad prepends P^n to returned data and preserves the tag. A halt
is still a halt and absence of an answer is still absence. This is
theorem row. The same row can transmit all four outcomes, even at i = 0.

| Suffix x | Result from H(A(0) P^n x) |
|---|---|
| ε | Halt |
| RRP | Enters the self-call for i = 1 |
| RPPPR | D(P^n resultD) |
| RPPPPR | C(P^n resultC) |

The two fixed result words are in M7Pass.lean. A row is restored only
when there is an answer to return. The identity gives no mechanism yet
for repeating an arbitrary user-supplied program after each pass.

## A sufficient finiteness condition

For H(P x) draw edges to the following arguments, only when indicated.

* Always draw an edge to x.
* If H(x) = D(u), draw an edge to u.
* If B(H(x)) = D(v), draw an edge to v.

There are no edges from H(ε) or H(R x). The relation Child in
M7Recursive.lean uses the child as its first argument. The exact
condition for H to have a finite result is accessibility in this
relation. A self-edge or a longer cycle prevents accessibility.

Suppose that for each root, all reachable arguments are contained in
some finite set closed under these edges. Then **M7 is decidable**.
The set can depend on the root and no algorithm for finding it is
required. [M7Tree.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Tiles/M7Tree.lean) gives an executable solver using
only equality of arguments with entries on the active call stack.
Theorem decided_of_bounded uses only propext and Quot.sound.

This condition remains open. Any failure must involve unboundedly
long *distinct active arguments*. Many steps or arbitrarily deep
repetitions of one argument do not witness failure.

## Checks

    bash check-lean.sh
    python3 check_tiles.py
    python3 check_tiles.py --argument PRPRRPRRPR
    python3 check_tiles.py --program 0010000

The direct simulator agrees on 32,767 right programs through 14 bits
and 32,767 left arguments through 14 tiles. Of the latter, 3,328 halt,
15,060 return D, 14,217 return C and 162 enter a repeated call.
The checks also cover 30 self-calls and all four outcomes on 120 rows.

[One integer](M7Golden.md) encodes the whole tile state. The reflected
recursion gives a total integer map for [T19](T19Gold.md).

[One ternary program for T19 and M7](TriJoint.md) gives both halting
reductions with identical instructions and two boundary choices.
