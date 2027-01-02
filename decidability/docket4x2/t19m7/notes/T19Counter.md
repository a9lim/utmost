# Repeated reading and an unbounded counter

[Overview](../README.md) · Run commands from [checks](../checks/).

T19 can execute arbitrarily interleaved increments and checked decrements
of a counter initially zero. The initial counter tape is constant.
**The machine halts iff no prefix has more decrements than increments.**
A leftover positive count is allowed. The same predicate is the ordinary
word-return test for a single call of the [two-rule evaluator](T19Power.md)
with a different encoding of the same script.

[Testing a counter](T19Balance.md) adds an internal zero test and
exact balance at the end of execution.

## Run it on T19

Use state A and machine `1LA0RB_1LC1RA_0LD---_0RA0LC`. The two instruction
blocks in **physical tape order** are

    +    000101000010100010000100010001010001
    -    00010100100100101001000101

Write 111, then the blocks in reverse execution order, then the fixed
right half 11 S 1, all other cells blank. Put the head on the last bit
immediately before the fixed right half. For an empty program the head
is on the last of the three ones. Here S is the 18-bit header below.
For example +−+ halts and −++ does not, despite equal totals. The head
reads the blocks from right to left. Theorems `Counter.machine` and
`Counter.single` in [T19Counter.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Counter.lean) check the physical
and single-call versions.

## Why the counter works

Use ordinary bits. Scripts below are in execution order, with T for a
call of J and 0 for prepending a one. The head-outward encoding replaces
T by 10 and 0 by 0. With 11w on the right, a successful script on w
leaves 11 followed by the answer. A halting run must finish each script
it enters, by `Row.essential`.

    S     111100001000100010
    X     100101111011110010000010001000100010
    U     1001000100011100
    G₀    1110000101001000100010
    G₁    1000010111001000100010
    G₂    10000101001000100010

Write R for any finite concatenation of the three G records, including
the empty row. The two scripts have these exact actions for every suffix x.

    +    T00TT00T00T000T00TT000TT00     S x       → S X x
    -    TT00T0TT0T0T0TT00              S R X x   → S G₁ G₂ R G₂ x

The minus script cannot return a word on S R 1. Each X represents
one outstanding increment. Rows may sit anywhere between the X cells.
A decrement reads across the entire leading row and rewrites every
record, then leaves three extra records in place of the consumed X.
A subsequent pass can traverse all of them again. If the instructions
finish, the header starts with four ones. With 11 before it, this gives
an even run, so the final three ones on the left cause a halt.

For the single-call version let p be the concatenated script for the
instruction sequence. Let wire(p) reverse the instructions and replace
each T by 11, each 0 by 0. The input to J is

    1 wire(p) 01 U 1.

The inner J initializes S 1. The outer J on the final even-leading
header always succeeds. Failure to return at any intermediate instruction
prevents an ordinary answer, even if some other inputs never finish a scan.

## What happens inside a pass

The arithmetic is a consequence of a record that acts as its own writing
instruction. For each b in {0,1,2} use the script Pᵦ below.

    P₀    T00T00T0TT0T0T0
    P₁    T00T00T0T000TT00
    P₂    T00T00T0TT0T00

The rules give J(Gᵦ x) = Pᵦ(J(x)) on word results, and Pᵦ(S x) = S Gᵦ x.
Also J(U x) = S x and J(X x) = S G₂ x. Induction therefore gives

    J(R U x) = S R x
    J(R X x) = S R G₂ x.

The decrement script on S w runs J(w), then P₂, then P₁. If w is R 1
the reduction requires J(1), which cannot return. [T19Row.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Row.lean)
checks both implications of the computation on a known prefix, including
the direction needed for this failure case. The finite prefix tests and
the simulation proofs use no assumptions about termination.

## A comparison and nonregularity

The decrement also maps S R U x to S G₁ G₂ R x. Put m decrement blocks
on the left and use 11 S R Uⁿ 1 as the right half. T19 halts iff m ≤ n.
Both m and n range independently over all natural numbers, and R is
arbitrary. There are exactly 26m+3 cells in the left input including
the head. The variable part on the right after R has length 16n+1.

This rules out a finite automaton reading a tape from left to right with
the head marked. At the cut immediately after the head, any two counts
m < m' must have distinct states. A shared suffix with n=m accepts the
first and rejects the second. Even allowing an arbitrary classifier on
the rest of the input does not help. See `Row.machine` and
`Row.no_machine_summary`. The same argument for J uses inputs
1 wire(−ᵐ) 01 Uⁿ⁺¹ 1, with − denoting the decrement script.
See `Row.single` and `Row.nonregular`.

[Calling a program on zero](T19Handlers.md) extends the construction
with a list of subroutines. Both branches can then continue. Each
subroutine is supplied in advance and consumed at most once.
[The exact halting reduction](T19Live.md) describes the remaining decision
problem.

## Verification

Run the following commands here.

    bash check-lean.sh
    python3 check_counter.py

Lean checks the theorems with only propext and Quot.sound. The Python
cross-check runs all 511 increment/decrement programs through length
eight both as single calls and on the raw TM. It also checks 162 count
comparisons and 364 sample rows. Its final test tries an alternative
26-bit writer and checks all 511 binary strings through length eight.
[preimages.py](../checks/preimages.py) contains the inverse-prefix search used
to find the increment. [row.py](../checks/row.py) checks the selected records and
looks for a way to start the next pass.
